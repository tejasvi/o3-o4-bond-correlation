#!/usr/bin/env python3
# build_release.py MAXP THREADS [LINT]: the clean build of this tree. Compiles every kernel-checked module of order.txt from source,
# in import order, with up to MAXP Lean processes of THREADS threads each, into build2/ (logs in logs2/); the 599 pinned replay objects
# of build/ are copied into build2/ after a sha256 check. Flags: the Lean defaults, -DautoImplicit=false for G2SJ/* and G2SJ3/*,
# -DElab.async=false for StripIII/*, -s 262144 for every call. Then the axioms module G2Num/T3FinalAxioms prints the axioms of the
# twelve top theorems into AXIOMS.txt, and (LINT = 1, the default) every built module is elaborated again with -DautoImplicit=false,
# reporting in LINT.tsv the modules that rely on automatically bound implicit variables. Writes PEAK_RSS.tsv: the peak resident memory
# of each compile (kB). MAXP 0: pre-flight only (every file of SHA256SUMS present and unchanged, no duplicate declaration in src/,
# toolchain and Mathlib present). Environment: LEAN (the lean binary of toolchain v4.35.0-rc3; default: lean on PATH) and
# MATHLIB_PACKAGES (the .lake/packages folder of a Lake project at Mathlib commit c55e6e786f49471c72fbddbec5415808896aec1e, built).
import hashlib, os, re, shutil, subprocess, sys, time
ROOT = os.path.dirname(os.path.abspath(__file__))
P = os.environ.get('MATHLIB_PACKAGES', '')
LEAN = os.environ.get('LEAN') or shutil.which('lean') or 'lean'
MAXP, THREADS = int(sys.argv[1]), int(sys.argv[2])
LINT = int(sys.argv[3]) if len(sys.argv) > 3 else 1
assert 0 <= MAXP <= 64 and 1 <= THREADS <= 8
DEPS = ':'.join(P + '/' + x + '/.lake/build/lib/lean' for x in ['mathlib', 'batteries', 'Qq', 'aesop', 'proofwidgets', 'importGraph',
                'LeanSearchClient', 'plausible'])
OUT, LOGS = ROOT + '/build2', ROOT + '/logs2'
def ts():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
def sha_of(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()
order = [l.strip() for l in open(ROOT + '/order.txt', encoding='utf-8') if l.strip()]
man = [line.rstrip('\n').split('  ', 1) for line in open(ROOT + '/SHA256SUMS', encoding='utf-8')]
bad = [rel for s, rel in man if not os.path.isfile(ROOT + '/' + rel) or sha_of(ROOT + '/' + rel) != s]
ok_tools = os.path.isfile(LEAN) and all(os.path.isdir(d) for d in DEPS.split(':'))
def strip_comments(s):
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
KW = r'(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)'
LINE = re.compile(r'^(?:(namespace)\s+(\S+)|(?:noncomputable\s+)?(section)(?:[ \t]+(\S+))?[ \t]*$|(end)(?:[ \t]+(\S+))?[ \t]*$|'
                  r'(?:set_option\s+\S+\s+\S+\s+in\s+)?(?:@\[[^\]\n]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*)'
                  r'(' + KW + r')\s+([^\s:(\[{]+))', re.M)
def decls_of(path):
    b = open(path, 'rb').read()
    s = b.decode('utf-8', errors='replace')
    if len(b) <= 200 * 1024:
        s = strip_comments(s)
    stack, res = [], []
    for m in LINE.finditer(s):
        if m.group(1):
            stack.append(('ns', m.group(2)))
        elif m.group(3):
            stack.append(('sec', m.group(4) or ''))
        elif m.group(5):
            if stack:
                stack.pop()
        else:
            mods, kw, name = m.group(7) or '', m.group(8), m.group(9)
            if 'private' in mods or (kw == 'instance' and name.startswith('(')):
                continue
            ns = '.'.join(x for k, x in stack if k == 'ns')
            res.append(name[7:] if name.startswith('_root_.') else ((ns + '.' + name) if ns else name))
    return res
where = {}
for dp, dn, fn in os.walk(ROOT + '/src'):
    for fname in fn:
        if fname.endswith('.lean'):
            pth = os.path.join(dp, fname)
            mod = os.path.relpath(pth, ROOT + '/src')[:-5].replace('/', '.')
            for dn_ in decls_of(pth):
                where.setdefault(dn_, set()).add(mod)
dups = sorted(x for x, s in where.items() if len(s) >= 2)
if MAXP == 0:
    print('PREFLIGHT manifest mismatches %d %s, duplicate declarations %d %s (over %d declarations), toolchain and Mathlib present %s, '
          'modules to compile %d, build2 exists %s, %s' %
          (len(bad), bad[:5], len(dups), dups[:5], len(where), ok_tools, len(order), os.path.exists(OUT), ts()))
    print('PREFLIGHT ' + ('PASS' if not bad and not dups and ok_tools else 'FAIL'))
    sys.exit(0 if not bad and not dups and ok_tools else 1)
assert not bad and not dups and ok_tools, 'preflight failed: mismatches %d, duplicate declarations %d' % (len(bad), len(dups))
assert not os.path.exists(OUT) and not os.path.exists(LOGS), 'build2/ or logs2/ exists: use a fresh tree copy'
for s, rel in man:
    if rel.startswith('build/'):
        dst = OUT + '/' + rel[len('build/'):]
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(ROOT + '/' + rel, dst)
        il = ROOT + '/' + rel[:-6] + '.ilean'
        if os.path.isfile(il):
            shutil.copyfile(il, dst[:-6] + '.ilean')
todo = set(order)
def imports_of(m):
    with open(ROOT + '/src/' + m + '.lean', 'rb') as f:
        s = f.read(262144).decode('utf-8', errors='replace')
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    res = []
    for line in s.split('\n'):
        mm = re.match(r'^\s*import\s+(.*)$', line)
        if mm:
            res += [x.replace('.', '/') for x in mm.group(1).split()]
        elif line.strip() and not line.strip().startswith('prelude'):
            break
    return [x for x in res if x in todo]
deps = {m: imports_of(m) for m in order}
est = {}
if os.path.isfile(ROOT + '/est.tsv'):
    for line in open(ROOT + '/est.tsv', encoding='utf-8'):
        if line.strip():
            k, v = line.rstrip('\n').split('\t')
            est[k] = float(v)
users = {m: [] for m in order}
for m in order:
    for d in deps[m]:
        users[d].append(m)
rank = {}
for m in reversed(order):
    rank[m] = est.get(m, 26.0) + max([rank[u] for u in users[m]] or [0.0])
prio = sorted(order, key=lambda m: -rank[m])
def flags(m):
    if m.startswith('StripIII'):
        return ['-s', '262144', '-DElab.async=false']
    if m.startswith('G2SJ/') or m.startswith('G2SJ3/'):
        return ['-s', '262144', '-DautoImplicit=false']
    return ['-s', '262144']
os.makedirs(LOGS, exist_ok=True)
os.makedirs(ROOT + '/tmp', exist_ok=True)
env = dict(os.environ, LEAN_PATH=DEPS + ':' + OUT, TMPDIR=ROOT + '/tmp')
peak = {}
def run_dag(mods, mk_cmd, logdir, tag):
    state = {m: 'wait' for m in mods}
    running = {}
    t00 = time.time()
    while True:
        for m, (p, t0, fh) in list(running.items()):
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid == 0:
                continue
            rc = os.waitstatus_to_exitcode(status)
            peak[(tag, m)] = ru.ru_maxrss
            fh.close()
            del running[m]
            state[m] = 'ok' if rc == 0 else 'fail'
            if tag == 'MOD':
                print('MOD %s rc=%d wall_s=%.1f maxrss_kB=%d' % (m, rc, time.time() - t0, ru.ru_maxrss), flush=True)
                if rc != 0:
                    print('FAIL %s\n%s\nEND FAIL %s' % (m, open(logdir + '/' + m.replace('/', '_') + '.log', encoding='utf-8',
                          errors='replace').read(1500), m), flush=True)
        if tag == 'MOD':
            for m in mods:
                if state[m] == 'wait' and any(state.get(d) in ('fail', 'skip') for d in deps[m]):
                    state[m] = 'skip'
                    print('SKIP %s (an import failed)' % m, flush=True)
        for m in (prio if tag == 'MOD' else mods):
            if m not in state:
                continue
            if len(running) >= MAXP:
                break
            if state[m] == 'wait' and (tag != 'MOD' or all(state.get(d) == 'ok' for d in deps[m])):
                os.makedirs(os.path.dirname(OUT + '/' + m), exist_ok=True)
                fh = open(logdir + '/' + m.replace('/', '_') + '.log', 'w', encoding='utf-8')
                running[m] = (subprocess.Popen(mk_cmd(m), stdout=fh, stderr=subprocess.STDOUT, env=env), time.time(), fh)
                state[m] = 'run'
        if not running and not any(s == 'wait' for s in state.values()):
            return state, time.time() - t00
        time.sleep(0.5)
print('BUILD START %s root=%s MAXP=%d THREADS=%d modules=%d out=%s' % (ts(), ROOT, MAXP, THREADS, len(order), OUT), flush=True)
state, wall = run_dag(order, lambda m: [LEAN, '-R', ROOT + '/src', '-j', str(THREADS)] + flags(m) + ['-o', OUT + '/' + m + '.olean',
                      '-i', OUT + '/' + m + '.ilean', ROOT + '/src/' + m + '.lean'], LOGS, 'MOD')
c = {}
for s in state.values():
    c[s] = c.get(s, 0) + 1
if c.get('ok', 0) == len(order):
    print('BUILD DONE %s modules=%d total_wall_s=%.0f' % (ts(), len(order), wall), flush=True)
else:
    print('BUILD FAIL %s %s total_wall_s=%.0f' % (ts(), sorted(c.items()), wall), flush=True)
with open(ROOT + '/PEAK_RSS.tsv', 'w', encoding='utf-8') as fh:
    fh.write('module\tpeak_rss_kB\n' + ''.join('%s\t%d\n' % (m, v) for (t, m), v in sorted(peak.items()) if t == 'MOD'))
pk = sorted(((v, m) for (t, m), v in peak.items() if t == 'MOD'), reverse=True)
if pk:
    print('PEAK_RSS max %.1f GB (%s); modules over 8 GB: %d' % (pk[0][0] * 1024 / 1e9, pk[0][1], sum(1 for v, m in pk if v * 1024 > 8e9)), flush=True)
if state.get('G2Num/T3FinalE') == 'ok' and state.get('G2Num/T3FinalSJ4') == 'ok' and state.get('G2Num/T3FinalSJ3') == 'ok':
    with open(ROOT + '/AXIOMS.txt', 'w', encoding='utf-8') as fh:
        rc = subprocess.call([LEAN, '-R', ROOT + '/src', '-j', str(THREADS), '-s', '262144', ROOT + '/src/G2Num/T3FinalAxioms.lean'],
                             stdout=fh, stderr=subprocess.STDOUT, env=env)
    print('AXIOMS rc=%d written to %s/AXIOMS.txt %s' % (rc, ROOT, ts()), flush=True)
if LINT:
    built = [m for m in order if state[m] == 'ok']
    LL = ROOT + '/lint_logs'
    os.makedirs(LL, exist_ok=True)
    lstate, lwall = run_dag(built, lambda m: [LEAN, '-R', ROOT + '/src', '-j', str(THREADS), '-s', '262144', '-DautoImplicit=false']
                            + (['-DElab.async=false'] if m.startswith('StripIII') else []) + [ROOT + '/src/' + m + '.lean'], LL, 'LINT')
    n = 0
    with open(ROOT + '/LINT.tsv', 'w', encoding='utf-8') as f:
        f.write('module\tnames\tfirst_error\n')
        for m in built:
            if lstate[m] == 'ok':
                continue
            txt = open(LL + '/' + m.replace('/', '_') + '.log', encoding='utf-8', errors='replace').read()
            names = sorted(set(re.findall(r"[Uu]nknown (?:identifier|universe level) [`']([^`']+)[`']", txt)))
            err = next((l for l in txt.split('\n') if ': error' in l), '')
            f.write('%s\t%s\t%s\n' % (m, ','.join(names), err[:300]))
            n += 1
    print('LINT done %s modules elaborated %d, needing autoImplicit %d (LINT.tsv), wall_s=%.0f' % (ts(), len(built), n,
          lwall), flush=True)
