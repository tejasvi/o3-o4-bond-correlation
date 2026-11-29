#!/usr/bin/env python3
# check_release.py: read-only check of a finished build of this tree (python3 build_release.py MAXP THREADS > BUILD.log 2>&1): one
# BUILD DONE line in BUILD.log, a MOD rc=0 line and an object in build2/ for every module of order.txt, the pinned replay objects of
# build/ unchanged (SHA256SUMS), and in AXIOMS.txt for each of the twelve top theorems exactly the expected axioms: the three standard
# ones (propext, Classical.choice, Quot.sound) and, per replay family, the native evaluation axioms of its modules. Writes
# BUILT_OLEANS.sha256 when every check passes.
import hashlib, os, re
T = os.path.dirname(os.path.abspath(__file__))
def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()
order = [l.strip() for l in open(T + '/order.txt', encoding='utf-8') if l.strip()]
log = open(T + '/BUILD.log', encoding='utf-8', errors='replace').read()
done = re.findall(r'^BUILD DONE .*$', log, re.M)
ok = set(re.findall(r'^MOD (\S+) rc=0 ', log, re.M))
bad = [m for m in order if m not in ok]
noole = [m for m in order if not os.path.isfile(T + '/build2/' + m + '.olean')]
pinbad = 0
for line in open(T + '/SHA256SUMS', encoding='utf-8'):
    s, rel = line.rstrip('\n').split('  ', 1)
    if rel.startswith('build/') and sha(T + '/' + rel) != s:
        pinbad += 1
ax = open(T + '/AXIOMS.txt', encoding='utf-8', errors='replace').read() if os.path.isfile(T + '/AXIOMS.txt') else ''
fams = ['R5xN4', 'R5xN3F', 'R4X', 'R3Y']
res = {}
for name, body in re.findall(r"'(G2Num\.T3Final\.\w+)' depends on axioms: \[([^\]]*)\]", ax, re.S):
    names = [x.strip() for x in body.replace('\n', ' ').split(',') if x.strip()]
    std = [x for x in names if x in ('propext', 'Classical.choice', 'Quot.sound')]
    cnt = [len(set(x for x in names if re.fullmatch(r'G2Num\.%s\.ok\d+\._native\.native_decide\.ax_1_1' % f, x))) for f in fams]
    other = sorted(set(names) - set(std) - set(x for x in names if re.match(r'G2Num\.(R5xN4|R5xN3F|R4X|R3Y)\.ok\d+\._native', x)))
    res[name] = (len(std),) + tuple(cnt) + (other,)
want = {'n4_stages': (3, 0, 0, 0, 0), 'T3_N4_final': (3, 177, 0, 0, 0), 'T3_final_D': (3, 177, 191, 0, 0),
        'n3_stages': (3, 0, 0, 0, 0), 'T3_N3_final': (3, 0, 191, 0, 0), 'T3_final_E': (3, 177, 191, 0, 0),
        'T3_N4_closed_of': (3, 177, 0, 116, 0), 'T3_N4_closed': (3, 177, 0, 116, 0), 'T3_N3_closed_of': (3, 0, 191, 0, 115),
        'T3_final_closed_of': (3, 177, 191, 116, 115), 'T3_N3_closed': (3, 0, 191, 0, 115), 'T3_final_closed': (3, 177, 191, 116, 115)}
axok = all(res.get('G2Num.T3Final.' + k) == v + ([],) for k, v in want.items())
print('BUILD DONE lines', len(done), '| modules', len(order), 'not ok', len(bad), bad[:10], '| missing objects', len(noole),
      '| pinned replay objects changed', pinbad)
for k, v in want.items():
    print('axioms', k, '(standard, R5xN4, R5xN3F, R4X, R3Y, other) =', res.get('G2Num.T3Final.' + k), 'expected', v + ([],))
if os.path.isfile(T + '/LINT.tsv'):
    rows = [l.split('\t')[:2] for l in open(T + '/LINT.tsv', encoding='utf-8').read().split('\n')[1:] if l]
    print('LINT modules relying on automatically bound implicits', len(rows), rows)
allok = len(done) == 1 and not bad and not noole and pinbad == 0 and axok
if allok:
    with open(T + '/BUILT_OLEANS.sha256', 'x', encoding='utf-8') as f:
        for m in order:
            f.write('%s  build2/%s.olean\n' % (sha(T + '/build2/' + m + '.olean'), m))
print('ALL CHECKS PASS' if allok else 'CHECK FAILED')
