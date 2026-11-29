#!/usr/bin/env python3
"""far_crude_reader_v1 (pk02, CODEDIR, 2026-11-08): the certified entry point for a FAR_CRUDE_v1 record (NOTE_FAR_CRUDE_v1 sect. 4).

load(path, out_path, expected_sha256, expected_N) returns {'items': {key: (X300, p, c)}, 'w': {key: w}, 'names': {kind: {name: key}},
'graphs': {G: {...}}, 'sha256': ...}. X300 and c are exact Fractions, p and w ints. For every call key and every J >= 300 the record's claim is
X(J) <= X300 (J/300)^p e^(-c (J - 300)).
- out_path is the output of the far_crude_v1 run that wrote the record. Its VERDICT lines must be exactly ['VERDICT VALID'], and exactly one
  RECORD line must name the record's base name with the sha256 of its bytes, which must also equal the consumer's expected_sha256.
- The format and the claim text must be exact; N must be the consumer's; J_MIN must be 300.
- The item keys must be exactly CALL_KEYS (the 29 distinct calls of OUTER_FAR3_CALLS_v2), and the names map exactly NAMES (kt_cert_v1_8
  far_mixed's FLOAT-IN names per kind, l.1583-1612).
- X300 and c must be exact 'p/q' strings with X300 > 0 and c > 0; p and w must be ints (not bools) with 0 <= p <= 8 and 0 <= w <= 2.
The reader computes nothing transcendental; consumers evaluate the law with their own outward rounding.
"""
import hashlib, json, os, re
from fractions import Fraction

FORMAT = 'FAR_CRUDE_v1'
J_MIN = 300
CLAIM = ("for every call k of OUTER_FAR3_CALLS_v2 and every J >= 300: X_k(J) <= X300_k (J/300)^p_k e^(-c_k (J - 300)), where X_k(J) is "
         "the integral of |F_k| over the far region of kt_cert's outer_far3 on the call's graph, relative to that graph's main term "
         "(NOTE_FAR_CRUDE_v1 sect. 1)")
KINDS = ('t', 'e1', 'e3', 'h', 'a', 'am', 'h1', 'h3')
HOOK = ('h', 'h1', 'h3', 't')                                 # kt_cert_v1_8 l.687: hf = 2J
SRC = {'h': 'psi', 't': 'psi', 'e1': 'e1', 'e3': 'e3', 'h1': 'e1', 'h3': 'e3', 'a': 'a_src', 'am': 'am_src'}
G_OF = {'t': ('psi', 'e1', 'e3', 'e2'), 'am': ('e2',)}        # OUTER_FAR3_CALLS_v2 'G'; every other kind ('psi', 'e1', 'e3')
CODES = ('psi', 'e1', 'e2', 'e3', 'a_src', 'am_src')
COLS = {'E4': ((0, 1, 2), (9, 10, 11)), 'E3': ((0, 1, 2), (6, 7, 8)), 'ED': ((0, 1, 2), (3, 4, 5))}
TOP_KEYS = frozenset(('format', 'claim', 'N', 'J_MIN', 'note', 'code', 'inputs', 'graphs', 'items', 'names'))
ITEM_KEYS = frozenset(('graph', 'codes', 'supF', 'mF', 'X300', 'X300_dec', 'p', 'c', 'c_dec', 'w'))
GRAPH_KEYS = frozenset(('chart', 'far', 'lam_star', 'r', 'a_V', 'a_kt', 'V300', 'V300_dec', 'c', 'c_dec'))
PQ = re.compile('[0-9]+/[0-9]+')
HEX64 = re.compile('[0-9a-f]{64}')


def kind_names(kind):
    """{FLOAT-IN name: call key} of one kind, in far_mixed's order and orientation (kt_cert_v1_8 l.1583-1612): oSS on E4 (kinds a, am: on
    ED), oS_<g> on E3 (a, am: ED) with the source on the first column, oD_<g>_<h> on ED for g <= h in the kind's G."""
    G = G_OF.get(kind, ('psi', 'e1', 'e3'))
    s = SRC[kind]
    one, two = ('ED', 'ED') if kind in ('a', 'am') else ('E4', 'E3')
    out = {'oSS': '%s:%s:%s' % (one, s, s)}
    for g in G:
        out['oS_%s' % g] = '%s:%s:%s' % (two, s, g)
    for i, g in enumerate(G):
        for h in G[i:]:
            out['oD_%s_%s' % (g, h)] = 'ED:%s:%s' % (g, h)
    return out


def weight_power(kind, name):
    """the J-power of the item's weight in far_mixed: (2J)^2 on oSS and 2J on oS_g for the hook kinds, else 0 (SPEC_M4_LAW_v1 sect. 2.2)."""
    if kind in HOOK and name == 'oSS':
        return 2
    if kind in HOOK and name.startswith('oS_'):
        return 1
    return 0


NAMES = {k: kind_names(k) for k in KINDS}
CALL_KEYS = frozenset(v for d in NAMES.values() for v in d.values())
W_OF = {key: max(weight_power(k, n) for k in KINDS for n, v in NAMES[k].items() if v == key) for key in CALL_KEYS}
if len(CALL_KEYS) != 29:
    raise ValueError('far_crude_reader_v1: %d call keys, expected the 29 distinct calls of OUTER_FAR3_CALLS_v2' % len(CALL_KEYS))


def _pq(v, what, positive=True):
    if not isinstance(v, str) or not PQ.fullmatch(v):
        raise ValueError('%s: %r is not an exact p/q string' % (what, v))
    f = Fraction(v)
    if positive and not f > 0:
        raise ValueError('%s: %s is not > 0' % (what, v))
    return f


def _int(v, what, lo, hi):
    if isinstance(v, bool) or not isinstance(v, int) or not lo <= v <= hi:
        raise ValueError('%s: %r is not an int in [%d, %d]' % (what, v, lo, hi))
    return v


def _bound(name, data, out_text, expected_sha256):
    if not isinstance(expected_sha256, str) or not HEX64.fullmatch(expected_sha256):
        raise ValueError('the consumer must pass the expected sha256 as 64 lower-case hex digits')
    sha = hashlib.sha256(data).hexdigest()
    if sha != expected_sha256:
        raise ValueError('%s: sha256 %s is not the expected %s' % (name, sha, expected_sha256))
    lines = out_text.split('\n')
    if [ln for ln in lines if ln.startswith('VERDICT')] != ['VERDICT VALID']:
        raise ValueError("%s: the run output's VERDICT lines are not exactly ['VERDICT VALID']" % name)
    hit = [ln.split() for ln in lines if ln.startswith('RECORD ') and len(ln.split()) == 3 and ln.split()[1] == name]
    if len(hit) != 1 or hit[0][2] != sha:
        raise ValueError('%s: the run output does not name this file with its sha256 on exactly one RECORD line' % name)
    return sha


def _parse(rec, name, expected_N):
    if isinstance(expected_N, bool) or expected_N not in (3, 4):
        raise ValueError('the consumer must pass expected_N as the int 3 or 4, not %r' % (expected_N,))
    if not isinstance(rec, dict) or set(rec) != TOP_KEYS:
        raise ValueError('%s: top-level fields %s, expected exactly %s' % (name, sorted(rec) if isinstance(rec, dict) else rec,
                                                                          sorted(TOP_KEYS)))
    if rec['format'] != FORMAT or rec['claim'] != CLAIM:
        raise ValueError('%s: not a FAR_CRUDE_v1 record (format %r; the claim must be the certified text exactly)' % (name, rec['format']))
    if rec['N'] != expected_N or isinstance(rec['N'], bool):
        raise ValueError('%s: N %r, expected %r' % (name, rec['N'], expected_N))
    if rec['J_MIN'] != J_MIN or isinstance(rec['J_MIN'], bool):
        raise ValueError('%s: J_MIN %r, expected %d' % (name, rec['J_MIN'], J_MIN))
    if rec['names'] != {k: dict(v) for k, v in NAMES.items()}:
        raise ValueError('%s: the names map is not far_mixed\'s (NAMES)' % name)
    gr = rec['graphs']
    if not isinstance(gr, dict) or set(gr) != set(COLS):
        raise ValueError('%s: graphs %s, expected exactly %s' % (name, sorted(gr) if isinstance(gr, dict) else gr, sorted(COLS)))
    graphs = {}
    for g, d in gr.items():
        if not isinstance(d, dict) or set(d) != GRAPH_KEYS:
            raise ValueError('%s: graph %s fields, expected exactly %s' % (name, g, sorted(GRAPH_KEYS)))
        graphs[g] = {'V300': _pq(d['V300'], '%s V300' % g), 'c': _pq(d['c'], '%s c' % g)}
    items = rec['items']
    if not isinstance(items, dict) or set(items) != CALL_KEYS:
        raise ValueError('%s: the item keys are not exactly the 29 calls (missing %s, extra %s)' % (
            name, sorted(CALL_KEYS - set(items or ())), sorted(set(items or ()) - CALL_KEYS)))
    out, w = {}, {}
    for key, d in items.items():
        if not isinstance(d, dict) or set(d) != ITEM_KEYS:
            raise ValueError('%s: item %s fields, expected exactly %s' % (name, key, sorted(ITEM_KEYS)))
        g, ca, cb = key.split(':')
        if d['graph'] != g or d['codes'] != [ca, cb]:
            raise ValueError('%s: item %s names graph %r and codes %r' % (name, key, d['graph'], d['codes']))
        x300 = _pq(d['X300'], '%s X300' % key)
        c = _pq(d['c'], '%s c' % key)
        if c != graphs[g]['c']:
            raise ValueError('%s: item %s has c %s, not its graph\'s %s' % (name, key, d['c'], gr[g]['c']))
        p = _int(d['p'], '%s p' % key, 0, 8)
        if _int(d['mF'], '%s mF' % key, 0, 8) != p:
            raise ValueError('%s: item %s has p != mF' % (name, key))
        wk = _int(d['w'], '%s w' % key, 0, 2)
        if wk != W_OF[key]:
            raise ValueError('%s: item %s has w %r, expected %r' % (name, key, wk, W_OF[key]))
        sup = d['supF']
        if not isinstance(sup, dict) or not sup:
            raise ValueError('%s: item %s has no supF coefficients' % (name, key))
        for dg, cf in sup.items():
            if not re.fullmatch('-?[0-9]+', dg) or int(dg) > p:
                raise ValueError('%s: item %s supF degree %r (top degree must be p)' % (name, key, dg))
            _pq(cf, '%s supF[%s]' % (key, dg))
        if str(p) not in sup:
            raise ValueError('%s: item %s supF has no term of degree p = %d' % (name, key, p))
        out[key], w[key] = (x300, p, c), wk
    return {'items': out, 'w': w, 'names': {k: dict(v) for k, v in NAMES.items()}, 'graphs': graphs}


def loads(data, out_text, name, expected_sha256, expected_N):
    """load in memory: data the record's bytes, out_text its run output, name the record file's base name."""
    sha = _bound(name, data, out_text, expected_sha256)
    res = _parse(json.loads(data.decode()), name, expected_N)
    res['sha256'] = sha
    return res


def load(path, out_path, expected_sha256, expected_N):
    """the only certified entry point for a FAR_CRUDE_v1 record file; out_path is the output of the run that wrote it."""
    with open(path, 'rb') as fh:
        data = fh.read()
    with open(out_path) as fh:
        out_text = fh.read()
    return loads(data, out_text, os.path.basename(path), expected_sha256, expected_N)
