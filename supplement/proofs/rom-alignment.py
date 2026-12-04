"""Align the R1 listing with the released v7.0.0 evaluator listing.

Every control target (next, zero) is replaced by a symbolic name: a label name with its
absolute-PC suffix removed when the target carries a label, the absolute codes 0 and 1 as
they are, and otherwise the offset relative to the row. The two row sequences are then
aligned with difflib, and each changed R1 row is attributed to the innermost listed region
that contains it. Python 3, standard library only; reads the two listings, writes nothing.

    python proofs/rom-alignment.py            # summary
    python proofs/rom-alignment.py --blocks   # also every non-equal block
"""
import collections, difflib, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def load(rel):
    with open(os.path.join(ROOT, rel), encoding='utf8') as f:
        return json.load(f)

v7 = load('v7/LISTINGS/compact-evaluator.json')
r1 = load('machines/LISTINGS/compact-evaluator.json')
assert v7['slots'] == r1['slots'], 'register slots differ'

def labels_by_pc(prog):
    by = {}
    for name, pc in prog['labels'].items():
        by.setdefault(pc, set()).add(re.sub(r'@\d+', '@', name))
    return by

def normalized(prog):
    by = labels_by_pc(prog)
    out = []
    for i, row in enumerate(prog['rows']):
        pc = i + 2
        t = dict(row)
        for k in ('next', 'zero'):
            if k in t:
                target = t[k]
                if target in (0, 1):
                    t[k] = ('abs', target)
                elif target in by:
                    t[k] = ('label', sorted(by[target]))
                else:
                    t[k] = ('rel', target - pc)
        out.append(json.dumps(t, sort_keys=True))
    return out

a, b = normalized(v7), normalized(r1)
ops = [op for op in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes() if op[0] != 'equal']
print('v7 rows', len(a), '; R1 rows', len(b), '; non-equal blocks', len(ops))
only_a = sum(i2 - i1 for _, i1, i2, _, _ in ops)
only_b = sum(j2 - j1 for _, _, _, j1, j2 in ops)
print('rows of v7 in non-equal blocks:', only_a, '; rows of R1 in non-equal blocks:', only_b)
regions = sorted(((lo, hi, name) for name, (lo, hi) in r1['regions'].items()), key=lambda x: x[1] - x[0])
def region(pc):
    return next((re.sub(r'@\d+', '@', n) for lo, hi, n in regions if lo <= pc <= hi), 'outside every listed region')
blocks, rows_r1, rows_v7 = collections.Counter(), collections.Counter(), collections.Counter()
for tag, i1, i2, j1, j2 in ops:
    name = region(j1 + 2)  # a block lies in one region; a pure deletion is placed at its R1 position
    assert all(region(pc) == name for pc in range(j1 + 2, j2 + 2)), 'block spans regions'
    blocks[name] += 1; rows_r1[name] += j2 - j1; rows_v7[name] += i2 - i1
print('non-equal blocks by innermost listed R1 region: blocks, R1 rows, v7 rows')
for name in sorted(blocks, key=lambda x: (-blocks[x], x)):
    print('%7d %7d %7d  %s' % (blocks[name], rows_r1[name], rows_v7[name], name))
if '--blocks' in sys.argv:
    for tag, i1, i2, j1, j2 in ops:
        print('%s v7[%d..%d) R1[%d..%d)' % (tag, i1 + 2, i2 + 2, j1 + 2, j2 + 2))
