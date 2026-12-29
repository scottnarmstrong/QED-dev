"""rows.py : the stored rows of the joint target for all 17 hosts, from plans/v/target/w/d12456.d (proved equal to the sum of the 618 terms, row by
row, in plans/v/joint478target/REPORT.md). Writes target/Host<k>.lean (row form of set 3 with marks for the zero sectors), target/rows.tsv
(host, 14 exponents, mark, seven coefficients in d - 4) and target/Target.lean. hostfile.py compares the rows with the sums of the registers."""
import sys, math, hashlib, collections, json
sys.dont_write_bytecode = True; J = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/'); sys.path[:0] = [J]
import hostfile as hf
OUT = J + 'target/'; NS = 'QED.FourLoop.GroupV.OtherFive'
def read():
    R = collections.defaultdict(list)
    for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/target/w/d12456.d')):
        w = l.split(); n = int(w[16]); p = [0] * 7; assert len(w) == 17 + 3 * n
        for i in range(n):
            a, b, c = int(w[17 + 3 * i]), int(w[18 + 3 * i]), int(w[19 + 3 * i]); assert b == 0; p[a] += c
        q = [sum(p[j] * math.comb(j, k) * 4 ** (j - k) for j in range(k, 7)) for k in range(7)]; assert any(q)      # d = 4 + (d - 4)
        R[int(w[1])].append((tuple(map(int, w[2:16])), q))
    return R
def packed(h, L):
    Z = hf.zeros(h); rows = sorted((hf.label([x + 6 for x in e]) + (h << 56), q) for e, q in L)
    for e, _ in L: assert all(-6 <= x <= 9 for x in e) and max(e[11:]) <= 0
    assert len({y for y, _ in rows}) == len(rows); return [hf.packrow(y, q, hf.mark(y & (1 << 56) - 1, Z)) for y, q in rows]
def main():
    R = read(); tot = mk = 0; cfg = dict(what='the sets 1, 2, 4, 5 and 6', tns=NS); assert set(R) == set(range(17)); C = {}
    with open(OUT + 'rows.tsv', 'w') as f:
        f.write('# host, exponents of the 14 variables, mark (0, or 1 + place in zeros), coefficients of (d-4)^0..6\n')
        for h in range(17):
            seq = packed(h, R[h]); m = sum(1 for x in seq if x >> 64 & 255); tot += len(seq); mk += m; C[h] = (len(seq), m)
            for x in seq: f.write('\t'.join([str(h), ' '.join(str((x >> 4 * i & 15) - 6) for i in range(14)), str(x >> 64 & 255), ' '.join(str((x >> 72 + 24 * i & 0xffffff) - (1 << 23)) for i in range(7))]) + '\n')
            hf.target(OUT + 'Host%d.lean' % h, h, seq, cfg); print(h, *C[h], flush=True)
    imp = ''.join('public import %s.Target.Host%d\n' % (NS, h) for h in range(17))
    open(OUT + 'Target.lean', 'w').write(hf.HEAD + imp + f'''public import QED.FourLoop.GroupV.TargetCoefficients

/-!
# The target of the sets 1, 2, 4, 5 and 6

One target for the five sets together, with {tot} labels on the 17 hosts; {mk} of them belong to zero
sectors and have a mark. `otherFiveTarget.coefficientsOf` is the coefficient of a label as a list, for
the traces and for the tables of relations.
-/

@[expose] public section

namespace {NS}

/-- The stored numbers for each host. -/
noncomputable def targetChunks : Fin 17 → List ℕ :=
  ![{", ".join("targetChunks%d" % h for h in range(9))},
    {", ".join("targetChunks%d" % h for h in range(9, 17))}]

/-- **The target of the sets 1, 2, 4, 5 and 6.** -/
noncomputable def otherFiveTarget : TargetRows.Data where
  B := targetChunks
  ok k := by
    fin_cases k
    exacts [{", ".join("targetBlock%d" % h for h in range(6))},
      {", ".join("targetBlock%d" % h for h in range(6, 12))},
      {", ".join("targetBlock%d" % h for h in range(12, 17))}]

end {NS}
'''); print('rows', tot, 'marked', mk)
def rows_of(h):
    """the rows of one host as numbers, from the Lean file"""
    import re
    t = re.search(r'target_rows targetChunks%d r"([^"]*)"' % h, open(OUT + 'Host%d.lean' % h).read())[1]; o = []
    for w in t.split():
        x = sum((ord(c) - 48) << 6 * i for i, c in enumerate(w)); o += [x >> 256 * i & (1 << 256) - 1 for i in range(32)]
    return [x for x in o if x]
if __name__ == '__main__': main()
