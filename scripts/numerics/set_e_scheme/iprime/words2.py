"""Labels with two soft photons: all chord words of two photons, all gaps for the external vertex, irreducible skeletons only.
A segment covered by {1}, {2}, {1,2} gives D1, D2, D12; the segment that holds the vertex counts twice. Photon 1 opens first.
Then the soft rows (self-energy of photon 2 on a line of photon 1: D12 -> D2 with the extra pole of the insertion) and T_C images (tc_labels.out)."""
import itertools
seen = {}
for w in ('1122', '1212', '1221'):
    cov = [{x for x in '12' if w[:i].count(x) == 1} for i in range(1, 4)]
    for g in (1, 2, 3):
        L = cov[:g] + cov[g - 1:]            # vertex splits segment g
        if any(not c for c in cov): print(w, 'gap', g, 'reducible (a line without photon)'); continue
        n = tuple(sum(c == set(s) for c in L) for s in ('1', '2', '12')); seen[w, g] = n
        both = (n[0] > 0) + (n[1] > 0) + (n[2] > 0) >= 2
        print(w, 'gap', g, 'label', list(n), 'poles', sum(n), 'both momenta in independent denominators:', both)
print('with photon names exchanged: [i,j,k] -> [j,i,k]; rows: [3,1,0], [1,3,0]; T_C images: [2,2,0], p.k2 [2,2,0], [3,1,0] (and exchanged)')
