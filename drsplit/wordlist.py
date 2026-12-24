# Lemma check at 2 and 3 loops, all irreducible words: if h_A(v)<=h_U(v), then v+ and v- satisfy it too and h_U(v)=h_U(v+)+h_U(v-).
import itertools,numpy as np
from rays import polys
def words(n):
    out=set()
    for p in itertools.permutations([i for i in range(n)]*2):
        seen=[];q=[]
        for c in p:
            if c not in seen: seen.append(c)
            q.append(seen.index(c))
        q=tuple(q)
        if all(set(q[:k])&set(q[k:]) for k in range(1,2*n)): out.add(q)
    return sorted(out)
