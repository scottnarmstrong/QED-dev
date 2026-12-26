#!/usr/bin/env python3
"""Produce exact facet rows of the 47 raw chord LP polynomials.

Only the Python standard library is needed. Completeness rests on the
three-kinds-of-cuts lemma in NewtonCuts and NewtonHull, and the finite
tests explained in the study. These data are not a Lean proof of the
polynomial identity for each graph.
"""
from collections import Counter
from itertools import combinations
from math import gcd
import argparse, csv
from open_routes import polynomial,ROOT

N,L = 11,4
PH = (1<<L)-1
ALL = (1<<N)-1

def bits(S):
    while S:
        a = S & -S
        yield a
        S ^= a

def mask(I):
    return sum(1<<i for i in I)

def vec(S):
    return tuple((S>>i)&1 for i in range(N))

def extrank(gens):
    """Exact rank over Q via fraction-free row elimination with primitive rows."""
    basis = {}
    for row in gens:
        v = row
        for k in range(len(v)):
            if not v[k]:
                continue
            if k not in basis:
                d = gcd(*v)
                basis[k] = tuple(x//d for x in v)
                break
            w = basis[k]
            v = tuple(w[k]*x-v[k]*y for x,y in zip(v,w))
        if len(basis)==N: # all callers have an a priori bound of N
            break
    return len(basis)

def families(word):
    B,V,U,F = polynomial(word)
    bases = {mask(I) for I in U}
    assert PH in bases
    for i,row in enumerate(B,L):
        for j,linked in enumerate(row):
            assert linked==int(PH^(1<<j)^(1<<i) in bases)
    # Every corner occurs. Every remaining monomial lies at the midpoint
    # of two corners, via its two possible choices of a distinguished electron.
    corners = {(b,0) for b in bases}
    corners |= {(b,i) for b in bases for i in bits(b & ~PH)}
    for b,e in corners:
        if e:
            t = (e.bit_length()-1,)
            key = tuple(sorted([i.bit_length()-1 for i in bits(b)]+list(t)))
            assert key in F
    for I in F:
        if len(set(I))==L:
            i, = [i for i,count in Counter(I).items() if count==2]
            assert (mask(set(I)),1<<i) in corners
        else:
            s = mask(I)
            assert sum((s^i) in bases for i in bits(s&~PH))>=2
    # r(S) is the largest cardinality of an independent subset.
    independent = {0}
    for b in bases:
        j=b
        while j:
            independent.add(j)
            j = (j-1)&b
    r = [0]*(ALL+1)
    for s in range(1,ALL+1):
        r[s] = s.bit_count() if s in independent else max(r[s^i] for i in bits(s))
    # A bound on S only needs to be kept if S is a flat. Nonnegative
    # coordinates account for the other subsets. Complement for the lower cut.
    cuts = {}
    def add(u,b,kind):
        d = gcd(*u,b)
        assert d
        a = tuple(x//d for x in u)+(b//d,)
        cuts.setdefault(a,kind)
    for i in range(N):
        add(vec(1<<i),0,'coordinate')
    for s in range(ALL+1):
        if not all(r[s|i]>r[s] for i in bits(ALL^s)):
            continue
        if r[s]<L:
            add(vec(ALL^s),r[s]-L,'lower')
        if s&~PH:
            add([-x for x in vec(s)],r[s]+1,'upper')
    # For each photon subset use the largest closed cut with those photons.
    for t in range(1,PH+1):
        u = [-2*((t>>j)&1) for j in range(L)]
        u += [-int(not any(row[j] and not (t>>j)&1 for j in range(L))) for row in B]
        add(u,2*t.bit_count(),'weighted')
    # Corner span is full by the two directions for each incidence, as in
    # ChordMonomials. Retain exactly the hyperplanes with rank N on their face.
    columns = [tuple(x+y for x,y in zip(vec(b),vec(e)))+(1,) for b,e in sorted(corners)]
    facets = {}
    for row,kind in sorted(cuts.items()):
        support = [sum(x*y for x,y in zip(v,row)) for v in columns]
        assert min(support)>=0
        if sum(z==0 for z in support)>=N and extrank(v for v,z in zip(columns,support) if z==0)==N:
            facets[row]=kind
    return sorted(bases),corners,cuts,facets

def build():
    rows = list(csv.DictReader((ROOT/'open_routes.tsv').read_text().splitlines(),delimiter='\t'))
    stats = ['parent_id\tword\tbases\tcorners\tcompact_cuts\tfacets\tcoordinate\tlower\tupper\tweighted\tmin_line_slack']
    table = ['parent_id\tword\tkind\t'+'\t'.join('p'+str(i+1) for i in range(4))+
             '\t'+'\t'.join('e'+str(i+1) for i in range(7))+'\tb']
    for row in rows:
        w=row['word']
        B,C,A,F = families(w)
        counts = Counter(F.values())
        direction = tuple(map(int,row['line_weights'].split(',')))+(33,)
        gap = min(sum(x*y for x,y in zip(row,direction)) for row in F)
        assert gap>0 and len(B)==int(row['U_terms'])
        entries = [len(B),len(C),len(A),len(F)]+[counts[k] for k in
                ('coordinate','lower','upper','weighted')]+[gap]
        stats.append('\t'.join([row['parent_id'],w]+list(map(str,entries))))
        for f,k in F.items():
            table.append('\t'.join([row['parent_id'],w,k]+list(map(str,f))))
    return {'newton_stats.tsv':'\n'.join(stats)+'\n','newton_facets.tsv':'\n'.join(table)+'\n'}

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts = parser.parse_args()
    for filename,contents in build().items():
        p = ROOT/filename
        if opts.write:
            p.write_text(contents)
        else:
            assert p.read_text()==contents, f'{filename} differs'
        print(filename,'OK')
