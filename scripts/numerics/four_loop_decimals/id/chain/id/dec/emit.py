"""Writes closed.json, the closed system."""
import store,json
D=store.load(open('exactF.json','r')); C=store.load(open('closed_basis.json','r')); nm=D['names']
P=lambda q:[[int(a),int(b),int(c)] for (a,b),c in sorted(q.items())]; R=lambda x:[P(x[0]),P(x[1])]
j=dict(about="I(d), closed system. rational function = [num,den], polynomial = [[power of d, power of s, coefficient],..]. Master a = (d-4)^k * label (3 loops, divided by Gamma(3-d/2)^3); label = [sector of pilot/all.json, exponents] (exponent -n = power n of p_u.p_v). "
 "D: d/ds of the masters. w0,w1: W = 8 d^2/ds^2 (s V) = w0 + (o(1)-part of factor 3)*w1, coefficients in the masters, points at rest and products of lower loops already removed/identified. f_i = sum C_ia master_a; C'+C D = B C + R with B = A + (d-4)*lam (x) e_W, R = O(d-4). Exact in Q(d,s), from the three-loop reduction; NOT proved in Lean.",
 masters=[dict(name=nm[i],label=[l[0][0],list(l[0][1])],k=l[1]) for i,l in enumerate(D['labels'])],
 D=[[[a,*R(x)] for a,x in sorted(v.items())] for v in D['A']],w0=[[a,*R(x)] for a,x in sorted(D['w'][0].items())],w1=[[a,*R(x)] for a,x in sorted(D['w'][1].items())],
 f=C['f'],C=[[[nm.index(a),*R(x)] for a,x in v.items()] for v in C['C']],A=[[[a,*R(x)] for a,x in sorted(r.items())] for r in C['A']],lam=[R(x) for x in C['lam']])
json.dump(j,open('closed.json','w'),separators=(',',':')); print([len(json.dumps(j[k])) for k in j])
