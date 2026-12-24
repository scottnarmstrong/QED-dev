from lnum import *; import json
N,DEL,ND=load(); D=N.to_dict(); g3=lambda e:int(e[2]+e[5]+e[7]+2*e[8])
print('fgNum: max power of c33',max(int(e[8]) for e in D),'; max degree in k3',max(map(g3,D)),'; terms with c33',sum(1 for e in D if e[8]),'; fgNumD max power of c33',max(int(e[8]) for e in ND.to_dict()))
# only the part of k3-degree 3 or 2 enters the letter A
J=json.load(open('../at/f3g.json')); an=J['atomnames']; sw=dict(r00='r11',r11='r00',r01='r01',r02='r12',r12='r02',r22='r22',m2='m2',u0='u1',u1='u0',m0='m1',m1='m0'); T={tuple(sorted((an[a],k) for a,k in m)):c for c,m in J['terms'][0]['num']}; bad=[]
for m,c in T.items():
    s=(-1)**sum(k for a,k in m if a in('m0','m1')); w=T.get(tuple(sorted((sw[a],k) for a,k in m)))
    if w!=[s*x for x in c]: bad.append(m)
print('data term 1: monomials without mirror partner',len(bad),bad[:16])
import collections; print('labels: lines above?',max(max(abs(x) for x in c) for _,c in table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')))
