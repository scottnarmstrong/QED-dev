"""Ten-family bookkeeping: every forest term, its sign, its maximal elements, what each element contracts to, and the counterterm it pairs with; plus multiplicity checks."""
import itertools, collections
from uv import UVS, IRS
FO=dict(a="1 P Q A B AB PA QB",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE",c="1 P Q",d="1 P Q A PA QA",
 e="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE",f="1 P Q A PA QA",g="1 P Q A PA QA D AD",
 h="1 A B AB C AC BC ABC D AD BD ABD E AE BE ABE DC ADC EC BEC",i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD")
# element types (sections 4, 6, 7a, 8 of SETE-RESIDUAL): kind, what the face is, reduced object, status of the coefficient
T={}
for x in 'abd': pass
V1=('UV 1-loop vertex','v1 x F2 of reduced 2-loop','[C] d=4 rank 1; v(d) exact (sch2)')
S1=('UV 1-loop SE (on-shell mass)','(m1-ins) + w1 x graph + contact','[C] rows at generic d (restd, f2b A); d=4 others')
V2=('UV 2-loop vertex','v2 x F2_1','[C] d=4 rank 1')
S2=('UV 2-loop SE','rank 3: F2_1, F2_1m, contact','[C] d=4')
C1=('soft, 1 photon','-4 J(1,2) x interior','[C] random d (f3i, f3j); d=4 (f3h C2, f3b/e E)')
D2=('soft, 2 photons','16 J(label) x F2_1','[C] random d')
typ={('a','A'):(V1,'f2a'),('a','B'):(V1,'f2a'),('a','P'):(V2,'1a'),('a','Q'):(V2,'1a'),('b','B'):(V1,'f2b'),('b','A'):(S1,'f2a'),('b','P'):(V2,'1a'),
 ('b','D'):(D2,'1a'),('b','E'):(C1,'f2a F1-face'),('c','P'):(V2,'1a'),('c','Q'):(V2,'1a'),('d','A'):(V1,'f2a'),('d','P'):(V2,'1a'),('d','Q'):(V2,'1a'),
 ('e','A'):(V1,'f2b'),('e','B'):(S1,'f2a'),('e','P'):(V2,'1a'),('e','D'):(D2,'1a'),('e','E'):(C1,'f2a F1-face'),('f','A'):(V1,'f2a'),('f','P'):(V2,'1a'),('f','Q'):(V2,'1a'),
 ('g','A'):(S1,'f2a'),('g','P'):(V2,'1a'),('g','Q'):(V2,'1a'),('g','D'):(D2,'1a'),('h','A'):(S1,'f2b'),('h','B'):(S1,'f2b'),('h','C'):(C1,'f2b F1-face (C2)'),
 ('h','D'):(D2,'1a'),('h','E'):(D2,'1a'),('i','A'):(V1,'f2b'),('i','B'):(V1,'f2b'),('i','P'):(S2,'1a'),('i','C'):(C1,'F2_2[f2a]'),
 ('j','A'):(S1,'f2b'),('j','P'):(S2,'1a'),('j','C'):(C1,'F2_2[f2b]'),('j','D'):(D2,'1a')}
CT={V1[0]:'internal delta1, cancels against delta2 (Ward); K part: v in y=x(1+t1 x+..)',S1[0]:'m1 F2_2\' (mass) and delta2 (k-slash) ; contact: finite',
    V2[0]:'two-loop delta1, in t2',S2[0]:'m2 F2_1\', delta2^(2) in t2, mu2',C1[0]:'-F1_1 a2 soft part (s), equal by s\'=s',D2[0]:'-F1_2 F2_1 soft part (S2), equal by S2\'=S2'}
def sets(x):
    s={**{k:set(v) for k,v in UVS[x].items()},**{k:set(a)|set(b) for k,(a,b) in IRS.get(x,{}).items()}}
    if x=='e': s.setdefault('D',set()); s.setdefault('E',set())
    return s
rows=[]; cnt=collections.Counter(); bad=[]
for x,fs in FO.items():
    S=sets(x)
    for fo in fs.split():
        el=[] if fo=='1' else list(fo)
        sg=(-1)**len(el)
        mx=[a for a in el if not any(a!=b and S.get(a,set())<S.get(b,set()) for b in el)] if x!='e' else el
        desc=[]
        for a in el:
            t,red=typ.get((x,a),(('?',),'?')); desc.append(f'{a}:{t[0]}')
            if (x,a) not in typ: bad.append((x,a))
        rows.append((x,fo,sg,'; '.join(desc) or 'bare'))
        if len(el)==1: cnt[(typ[(x,el[0])][0][0],typ[(x,el[0])][1])]+=1
print('families',len(FO),'forest terms',len(rows),'untyped elements',bad)
print('single-element faces by type and reduced object:'); [print('  ',k,v) for k,v in sorted(cnt.items())]
exp={('UV 1-loop vertex','f2a'):4,('UV 1-loop vertex','f2b'):4,('UV 1-loop SE (on-shell mass)','f2a'):3,('UV 1-loop SE (on-shell mass)','f2b'):3,('UV 2-loop vertex','1a'):12,('UV 2-loop SE','1a'):2}
for k,v in exp.items(): print('dressing count',k,'expected',v,'found',cnt[k],'OK' if cnt[k]==v else 'MISMATCH')
open('book.md','w').write('| family | forest | sign | elements |\n|---|---|---|---|\n'+'\n'.join(f'| f3{x} | {fo} | {"+" if s>0 else "−"} | {d_} |' for x,fo,s,d_ in rows)+'\n')
for t in (V1,S1,V2,S2,C1,D2): print('|',t[0],'|',t[1],'|',CT[t[0]],'|',t[2],'|')
