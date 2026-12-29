"""numcheck.py: checks NUMBERING.json against the counts, without number.py"""
import json,pickle,sys
from flint import fmpz_mpoly_ctx,Ordering,fmpz_poly
R=json.load(open(sys.argv[1])); F=R['factors']; A=pickle.load(open('an2.pkl','rb')); q=pickle.load(open('cls2.pkl','rb'))
C=fmpz_mpoly_ctx.get(('h','M'),Ordering.lex); h,M=C.gens()
def prim(p): c=p.content() if hasattr(p,'content') else 1; return p
from fractions import Fraction as Q
pts=[(Q(3,7),Q(5,11)),(Q(-13,5),Q(17,3)),(Q(29,23),Q(-31,19)),(Q(101,7),Q(43,2))]
def sig(p): v=[sum(c*x**i*y**j for i,j,c in p) for x,y in pts]; return tuple(a/v[0] for a in v)
ix={}
for f in F[:-2]: ix[sig(f['polynomial'])]=f['index']
def cls(c):
    if c=='z': return 0
    if c=='e': return 1
    p=q[c]; b=max(j for _,j in p); v=[sum(k*(x/2)**i*(1/y)**j for (i,j),k in p.items())*y**b for x,y in pts]; return ix[tuple(a/v[0] for a in v)]
assert [f['index'] for f in F]==list(range(len(F))) and len(ix)==224
al,own,E,J=A['al'],A['own'],A['E'],A['J']; n=0
for b,v in al.items():
    L=R['lists'][b]; have=set(L.values()); assert {cls(c) for c in v}<=have; assert all(F[i]['place']==int(p) for p,i in L.items()); assert L['0']==0 and L['20']==1 and F[L['62']]['polynomial']==[[0,1,1]] and '63' not in L and len(L)<=63; assert set(R['own'][b])=={cls(c) for c in own[b]}
for i,v in E.items(): p=[F[cls(c)]['place'] for c in v]; assert len(p)==len(set(p)); n+=1
sel=set(R['joints_with_selected_values']); k=0
for (a,b),v in J.items():
    here={F[i]['place']:i for i in R['lists'][b].values()}
    ok=all(here.get(F[i]['place'])==i for i in R['own'][a])
    if not ok: k+=1; assert b in sel,(a,b)
    assert {cls(c) for c in v}<=set(R['lists'][b].values())
print('checked: sectors',len(al),'rows with multiples',n,'joints',len(J),'joints where the whole exported list does not fit',k,'all of them into',sorted(sel))
Z=[l.strip() for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/chain/path/mat/MATRIX884.zfactors.txt'))]; print(len(Z),Z[:30])
s=set()
for f in F[:-1]:
    d={}
    for i,j,c in f['polynomial']:
        if i==0: d[j]=c
    if d and len(d)+0:
        for g,_ in fmpz_poly([d.get(j,0) for j in range(max(d)+1)]).factor()[1]: s.add(str(g).replace('x','z'))
print('factors in z that the list has at d = 4:',len(s),sorted(s,key=len))
