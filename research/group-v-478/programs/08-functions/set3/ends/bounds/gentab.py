"""gentab.py: rows of the tables of the checks at the ends (labR, edgeR, plainR, numR, prodR) from cert.json"""
from genlab import *
from math import lcm
B2=('false','true')
fm=lambda cs:'['+', '.join('(%d, [%s])'%(w,', '.join('(%d, %d)'%y for y in l)) for w,l in cs)+']'
FN={i:(f,n,c) for i,f,n,c in H['fn']}
ext=lambda f,a:H['fam'][f][a][2][4]
def key(i): f,n,_=FN[i]; return (f<<56)|sum((n[a]+6)<<(4*a) for a in range(14))
def term(i,name): return next(t for t in C[i]['terms'] if t['term']==name)
def grp(t,x): return next((g[2] for g in t['groups'] if g[0]==x),[])
def msk(cs): return [(w,sum(1<<a for a,_ in l)) for w,l in cs]
def flat(i,den,up,cs,far):
    f,n,_=FN[i]; ls=[(a,den*n[a],ext(f,a)!=0) for a in range(11) if n[a]>0]
    return flatdata4(den,up,msk(cs),ls,far)
def flatdata4(den,up,cs,ls,far):
    m=lambda p:sum(1<<a for a,x,e in ls if p(e)); el=0 if far else m(lambda e:e); hv=m(lambda e:e) if far else 0
    T='['+', '.join(f'⟨{a}, {x}, {B2[bool(e) and not far]}, {B2[bool(e) and far]}⟩' for a,x,e in ls)+']'
    L=', '.join(f'({1<<a}, {x}, {x if e and not far else 2*x})' for a,x,e in ls)
    ph=m(lambda e:True) if far else m(lambda e:not e)
    return f'⟨⟨{den}, {T}, {up}, [{", ".join("(%d, %d)"%c for c in cs)}]⟩, [{L}], {m(lambda e:1)}, {hv}, {el}, {ph}, {2*den}, {8*den}⟩'
def rowA(i):
    f,n,c=FN[i]; assert c; return f'({i}, {lab(i,f,n)[1:].split(", ",1)[1][:-1]}, {lab(i,f,n,True)})'
def rowB(i):
    f,n,c=FN[i]; t=term(i,'B'); D=t['D']; es=[(w,c[0]) for c,w in grp(t,'m')]
    return f'({i}, {D}, {es}, {flat(i,D,0,[(w,[(a,1)]) for w,a in es],False)})'
def circ(f,c,w,e):
    """coefficients of the lines c with sum = w + a·ext; e: a fixed or None"""
    A=Matrix([[H['fam'][f][i][2][j] for i in c] for j in range(4 if e is None else 5)]); b=Matrix(list(w[:4])+([] if e is None else [e]))
    s=A.gauss_jordan_solve(b); x=s[0].subs({p:0 for p in s[1]}); assert A*x==b and all(v.q==1 for v in x),(f,c,w,x)
    a=sum(int(v)*ext(f,i) for i,v in zip(c,x)); return [(i,int(v)) for i,v in zip(c,x)],a
def side(f,t,x,w,D,e=None):
    o=[];aa=set()
    for c,m in grp(t,x):
        l,a=circ(f,c,w,e); o.append((m*D//t['D'],l)); aa.add(a)
    return o,aa
def rs(f,t,D): return [(m*D//t['D'],circ(f,c,[0]*4,1)[0]) for c,m in grp(t,'R')]
def rowC(i):
    f,n,c=FN[i]; T=[t for t in C[i]['terms'] if t['term'][0]=='C']; D=lcm(*[t['D'] for t in T]); e0=None if i in (342,386,431) else 0
    if T[0]['term']=='C':
        cr=rs(f,T[0],D); return 'plain',f'({i}, {D}, {sum(w for w,_ in cr)}, {fm(cr)}, {flat(i,D,0,cr,True)})'
    b=next(a for a in range(11,14) if n[a]<0); v,w=H['fam'][f][b][2],H['fam'][f][b][3]
    m=T[0]; cr=rs(f,m,D); q=sum(x for x,_ in cr); cv,av=side(f,m,'v',v,D,e0); cw,aw=side(f,m,'w',w,D,e0); assert len(av)==len(aw)==1,(i,av,aw); a,b1=min(av),min(aw)
    E=lambda cs:flat(i,D,0,cs,True)
    if i==386:
        t=term(i,'C product'); c1=rs(f,t,D); g=grp(t,'beta'); assert len(g)==1; r=g[0][1]*D//t['D']; j=g[0][0][0]; x=H['fam'][f][j][2]; cc=next(v[k]//x[k] for k in range(4) if x[k]); assert [cc*y for y in x[:4]]==list(v[:4])
        return 'prod',f'({i}, {D}, {q}, {b}, {j}, {r}, {cc}, {a}, {b1}, {fm(cr)}, {fm(cv)}, {fm(cw)}, {fm(c1)}, {E(cr+cv+cw)}, {E(c1+[(r,[(j,1)])])})'
    if i in (342,431):
        c1=rs(f,term(i,'C const const'),D); c2=rs(f,term(i,'C const w'),D); c3=rs(f,term(i,'C v const'),D); W=lambda c:sum(x for x,_ in c); g=D-W(c1)
        assert not cr and 2*W(c2)==D-2*g and 2*W(c3)==D-2*g and side(f,term(i,'C const w'),'w',w,D)==(cw,aw) and side(f,term(i,'C v const'),'v',v,D)==(cv,av),(i,)
        return 'grow',f'({i}, {D}, {g}, {b}, {a}, {b1}, {fm(cv)}, {fm(cw)}, {fm(c1)}, {fm(c2)}, {fm(c3)}, {E(cv+cw)}, {E(c1)}, {E(c2+cw)}, {E(c3+cv)})'
    assert a==0 and b1==0,(i,a,b1)
    return 'num',f'({i}, {D}, {q}, {b}, {fm(cr)}, {fm(cv)}, {fm(cw)}, {E(cr+cv+cw)})'
if __name__=='__main__':
    A=[rowA(i) for i in FN if FN[i][2]]; B=[rowB(i) for i in FN if not FN[i][2]]; K={}
    for i in FN:
        if len(C[i]['terms'])>1: k,s=rowC(i); K.setdefault(k,[]).append(s)
    print(len(A),len(B),{k:len(v) for k,v in K.items()},sum(map(len,A+B+sum(K.values(),[]))))
