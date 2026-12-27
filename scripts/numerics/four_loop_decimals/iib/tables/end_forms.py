"""The boundary functions at the two ends as expressions, read from the Lean definitions (library)."""
import re, pickle, sympy as sp, sys
x=sp.symbols('u')
import os
D=os.environ['QED_DIR']+'/FourLoop/SetTwoB/'
s=(1-x)**2/x; disc=(1-x**2)/x
can=lambda e:sp.cancel(sp.together(e))
def coef(top,den,p):
    fs=[x,1-x,1+x,1+x**2,1-x+x**2,1+14*x+x**2]
    r=sp.Poly(list(reversed(top)) or [0],x).as_expr()/den
    for f,e in zip(fs,p): r/=f**e
    return r
pat=r'\((\d+), (?:(\d+), )?⟨\[([^\]]*)\], (\d+), !\[([^\]]*)\]⟩\)'
def lists(files,name):
    t=''.join(open(D+f).read() for f in files); out={}
    raw=t
    for m in re.finditer(r'def '+name+r'(\d+) : [^\n]*:=(.*?)(?=\n\n)',t,re.S):
        out[int(m[1])]=[(int(a),int(b) if b else None,coef([int(v) for v in c.split(',')] if c.strip() else [],int(d),[int(v) for v in p.split(',')])) for a,b,c,d,p in re.findall(pat,re.sub(r'\s+',' ',m[2]).replace('( ','('))]
        assert len(out[int(m[1])])==m[2].count('⟨')
    return out
certs=lists(['TwinSpaceTeleCertA.lean','TwinSpaceTeleCertB.lean'],'cert'); rows=lists(['TwinSpaceTeleRows.lean'],'row')
t=open(D+'TwinSpaceTeleRows.lean').read(); shape=[tuple(map(int,p)) for p in re.findall(r'\((\d+),\s+(\d+)\)',re.search(r'def shape.*?:= !\[(.*?)\]\n',t,re.S)[1])]
assert len(shape)==40==len(certs)==len(rows)
# vectors: dict basis->coef ; basis 0..6 edge, 7..13 with L
class V(dict):
    def __add__(a,b):
        r=V(a)
        for k,v in b.items(): r[k]=r.get(k,0)+v
        return r
    def __rmul__(a,c): return V({k:c*v for k,v in a.items()})
    def fin(a): return V({k:w for k,v in a.items() if (w:=can(v))!=0})
one=V({0:sp.Integer(1)});e=lambda j:V({j:sp.Integer(1)})
U2,U3,Q=e(1),e(2),e(6)
R=sp.Rational
x1=((3*s+2)/s)*one+(-4*(s+1))*U2+(-3)*U3
gam=(-(3*(s+1)/(4*s)))*U2+(-R(3)/(4*s))*U3+(3*(2*s+1)/(8*s**2))*one
j1=[x1,(1/s)*U2+(-1/(2*s**2))*one,(1/(2*s))*gam,Q]
j2=[U2,((s-1)/(4*s*(s+1)))*U2+(3/(4*s*(s+1)))*U3+(-(8*s+3)/(8*s**2*(s+1)))*one,(-1/(8*s))*gam,
 R(-1,4)*Q+(-(3*s+19)/(32*s*(s+1)))*U2+(-3*(s+8)/(32*s**2*(s+1)))*U3+((6*s**2+75*s+32)/(64*s**3*(s+1)))*one]
j3=[U3,(-1)*U2+(-1/s)*U3+(R(3)/(2*s))*one,R(1,2)*gam,
 s*Q+((3*s+5)/(4*s*(s+1)))*U2+((s+4)/(4*s**2*(s+1)))*U3+(-(8*s+13)/(8*s**2*(s+1)))*one]
Lm=lambda v:V({k+7:c for k,c in v.items()})
slope=(s+2)/(s*(s+4)); slD=(s*(s+4)-(s+2)*(2*s+4))/(s*(s+4))**2
arc=lambda v:disc*Lm(v)
arcD=lambda v:v+slope*arc(v)
arcDD=lambda v:slD*arc(v)+slope*arcD(v)
def withArc(p): return [arc(p[0]),arcD(p[0])+arc(p[1]),arc(p[2]),arc(p[3])+arcD(p[1])+R(1,2)*arcDD(p[0])]
Z=V()
jet={0:[one,Z,Z,Z],3:[arc(one),arcD(one),Z,R(1,2)*arcDD(one)],4:j1,5:j2,6:j3,10:withArc(j1),11:withArc(j2),12:withArc(j3)}
avg=[x1,U2,U3,e(3),e(4),e(5)]
whole=[one,disc*one,Lm(one),arc(one)]+avg+[arc(v) for v in avg]
# derivatives of the values at t=s (glide of TwinSpaceFlat at t=s)
g1=(1/s**2)*((((2*s+2)/s)*one)+(-1)*x1+(-(2*s+4))*U2+(-3)*U3)
q0=16*s+16
g2=(1/(s**2*q0))*(((-6*s**2-4*s-8)/s)*one+(-(6*s-4))*x1+(-(16*s**2+16*s-16))*U2+(3*(2*s+4))*U3)
g3=(2/s)*one+(-2)*U2+(-2/s)*U3
wholeD={0:Z,3:arcD(one),4:g1,5:g2,6:g3,10:arc(g1)+arcD(x1),11:arc(g2)+arcD(U2),12:arc(g3)+arcD(U3)}
pw=[1,s,s**2,s**3,1/s,1/s**2,1/s**3,1/(s+4),1/(s+4)**2,1/(2*s+4)]
def st(m,c):
    if m==10: return [Z,jet[c][0],Z,jet[c][1]]
    if m==11: return jet[c]
    return [Z,Z,Z,pw[m]*whole[c]]
phi=x/(1-x); phiD=can(sp.diff(phi,x)/sp.diff(s,x))
def head(k):
    h={0:(0,1,0,0),1:(0,1,0,0),2:(0,1,0,0),3:(0,1,0,0),4:(1,-(s+2),0,0),5:(0,0,0,1),6:(0,0,0,1),7:(0,0,0,1),8:(0,2,1,2),9:(0,2,1,-(s+2)),10:(0,2,1,s+2),18:(0,1,0,0),19:(0,1,0,0),20:(0,1,0,0),24:(0,0,0,1),25:(0,0,0,1),26:(0,2,1,1),27:(0,0,0,1),28:(0,0,0,1),31:(0,2,1,-(s+2)),32:(0,2,1,s+2),33:(0,0,0,phi),35:(0,0,0,phi)}
    return h.get(k,(0,0,0,0))
headD={4:(0,-1,0,0),9:(0,0,0,-1),10:(0,0,0,1),31:(0,0,0,-1),32:(0,0,0,1),33:(0,0,0,phiD),35:(0,0,0,phiD)}
O=(0,)*5
def en(m,c):
    if m==0: return {0:(0,0,0,0,1),1:(1,0,0,0,2),2:(0,0,0,1,0),3:(0,1,0,2,2),6:(0,0,0,0,1),10:(0,0,0,1,0),12:(0,1,0,2,2),13:(0,0,0,phi,0)}.get(c,O)
    if m==1: return {0:(1,0,0,0,0),2:(0,1,0,0,2),4:(0,0,0,0,1),6:(1,0,0,0,0),7:(0,0,0,0,phi),10:(0,1,0,1,2),11:(0,0,0,1,0)}.get(c,O)
    if m==2: return (1,0,0,0,-1) if c==4 else (0,0,0,0,1)
    if m in(5,11): return O
    return {1:(0,0,0,0,1),3:(0,0,0,1,0),12:(0,0,0,1,0)}.get(c,O)
def start(k):
    r=[Z]*4
    for c,m,w in certs[k]+[(*shape[k],sp.Integer(1))]:
        v=st(m,c); r=[a+w*b for a,b in zip(r,v)]
    for j,_,w in rows[k]:
        if shape[j][1]==10: r[2]=r[2]+w*whole[shape[j][0]]
    if shape[k][1]==10: r[2]=r[2]+(-1)*wholeD[shape[k][0]]
    return [v.fin() for v in r]
def end(k):
    r=[0]*5
    for c,m,w in certs[k]+[(*shape[k],sp.Integer(1))]: r=[a+w*b for a,b in zip(r,en(m,c))]
    d=headD.get(k,(0,)*4);h=head(k)
    r=[a-b for a,b in zip(r,(d[0]-d[2],d[2],R(1,2)*d[3],d[1]+h[2],h[0]))]
    for j,_,w in rows[k]:
        h=head(j); r=[a+w*b for a,b in zip(r,(h[0]-h[2],h[2],R(1,2)*h[3],h[1],0))]
    return [can(v) for v in r]
