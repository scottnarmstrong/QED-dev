"""F1 of the crossed f2a with undamped soft terms: E = lift of the sum of its three labels, C0/C1 = lift of one-soft labels; UV members A.E, B.E, A.C0.E, B.C1.E."""
import sys
sys.argv=['x','j','3','os','0/1']; s=open('nsm.py').read(); i=s.index("SB=dict(j="); j=s.index("def damp("); k=s.index("FO=dict(g=")
exec(s[:i]); from math import comb
def polyd(nm,labs,par,lines):
    D={l:S_.Integer(1) for l in labs}
    if par not in D: D[par]=S_.Integer(0)
    x=Den(nm,D); keep=[i for i in range(len(par)) if par[i]]
    def conv(Pn):
        r={}
        for e,c in Pn.items():
            v=tuple(e[1+i] for i in keep); c=c*4**e[0]; assert c.denominator==1; r[v]=r.get(v,0)+int(c)
        return {k:v for k,v in r.items() if v}
    return dict(N=conv(x.N),U=conv(x.U),m=x.mm+2,ln=list(lines))
def leads(q,soft):
    u=[-2 if l in soft else -1 for l in q['ln']]
    for a,b in (('N','lN'),('U','lU')):
        o=min(sum(x*y for x,y in zip(z,u)) for z in q[a]); q[b]={e:c for e,c in q[a].items() if sum(x*y for x,y in zip(e,u))==o}
    return q
def spl(Q):
    r={}
    for (a,b),c in Q.items():
        for i in range(b+1): r[(a,i,b-i)]=r.get((a,i,b-i),0)+c*comb(b,i)
    return r
def two_(ph,l1,l2):
    q=polyd('1a',[(1,2)],(1,4),(0,1)); return leads(dict(N=spl(q['N']),U=spl(q['U']),m=q['m'],ln=[ph,l1,l2]),(ph,))
one=lambda ph,l:leads(polyd('1a',[(1,2)],(1,2),(ph,l)),(ph,))
SB={(0,3):one(0,3),(1,5):one(1,5),(1,4,5):two_(1,4,5),(0,3,4):two_(0,3,4),(0,1,3,4,5):leads(polyd('2a',[(1,1,2,1,1),(1,1,1,2,1),(1,1,1,1,2)],(1,1,2,2,2),(0,1,3,4,5)),(0,1))}
exec(s[j:k])
src_=open('low_m.py').read(); exec(src_[:src_.index('c,k=sys.argv')])
f=F2x('a','t'); A=UVel(f,(1,4,5)); B=UVel(f,(0,3,4)); P_=UVel(f,(0,1,3,4,5)); E=IRel(f,(0,1),(3,4,5)); C0=IRel(f,(0,),(3,)); C1=IRel(f,(1,),(5,))
uv=[(),(P_,),(A,),(B,),(P_,A),(P_,B)]; c=uv+[(C0,),(A,C0),(C1,),(B,C1)]; e=c+[(E,),(C0,E),(C1,E)]
for l,fo in (('C+E without A.E',e),('full',e+[(A,E),(B,E),(A,C0,E),(B,C1,E)])):
    study(f,None,fo,l,rs=enumrays(fanpolys2(f,fo),len(f.L),3))
