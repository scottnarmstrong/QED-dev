"""independent check of the origin fields of an export: every claim recomputed from graphs/polynomials of the JSON, mod p at random alpha"""
import json,sys,random,math
PR=(1<<61)-1; iv=lambda a:pow(a%PR,PR-2,PR)
J=json.load(open(sys.argv[1])); n=len(J['nu']); G=J['graphs']; names=J['atomnames']; A={z:(J['atoms'][i][0],J['P'][J['atoms'][i][1]]) for i,z in enumerate(names)}
for z,(N,D) in J.get('aux_atoms',{}).items(): A[z]=(N,D)
ORG={**{z:o for z,o in zip(names,J['atom_origin'])},**J.get('aux_origin',{})}
def ev(p,al): return sum(c*math.prod(pow(a,e,PR) for a,e in zip(al,m)) for m,c in p)%PR
def lead(p,u): o=min(sum(a*b for a,b in zip(m,u)) for m,c in p); return [[m,c] for m,c in p if sum(a*b for a,b in zip(m,u))==o]
def det(M):
    k=len(M)
    if k==0: return 1
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(k))%PR
def grval(g,al):
    L=G[g]['lines']; lo=G[g]['loops']; S=G[g]['set']
    M=[[sum(al[l]*L[l][a]*L[l][b] for l in S)%PR for b in lo] for a in lo]; b=[sum(al[l]*L[l][a]*L[l][3] for l in S)%PR for a in lo]; k=len(lo)
    adj=[[(-1)**(i+j)*det([r[:i]+r[i+1:] for q,r in enumerate(M) if q!=j])%PR for j in range(k)] for i in range(k)]; U=det(M)
    return adj,b,U
def claim(o,al):
    if o[0]=='r': adj,b,U=grval(o[1],al); return adj[o[2]][o[3]]*iv(U)%PR
    if o[0]=='m': adj,b,U=grval(o[1],al); return sum(adj[o[2]][j]*b[j] for j in range(len(b)))*iv(U)%PR
    if o[0]=='frac': return ev(o[1],al)*iv(ev(o[2],al))%PR
    if o[0]=='sum': return sum(int(c)*claim(q,al) for c,q in o[1])%PR
    if o[0]=='lead': N,D=A[o[2]]; return ev(lead(N,o[1]),al)*iv(ev(lead(D,o[1]),al))%PR
    raise ValueError(o)
from fractions import Fraction as Fr
bad=0; cnt=0; none=[]
for z in A:
    if not ORG.get(z): none.append(z); continue
    for c,o in ORG[z]:
        for t in range(2):
            al=[random.randrange(1,PR) for _ in range(n)]; c_=Fr(c); val=ev(A[z][0],al)*iv(ev(A[z][1],al))%PR
            ok=claim(o,al)==val*c_.numerator*iv(c_.denominator)%PR; cnt+=1; bad+=not ok
            if not ok: print('WRONG',z,c,str(o)[:120])
print(sys.argv[1],'atoms',len(names),'aux',len(J.get('aux_atoms',{})),'claims checked',cnt,'wrong',bad,'atoms without origin',none,'| terms with origin text',sum(bool(t) for t in J['term_origin']),'of',len(J['terms']))
