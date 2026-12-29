"""joint_files.py: the seven files JointAtOne/*.lean, the joint of the two rows at t = 1.
Reads joint_*.pkl (y, w, K: num/joint.py), the legs at t = 1 (the last one below, the first one above), sys_F.json, changes.json and the bounds of the functions of the path; all from the raw folder of the set file.
Set file, entry "joint": file = name of the joint, without .pkl; columns_in_test = functions of the path in one kernel test; tests_in_file = tests in one file ColumnsTest<nn>, 0 = all of them in ColumnsTest.lean.
Before it writes, the program tests the whole identity over the rational numbers, and that each fraction of the kernel test has the common denominator. The rules for the bounds are those of value/row/genone.py."""
import sys
from math import lcm
from functools import reduce
from flint import fmpq,fmpq_poly
from conf import *; import lay
J=C['joint']; D='JointAtOne/'
def put(name,template,v,raw={},used=set()):
    """a file from a template. Only the values that its chosen parts ask for are given; `raw` are long texts, put in after the lines are folded. close() tests that each value was used."""
    v=dict(v,NS=NS,NAME=NAME); k={x:'⟪%s⟫'%x for x in raw}; assert not set(v)&set(raw); u=set(); t=lay.fill(template,dict(v,**k),u); used|=u; put.given|=set(v)|set(raw)
    for x in raw:
        if k[x] in t: t=t.replace(k[x],raw[x])
    assert '⟪' not in t; p=T+name+'.lean'; os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf8').write(t); print(name,t.count('\n'),'lines','%.2f MB'%(len(t.encode())/1e6))
put.given=set()
def close():
    miss=put.given-put.__defaults__[1]; assert not miss,('values that no template uses',sorted(miss))
def bounds():
    """the bounds of the functions of the path: {number: (bound, with a power of t at 0, with a power of t at infinity)}"""
    B={a[0]:(a[3],a[2]=='edge',a[2]=='num') for a in json.load(open(C['bounds']))}; assert sorted(B)==list(range(NF)); return B
def joint():
    j=pickle.load(open(V+J['file']+'.pkl','rb')); a,b=ROWS['below']['legs'][-1],ROWS['above']['legs'][0]; assert (j['left'],j['right'])==(a,b),('the joint belongs to other legs',j['left'],j['right'],a,b); return j
def weights(): return [(i,Fr(x)) for i,x in enumerate(joint()['w']) if Fr(x)!=0]
def up(q): return '%d / 10 ^ %d'%(-((-q*10**C['digits_of_the_sum']).__floor__()),C['digits_of_the_sum'])
def error(): B=bounds(); return sum(abs(x)*B[i][0] for i,x in weights())
QQ=lambda a:fmpq(Fr(a).numerator,Fr(a).denominator)
def main():
    j=joint(); K=j['K']; S=[dict(e=[int(x) for x in q['e'][0]],ent=[(int(i),[int(x) for x in p[0]]) for i,p in q['ent']]) for q in read_system('F')['cols']]; ch=json.load(open(V+'changes.json')); n=NF; assert len(S)==n==len(j['w'])==len(j['y'])
    low=lambda p:fmpq_poly([p[k] for k in range(K+1)]); sh=fmpq_poly([1,1]); ser=lambda c:low(fmpq_poly([QQ(a) for a in c])(sh)); Z=fmpq_poly([0])
    def side(k,end):
        """singular terms, Taylor coefficients of the parts, their denominator, the denominator of the matrix, and the finite part of the row in the functions of the path"""
        r=ROWS[k]; N=r['N']; T_=read_system(r['sub']); L=pickle.load(open(V+'leg_%s.pkl'%r['legs'][end],'rb')); B=L['blocks']; Q,R=B[0]['Q'],B[0]['R']; assert all(b['C']==b['Q']==Q and b['R']==R for b in B),'the leg has not its centre at t = 1'
        H=rl.head_rows(dict(N=N,o=[0]*N,cols=[dict(e=[[int(a) for a in c['e'][0]]],ent=[]) for c in T_['cols']]),L); d=reduce(lcm,[Fr(a).denominator for h in H for v in h['row'].values() for a in v],1); W=[[[] for _ in range(len(H)+1)] for _ in range(N)]
        for q,h in enumerate(H):
            assert h['k']<=K,('a pole of higher order than the joint',h['k'],K)
            for jb,v in h['row'].items():
                l=[int(Fr(a)*d) for a in v]
                while l and l[-1]==0: l.pop()
                W[int(jb.split(',')[0])][q+1]=l
        P=[]
        for t in W:
            c=[sum(Q**(h['k']+1)*(t[q+1][k-(K-h['k'])] if 0<=k-(K-h['k'])<len(t[q+1]) else 0) for q,h in enumerate(H) if not h['s'] and not h['t'])*Q**k for k in range(K+1)]; P.append(c if any(c) else [])
            while t and not t[-1]: t.pop()
        M=ch[r['sub']]['S']; assert len(M)==N; dm=reduce(lcm,[Fr(a).denominator for q in M for c in q.values() for a in c],1); out=[Z]*n; q=d*Q**(K+1)
        for p,m in zip(P,M):
            if p:
                for i,c in m.items(): out[int(i)]=out[int(i)]+low(fmpq_poly(p)*ser(c))
        k0=len(r['legs'])-1 if end<0 else 0; name='Below' if end<0 else 'Above'
        return dict(N=N,Q=Q,R=R,k=k0,W=W,P=P,d=d,dm=dm,q=q,out=[x/q for x in out],most=max(len(c) for m in M for c in m.values()),name=name,blocks='[%s]'%', '.join('Row%s.block%d_%d'%(name,k0,b) for b in range(len(B))))
    a,b=side('below',-1),side('above',0); y=[[Fr(x) for x in r] for r in j['y']]; w=[Fr(x) for x in j['w']]; yp=[fmpq_poly([QQ(x) for x in r]) for r in y]; s1=fmpq_poly([0,1])
    ys=[None]*n; bad=[]
    for i,c in enumerate(S):
        ye=low(yp[i]*ser(c['e'])); g=Z
        for l,m in c['ent']:
            if yp[l]!=0: g=g+low(yp[l]*ser(m))
        if low(a['out'][i]-b['out'][i]-s1*(ye.derivative()+g)+K*ye-QQ(w[i])*s1**K)!=0: bad.append(i)
        ys[i]=g
    if bad: sys.exit('STOP: the identity of the joint fails for %d functions of the path: %s'%(len(bad),bad[:10]))
    ws=weights(); qY=reduce(lcm,[x.denominator for r in y for x in r],1); Y=[[int(x*qY) for x in r] if any(r) else [] for r in y]; M=reduce(lcm,[a['dm']*a['q'],b['dm']*b['q'],qY]+[x.denominator for _,x in ws]); uY=M//qY
    big=max(sum(map(abs,r)) for r in Y); size=max(sum(sum(abs(x)<<k for k,x in enumerate(p)) for _,p in c['ent']) for c in S); need=max((abs(g[k])*M for g in ys for k in range(K)),default=0); assert int(need.q)==1
    H=2**max(int(need.p),uY*big*size).bit_length(); most=max(a['most'],b['most'],max(max([len(c['e'])]+[len(p) for _,p in c['ent']]) for c in S)); ln=2**most.bit_length()
    print('pole order',K,'| largest number of coefficients',most,'| functions with a weight',len(ws),'| error %.3e'%error(),'| bits: common denominator %d, base %d'%(M.bit_length(),(2*H).bit_length()))
    L=lambda l:','.join(map(str,l)) or '-'; tree=lambda p:'\n'.join(map(L,p)); tab=lambda W:'\n'.join(';'.join(map(L,t or [[]])) for t in W)
    v=dict(NF=n,K=K); two=dict(N_below=a['N'],N_above=b['N'])
    put(D+'Weights','JointWeights',dict(v,joint_error=up(error())),dict(weights='['+',\n    '.join('(%d, %d, [%d])'%(i,x.denominator,x.numerator) for i,x in ws)+']'))
    put(D+'Numbers','JointNumbers',dict(two,NF=n),dict(terms_below=tab(a['W']),terms_above=tab(b['W']),parts_below=tree(a['P']),parts_above=tree(b['P']),solution=tree(Y),**{k:str(x) for k,x in dict(denominatorBelow=a['d'],denominatorAbove=b['d'],solutionDenominator=qY,matrixDenominatorBelow=a['dm'],matrixDenominatorAbove=b['dm'],
        commonDenominator=M,factorBelow=M//(a['dm']*a['q']),factorAbove=M//(b['dm']*b['q']),solutionFactor=uY,solutionBound=big,coefficientBound=H,base=2*H).items()}))
    columns(n,K,ln); put(D+'Equation','JointEquation',dict(v,Q_below=a['Q'],Q_above=b['Q'],**two)); put(D+'Joint','Joint',dict(v,k=a['k']))
    for x,which,ok in ((a,'last','2.2.2.2.2.2.2.1'),(b,'first','2.2.2.2.2.2.2.2')): put(D+x['name'],'JointSide',dict(K=K,Side=x['name'],side=x['name'].lower(),which=which,ok=ok,**{q:x[q] for q in ('N','Q','R','k','blocks')}))
def columns(n,K,ln):
    m,per=J['columns_in_test'],J['tests_in_file']; c=list(range(0,n,m)); size=lambda a:min(m,n-a); q=len(c)
    test=lambda k,private:'''/-- The functions %d to %d. -/
%stheorem columns%d : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop %d).take %d) (RowBelow.functionMatrix.columns.drop %d)
    (RowAbove.functionMatrix.columns.drop %d) %d) = true := by decide +kernel'''%(c[k],c[k]+size(c[k])-1,private,k,c[k],size(c[k]),c[k],c[k],c[k])
    use=lambda k:'exact numbers.block_sound columns%d (by omega) (by omega) h'%k; cases=''.join("  rcases lt_or_ge i %d with h' | h'\n  · %s\n"%(c[k]+m,use(k)) for k in range(q-1))+'  '+use(q-1); v=dict(NF=n,block=m); off=dict.fromkeys(('whole','only_numbers','only_tests','only_theorem','numbers','tests_here','theorem'),False); t='JointColumnsTest'
    if not per or per>=q: put(D+'ColumnsTest',t,dict(v,**dict(off,whole=1,numbers=1,tests_here=1,theorem=1),K=K,len=ln,tests='\n\n'.join(test(k,'private ') for k in range(q)),cases=cases)); return
    I='public import QED.FourLoop.GroupV.%s.JointAtOne.'%NS; f=[list(range(k,min(k+per,q))) for k in range(0,q,per)]; place='`ColumnsTest00` to `ColumnsTest%02d`'%(len(f)-1)
    put(D+'TestNumbers',t,dict(v,**dict(off,only_numbers=1,numbers=1),K=K,len=ln,TESTS=place))
    for k,x in enumerate(f): put(D+'ColumnsTest%02d'%k,t,dict(v,**dict(off,only_tests=1,tests_here=1),imports=I+'TestNumbers',first=c[x[0]],last=c[x[-1]]+size(c[x[-1]])-1,tests='\n\n'.join(test(i,'') for i in x)))
    put(D+'ColumnsTest',t,dict(v,**dict(off,only_theorem=1,theorem=1),imports='\n'.join(I+'ColumnsTest%02d'%k for k in range(len(f))),TESTS=place,cases=cases))
if __name__=='__main__': main(); close()
