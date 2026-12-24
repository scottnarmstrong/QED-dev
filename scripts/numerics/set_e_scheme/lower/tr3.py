import os,sys,subprocess
R='QED-he6/wt/verify'; os.environ['QED_ROOT']=R; sys.path.insert(0,R+'/scripts/numerics/set_e_completions')
from common import *; from loader import completion
f=int(sys.argv[1]); l='abcdefghij'[f]; o,s,C,M=kin(f); T=D2(target(l))
# completion from the LEAN table (not from the json), json compared
def lean(l):
    for fn in glob.glob(D+'SetETraceCompletion*.lean'):
        t=open(fn).read(); m=re.search(rf'def f3{l}ScalelessCompletion : LinComb :=',t)
        if m:
            i=t.index('[',m.end()); k=0
            for j in range(i,len(t)):
                k+=(t[j]=='[')-(t[j]==']')
                if k==0: break
            return lit(t[i:j+1])
K=D2(lean(l)); J={k:v for k,v in completion('f3'+l).items()}
st=lambda c:tuple(c[:max([i+1 for i,x in enumerate(c) if x]+[0])])
print('f3'+l,'labels',len(T),'completion',len(K),'Lean table = json:',{k:st(v) for k,v in K.items()}=={k:st(v) for k,v in J.items()},'degree in d',max(len(st(c))-1 for c in list(T.values())+list(K.values())))
z=' '.join(map(str,o+s+[x for r in C for x in r]+M+[len(T)+len(K)]))+'\n'
for t,L in ((1,T),(0,K)):
    for n,c in L.items(): z+=' '.join(map(str,[t]+list(n)+[len(c)]+list(c)))+'\n'
print(subprocess.run(['QED-he6/plans/scheme/work/lower/tr3']+sys.argv[2:],input=z,capture_output=True,text=True).stdout)
