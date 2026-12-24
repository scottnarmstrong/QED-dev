import re,sympy as sp
from data import R,lit,block
d=sp.Symbol('d')
def get(name,part):
    t=open(R+f'ThreeLoopE/SetECert{name}.lean').read(); n=name[0].lower()+name[1:]
    m=re.search(r'def '+n+part+r'\s*:[^=]*:=',t); 
    return lit(block(t,m.end())),t
P=lambda c:sum(v*d**i for i,v in enumerate(c))
def tgt(name):
    out=[]; t=open(R+f'ThreeLoopE/SetECert{name}.lean').read(); n=name[0].lower()+name[1:]
    for m in re.finditer(r'def '+n+r'Target_(\d+)\s*:[^=]*:=',t): out+=lit(block(t,m.end()))
    return out
if __name__=='__main__':
    for nm in 'F1aV0t F1aV0p F1aS0 F1aS1 F1aV1t F1aV1p F1aV2t F1aV2p F2bV0t F2bV0p F2bS0 F2bV1t F2bV1p F2aV0t F2aV0p F2aS0 F2aV1t F2aV1p'.split():
        ms,t=get(nm,'Masters'); T=tgt(nm)
        i=t.index('reduction_of_den'); 
        print(nm,'nlabels',len(T),'masters',[(m,sp.factor(P(c))) for m,c in ms])
    i=t.rindex('theorem'); print(t[i-1500:i+1500])
