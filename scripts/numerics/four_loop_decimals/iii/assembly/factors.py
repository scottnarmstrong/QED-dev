"""Certificates of the labels of the factors that occur in the products among the masters of the pairs. Writes factors.pkl."""
from place import *
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'counterterms'))
import certificates
from certificates import *
def main():
    out={}; M=Model(TWO); O=pickle.load(open(certificates.STORE/'certificates.pkl','rb')); side,secs,links,pm=SIDES[0]; key=pkey(M,pm); rl=relations(M,secs,2,1,links); rl.sort(key=lambda r:(max(map(key,r[1])),len(r[1]))); E2=Elim(M,rl,key)
    nm=lambda l:'L%d_%s'%(l[0],''.join(map(str,l[1])))
    for l in ((1,(1,0,0,1,1)),(1,(1,0,1,1,1)),(1,(1,1,0,1,0)),(1,(1,1,0,2,0)),(1,(1,2,0,1,0)),(1,(2,1,0,1,0))):
        if nm(l) in O: out[nm(l)]=O[nm(l)]; print('have',nm(l)); continue
        t={l:{(0,0):1}}; out[nm(l)]=pack(M,E2,t,E2.cert(t),'two',kind='L')
    side,secs,links,pm=SIDES[1]; E=prepare(M,'0',2,1,None)
    for l in ((0,(0,0,1,0,1)),(0,(0,0,1,1,1))): t={l:{(0,0):1}}; out[nm(l)]=pack(M,E,t,E.cert(t),'two',kind='L')
    M1=Model(ONE); key=pkey(M1,P1)
    for n,l in (('N1J01',(0,(0,1))),('M1J10',(1,(1,0))),('M1J11',(1,(1,1)))):
        t={l:{(0,0):1}}; rl=relations(M1,(l[0],),4,2,()); rl.sort(key=lambda r:(max(map(key,r[1])),len(r[1]))); E=Elim(M1,rl,key); out[n]=pack(M1,E,t,E.cert(t),'one',kind='L')
    for n,c in out.items(): print(n,'mult',len(c['mult']),'masters',[(k,''.join(map(str,x))) for k,x in c['v']],pol(c['q']).factor())
    pickle.dump(out,open(paths.WORK/'assembly/factors.pkl','wb'))
if __name__=='__main__': main()
