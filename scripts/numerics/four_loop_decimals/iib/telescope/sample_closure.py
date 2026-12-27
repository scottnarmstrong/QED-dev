"""Samples of the derivative matrix at random points.  usage: sample_closure.py SEED COUNT"""
from closure_system import *
def closure(u):
    iu=pow(u,-1,p);s=(1-u)**2*iu%p;sg=(1-u*u)*iu%p
    R=Red(s,sg,(5,4,3,3,4),6);r=R.reduce(vec(integrand(s,sg),R.fs))
    seen=set(r);todo=list(r);C={}
    while todo:
        k=todo.pop();C[k]=d=R.reduce(R.dsel(k))
        for l in d:
            if l not in seen:seen.add(l);todo.append(l)
        assert len(seen)<60
    return r,C,R
if __name__=='__main__':
    import time
    random.seed(int(sys.argv[1]));t=time.time();out=[]
    for _ in range(int(sys.argv[2])):
        u=random.randrange(p);r,C,R=closure(u);out.append((u,r,C))
    pickle.dump(out,open('tele3_%s.pkl'%sys.argv[1],'wb'));print(len(out),len(C),time.time()-t)
