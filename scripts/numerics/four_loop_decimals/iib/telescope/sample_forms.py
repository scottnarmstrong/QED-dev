"""Samples of the s-derivative of the forty forms with certificates.  usage: sample_forms.py JOB COUNT"""
import sys; sys.dont_write_bytecode=True
from sample_system import *
keys=pickle.load(open('tele4.pkl','rb'))[0]
if __name__=='__main__':
    random.seed(77+int(sys.argv[1]));out=[];t=time.time()
    for _ in range(int(sys.argv[2])):
        u=random.randrange(p);iu=inv(u);s=(1-u)**2*iu%p;sg=(1-u*u)*iu%p;R=Red2(s,sg,(5,4,3,3,4),6)
        rec={k:R.reduce2(R.dsel(k)) for k in keys};rec['I']=R.reduce2(vec(integrand(s,sg),R.fs))
        for k,(a,g) in rec.items(): assert set(a)<=set(keys),k
        out.append((u,{k:(a,{R.gen[i]:x for i,x in g.items()}) for k,(a,g) in rec.items()}))
        if not _: print('gens',len(R.gen),'rank',len(R.piv),flush=True)
    pickle.dump(out,open('samp_%s_%s.pkl'%(os.environ.get('TAG','a'),sys.argv[1]),'wb'));print(len(out),time.time()-t)
