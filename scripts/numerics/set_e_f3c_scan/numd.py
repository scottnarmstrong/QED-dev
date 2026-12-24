import json,sys,os,pickle,time
from num import *
def full():
    j=json.load(open(os.path.join(HERE,'..','set_e_completions','data','f3c_completion.json'))); return target()+[(a,c) for a,c in j['completion']]
if __name__=='__main__':
    dv=sys.argv[1]; t0=time.time(); dd={}
    for a,c in full():
        l=dd.setdefault(tuple(a),[0]*12)
        for i,x in enumerate(c): l[i]+=x
    tg=list(dd.items())
    F1,P=build(tg,None if dv=='sym' else int(dv))
    print(dv,'terms',len(P),'F1',len(F1),time.time()-t0,'support',len({k[1:] for k in P.to_dict()}) , 'max u+v',max(k[1]+k[2] for k in P.to_dict()),'max u+v+w',max(k[1]+k[2]+k[3] for k in P.to_dict()))
    pickle.dump({k:int(c.p) if c.q==1 else (int(c.p),int(c.q)) for k,c in P.to_dict().items()},open('Pd%s.pkl'%dv,'wb'))
