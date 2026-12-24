"""Convert he6's f3h.json (key S; U as a list of factors `us`, separate `sign`) to the format of cmp_h.py. Optional second run with altered copies.
Usage: python3 conv_h.py F3H.JSON OUT.json [--raw] ; python3 conv_h.py F3H.JSON --controls"""
import json,sys,copy
def pm(a,b):
    r={}
    for k,c in a:
        for l,e in b:
            q=tuple(x+y for x,y in zip(k,l)); r[q]=r.get(q,0)+c*e
    return [[list(k),c] for k,c in sorted(r.items()) if c]
def conv(S,dm2=True):
    """dm2: multiply every numerator by d - 2 (the data of f3b0b1e3 leave this factor out)"""
    S=copy.deepcopy(S); P=S['P']; seen={}
    for t in S['terms']:
        us=tuple(t.pop('us')); sg=t.pop('sign'); t['num']=[[[sg*x for x in (([p-2*q for p,q in zip([0]+c,c+[0])]) if dm2 else c)],m] for c,m in t['num']]
        if len(us)==1: t['u']=us[0]; continue
        if us not in seen:
            u=P[us[0]]
            for i in us[1:]: u=pm(u,P[i])
            seen[us]=len(P); P.append(u)
        t['u']=seen[us]
    return S
if __name__=='__main__':
    S=json.load(open(sys.argv[1]))['S']
    if sys.argv[2]!='--controls': json.dump(conv(S,'--raw' not in sys.argv),open(sys.argv[2],'w')); sys.exit()
    import cmp_h
    def run(nm,f):
        K=copy.deepcopy(S); f(K); json.dump(conv(K),open('ctl_h.json','w'))
        try: ok=cmp_h.main('ctl_h.json',None,True)
        except AssertionError as e: ok=False
        print(nm.ljust(46),'ACCEPTED' if ok else 'rejected',flush=True); return ok
    assert run('unchanged',lambda K:None)
    R=[]
    for i in range(9):
        def one(K,i=i): c=K['terms'][i]['num'][(7*i+3)%len(K['terms'][i]['num'])][0]; c[next(j for j,x in enumerate(c) if x)]+=1
        R.append(run('term %d, one coefficient +1'%i,one)); R.append(run('term %d, sign'%i,lambda K,i=i:K['terms'][i].update(sign=-1))); R.append(run('term %d left out'%i,lambda K,i=i:K['terms'].pop(i)))
    used=sorted({a for t in S['terms'] for _,m in t['num'] for a,_ in m})
    for a in used:
        def at(K,a=a): K['atoms'][a][0][0][1]+=1
        R.append(run('atom %d, one coefficient +1'%a,at))
    R.append(run('scale 3',lambda K:K.update(scale=3)))
    print('altered',len(R),'rejected',R.count(False),'| atoms used',len(used),'of',len(S['atoms']))
