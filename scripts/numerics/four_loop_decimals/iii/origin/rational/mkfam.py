import re,pickle,ast
B='QED/ThreeLoopE/'
def conv(t):
    t=re.sub(r'\.ofNat (\d+)',r'\1',t); t=re.sub(r'\.negSucc (\d+)',lambda m:str(-int(m[1])-1),t); return ast.literal_eval(' '.join(t.split()))
def lst(f,name):
    t=open(B+f+'.lean').read(); i=re.search(r'def '+name+r'\b',t).end(); t=t[i:]; t=t[t.index(':=')+2:]; t=re.split(r'\n\n|\n/--',t)[0]
    try: return conv(t)
    except Exception: return sum((lst(f,p) for p in re.findall(r'\b\w+_\d+\b',t)),[])
def add(L):
    o={}
    for n,c in L:
        q=o.setdefault(tuple(n),[0]*8)
        for i,x in enumerate(c): q[i]+=x
    return {n:c for n,c in o.items() if any(c)}
T={}
T['aS0']=add(lst('SetECertF2aS0','f2aS0Target')+lst('SetEF2aBare','s0Completion')+[]); D='SetECtDens'
assert add(lst(D,'ctF2aS0Rem'))==add(lst('SetEF2aBare','s0Completion'))
T['aV0t']=add(lst('SetECertF2aV0t','f2aV0tTarget')+lst(D,'ctF2aV0tRem'))
T['aV0p']=add(lst('SetECertF2aV0p','f2aV0pTarget')+lst(D,'ctF2aV0pRem'))
T['aV1p']=add(lst('SetECertF2aV1p','f2aV1pTarget')+lst(D,'ctF2aV1pRem'))
T['bS0']=add(lst('SetECertF2bS0','f2bS0Target')+lst('SetEF2bBare','s0Completion'))
T['bV0t']=add(lst('SetECertF2bV0t','f2bV0tTarget')+lst('SetEF2bBare','v0tCompletion'))
T['bV0p']=add(lst('SetECertF2bV0p','f2bV0pTarget')+lst(D,'ctF2bV0pRem'))
T['bV1p']=add(lst('SetECertF2bV1p','f2bV1pTarget')+lst(D,'ctF2bV1pRem'))
O={}
for n in ('S0','S1','V0t','V1t','V0p','V1p','V2p'):
    r={'S0':'ctF1aS0Rem','V0t':'ctF1aV0tRem','V0p':'ctF1aV0pRem'}.get(n)
    O[n]=add(lst('SetECertF1a'+n,'f1a'+n+'Target')+(lst(D,r) if r else []))
pickle.dump((O,T),open('ct.pkl','wb'))
tail=[(0,0,1,0),(1,0,1,0),(0,1,1,0),(0,0,1,1)]
momA=[(1,0,0,0),(0,1,0,0),(-1,0,0,1),(-1,-1,0,1),(0,-1,0,1)]+tail
momB=[(1,0,0,0),(0,1,0,0),(-1,0,0,1),(-1,-1,0,1),(1,1,0,0)]+tail
F={'A':(momA,[0,0,1,1,1,1,0,0,0],{(1,1,1,1,1,1,0,0,0):[1]},{'completion':[]}),'B':(momB,[0,0,1,1,0,1,0,0,0],{(1,1,1,1,0,1,0,0,0):[1]},{'completion':[]})}
pickle.dump(F,open('fam.pkl','wb'))
for k in T: print(k,len(T[k]),min(min(n[:2]) for n in T[k]),max(max(n[:2]) for n in T[k]),max(sum(x for x in n if x>0) for n in T[k]))
# labels needed for massive photon ph
for fam in 'AB':
    for ph in (0,1):
        S=set()
        for k in T:
            if k[0]==fam.lower():
                for n in T[k]:
                    a=1-n[ph]; assert a>=0
                    for j in range(a+1): m=list(n);m[ph]=1-j;S.add(tuple(m)+(1,0,0,0))
        open('ibp/%s%d.in.want'%(fam,ph),'w').write(''.join(' '.join(map(str,l))+'\n' for l in sorted(S))); print(fam,ph,len(S))
