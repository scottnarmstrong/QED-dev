"""Loads and solves the rows of the differential equations."""
import store
from reduce import *
def get(L):
    t,A=store.load(open('de3a.json' if L==3 else 'de%d.json'%L,'r'))
    return load(t),{i:load(r) for i,r in A.items()}
if __name__=='__main__':
    t,A=get(3)
    print(len(A))
    for i,(r,h) in A.items():
        print(desc(i),{desc(j):(str((x//x.gcd(h)).subs({'s':0})),str((h//x.gcd(h)).subs({'s':0}))) for j,x in r.items() if j[0]==i[0]})
