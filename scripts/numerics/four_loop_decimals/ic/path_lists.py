"""Reads the integer lists of NumPathData.lean (as written by write_path_data) and the system of the last panel."""
import re,ast,math
SRC='out/NumPathData.lean'
_t=open(SRC).read()
def get(n): m=re.search(r'def '+n+r' [^=]*:=(.*?)(?=\n\n)',_t,re.S); return ast.literal_eval(' '.join(m[1].split()))
firstDen,firstNum,startDen,startNum,secondDen,secondNum=[get(q) for q in ('firstDen','firstNum','startDen','startNum','secondDen','secondNum')]
def flip(l):   # l(1-t)
    r=[]
    for c in reversed(l):
        s=[0]*(len(r)+1)
        for i,a in enumerate(r): s[i]+=a; s[i+1]-=a
        if not s: s=[0]
        s[0]+=c; r=s
    return r
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
ent=lambda i,j:(secondNum[i][j] if j<len(secondNum[i]) else [])
d_=trim(flip(secondDen)); G_=[[trim([-c for c in flip(ent(i,j))]) for j in range(20)] for i in range(20)]
