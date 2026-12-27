"""The factors of ctLabs (Num/Ct/Density.lean) as combinations of labels."""
import pathlib,re,sys
sys.path.append(str(pathlib.Path(__file__).resolve().parents[1]))
import paths
from math import comb
from model import *
LEAN=paths.REPO/'QED/ThreeLoopE'
def lean_list(file,name):
    t=(LEAN/file).read_text(); m=re.search(rf'^def {name} : LinComb :=(.*?)(?=\n\n)',t,re.M|re.S); return eval(m[1].strip())
def tables():
    """the tables of the three-loop files with their completions: name -> [(label, coefficients in d)]"""
    T={}; D=paths._tables()
    for a,c in (('','f1a'),('a','f2a'),('b','f2b')):
        for f in ('S0','S1','V0t','V1t','V0p','V1p','V2p') if not a else ('S0','V0t','V0p','V1p'):
            T[a+f]=[(tuple(n),list(p)) for n,p in paths._value(D,c+f+'Target')]
            if a=='b' and f in ('S0','V0t'): T[a+f]+=[(tuple(n),p) for n,p in lean_list('SetEF2bBare.lean',f.lower()+'Completion')]
            elif a or f in ('S0','V0t','V0p'): T[a+f]+=[(tuple(n),p) for n,p in lean_list('SetECtDens.lean','ctF'+c[1:]+f+'Rem')]
    return T
def plain(k,tab,o):
    for n,c in tab:
        s=(-1)**sum(n); Model.ad(o,(k,)+n,{(i,0):s*x for i,x in enumerate(c) if x})
def shift(k,q,tab,o):
    for n,c in tab:
        s=(-1)**sum(n); a=1-n[q]; assert a>=0
        for j in range(a+1):
            m=list(n); m[q]=1-j; Model.ad(o,(k,)+tuple(m),{(i,a-j):s*comb(a,j)*(-1)**(a-j)*x for i,x in enumerate(c) if x})
def clean(o): return {(l[0],l[1:]):p for l,p in o.items() if p}
def targets():
    T=tables(); one={}; two={}
    for f in ('S0','S1','V0t','V1t','V0p','V1p','V2p'):
        o={}; plain(0,T[f],o); one[f,'0']=clean(o); o={}; shift(1,0,T[f],o); one[f,'M']=clean(o)
    for f in ('S0','V0t','V0p','V1p'):
        o={}; plain(0,T['a'+f],o); plain(3,T['b'+f],o); two[f,'0']=clean(o)
        o={}; shift(1,0,T['a'+f],o); shift(2,1,T['a'+f],o); shift(4,0,T['b'+f],o); shift(5,1,T['b'+f],o); two[f,'M']=clean(o)
    return one,two
