from uv import *
OS=dict(h='AB',b='A',g='A',j='A',e='B')
def setup(x,os=True):
    f=Fam(x); e=els(f)
    if os:
        for k in OS.get(x,''): e[k].os=tuple(sorted(e[k].set))
    return f,e
def named(e,s): return [tuple(e[c] for c in t) if t!='1' else () for t in s.split()]
if __name__=='__main__':
    x=sys.argv[1]; f,e=setup(x,sys.argv[4:]!=['noos']); fo=named(e,sys.argv[2]) 
    study(f,None,fo,sys.argv[2]+' '+' '.join(sys.argv[4:]),rs=None)
