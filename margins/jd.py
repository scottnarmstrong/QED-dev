from uv import *
for d in (987654321987,5,4):
    f=Fam('j',d); e=els(f); fo=[tuple(e[c] for c in t) if t!='1' else () for t in "1 P A PA C PC AC PAC D AD CD ACD".split()]
    study(f,None,fo,'d=%d'%d)
