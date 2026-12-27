"""The choice of basis of the system that has no apparent singularities."""
import closed_system as sysm
from closed_system import *
L_=lambda *a:tuple(a)
SP={'E0':[(1,('E',0,())),(-h,('1',1,()))],'E0J':[(1,('E',1,(('L',1),))),(-h,('1',2,(('L',1),)))], X:fm(X)}
_o=sysm.fm
sysm.fm=lambda m: SP[m] if m in SP else _o(m)
