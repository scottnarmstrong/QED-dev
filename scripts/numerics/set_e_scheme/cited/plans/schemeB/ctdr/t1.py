import time
from diagrams import *
t=time.time()
F1 = to_integrals(Xproj(ex(ONELOOP_V)),1); print('F1',F1, time.time()-t)
S1 = to_integrals(Sproj(ex(ONELOOP_S)),1); print('Sig1',S1)
S1p = to_integrals(Sproj(delta_p(ex(ONELOOP_S))),1); print("Sig1'",S1p)
