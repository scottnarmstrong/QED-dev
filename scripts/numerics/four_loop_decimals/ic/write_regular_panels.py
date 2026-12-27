"""Runs write_regular_panel for the five panels and writes NumPanelJoin.lean.  Usage: write_regular_panels.py PRECISION OUTDIR."""
import sys,subprocess,pickle,math
p,out=int(sys.argv[1]),sys.argv[2]
for k in range(1,6): subprocess.run([sys.executable,'-W','ignore','write_regular_panel.py',str(k),str(p),out],check=True)
Q=[pickle.load(open(f'{out}/panel{k}.pkl','rb')) for k in range(1,6)]
t='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''+''.join(f'public import QED.FourLoop.SetOneC.NumPanel{k}\n' for k in range(1,6))+'''
/-!
# Group I(c), decimals: the tests at the common end points of the regular panels

The jump of the approximate solution and the ratio of the weights, in units of `2 ^ (-%d)`. The
numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.PanelJoin
'''%p
for k in range(1,5):
    A,B=Q[k-1],Q[k]; J=[abs(sum(a)-sum(c*(-1)**i for i,c in enumerate(b))) for a,b in zip(A['P'],B['P'])]
    eta=max(-(-j//w) for j,w in zip(J,B['w'])); y=1000; x=max(-(-y*u//v) for u,v in zip(A['w'],B['w'])); print('join',k,k+1,'eta',eta,'max jump',max(J),'ratio',x/y)
    t+=f'''
theorem join_test{k} : joinAll {A['a']} {B['a']} {eta} {x} {y} Panel{k}.sol Panel{k+1}.sol
    Panel{k}.wt Panel{k+1}.wt = true := by decide +kernel
'''
t+='\nend QED.FourLoop.DressedLoop.Num.PanelJoin\n\nend\n'; open(f'{out}/NumPanelJoin.lean','w').write(t)
