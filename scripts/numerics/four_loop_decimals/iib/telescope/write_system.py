"""Writes TwinSpaceSystemData.lean.  usage: write_system.py OUTDIR"""
import sys; sys.dont_write_bytecode=True
import pickle
from write_telescope import coef,lst,table,HEAD,END,OUT
keys,M,G=pickle.load(open('sys54.pkl','rb'))
row=lambda i:['(%d, %s)'%(j-40,coef(M[a,j])) for a,j in sorted(M) if a==i and j>=40]
s=HEAD%('TwinSpaceTeleRows','The boundary terms of the system of fifty-four functions')
s=s.replace('namespace QED.ChainPilot.Twin.Space.Tele','namespace QED.ChainPilot.Twin.Space.Sys\n\nopen Tele (Coef)')
s+=table('bound',('The boundary terms of relation','List (Fin 14 × Coef)','The boundary terms of the forty relations, in the fourteen functions at `t = s`.'),[row(i) for i in range(40)])
s+='\n'+table('edgeTable',('The derivative of the function at `t = s` with number','List (Fin 14 × Coef)','The system of the fourteen functions at `t = s`.'),[row(i) for i in range(40,54)])
s+='\n/-- The boundary terms of the integrand, in the fourteen functions at `t = s`. -/\ndef boundTotal : List (Fin 14 × Coef) := '+lst(['(%d, %s)'%(j-40,coef(G[j])) for j in sorted(G) if j>=40])+'\n'
open(OUT+'TwinSpaceSystemData.lean','w').write(s+END.replace('Space.Tele','Space.Sys'))
