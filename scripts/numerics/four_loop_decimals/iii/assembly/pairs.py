"""AssemblyPairs.lean from the statements tendsto_bare_of_ne of the 19 pairs."""
import re,os,sys
from place import *
names=[('A',0,0),('A',0,1),('B',1,0),('B',1,1),('B',1,2),('C',2,0),('C',2,1),('D',3,0),('D',3,1),('D',3,2),('G',6,0),('G',6,2),('H',7,0),('H',7,1),('I',8,0),('I',8,1),('J',9,0),('J',9,1),('J',9,2)]
fam=[0,3,6,9,3,9,12,15,18,21]
have=[u for u in names if os.path.exists(W+f'Cut{u[0]}{u[2]}/Pole.lean')]
out=[]
for F,f,p in have:
    c=f'Cut{F}{p}'; s=open(W+c+'/Pole.lean').read(); s=s[s.index('theorem tendsto_bare_of_ne'):]
    hyp=re.sub(r'\s+',' ',s[:s.index(' :\n    Tendsto')])
    conds=re.findall(r'\((h\d) : (.*?)\)(?= \(|$)',hyp)
    args=[]
    for h,e in conds:
        m=re.fullmatch(r'T₀ ≠ (.*)',e)
        if m: args.append('(ne_bad h1 (by simp [badSet]))')
        elif e=='2 * T₀ ^ 2 - 3 * T₀ - 6 ≠ 0': args.append('(quad_b0 h0 h1)')
        elif e=='T₀ ^ 2 + 2 * T₀ - 6 ≠ 0': args.append('(quad_g2 h0 h1)')
        else: sys.exit('new condition '+e+' in '+c)
    k=fam[f]+p
    out.append(f'''theorem small_{F}{p} : Small badSet fun d T => (bareVal d T {f} {p}).re -
    (rightComb {c}.box {c}.q 1 {k} {c}.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    {c}.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      '''+'\n      '.join(args)+'\n')
head=r'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyBad
@IMPORTS@

/-!
# The bare densities in the form for the assembly

For each pair of a family and a massive photon the real part of the bare density is a combination of
labels, up to a remainder that tends to zero.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

theorem toFour_nhds : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

theorem toFour_irr_real : ∀ᶠ d : ℝ in toFour, Irr d := toFour_dims.mono fun _ hd => irr_of_dims hd

'''
imp='\n'.join(f'public import QED.FourLoop.SetThree.Num.Cut{F}{p}.Pole' for F,f,p in have)
open(OUT+'AssemblyPairs.lean','w').write(head.replace('@IMPORTS@',imp)+'\n'+'\n'.join(out)+'\nend QED.FourLoop.SetThree.Num\n\nend\n')
print(len(have),'pairs; missing',[u[0]+str(u[2]) for u in names if u not in have])
