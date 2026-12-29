"""Freeze the two orders of functions and the map of the shell to the path."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys, textwrap
B=Path('../fourloop/basis')
def lines(n):
    f=B/n
    print(n,sha256(f.read_bytes()).hexdigest())
    return [s.split() for s in f.read_text().splitlines()]
allrows=lines('path884.ix')
closed=[int(x) for x, in lines('path884.closed')]
shell=lines('set1x.ix')
names=[int(row[0]) for row in allrows]
assert len(allrows)==len(set(names))==884
assert len(closed)==len(set(closed))==857
assert len(shell)==283
assert closed==[k for k in names if k in closed]
short=[names.index(k) for k in closed]
lookup=[short.index(i) if i in short else 0 for i in range(884)]
loc=[]
for j,r in enumerate(shell,1):
    assert int(r[0])==j
    i=closed.index(109398 if j==211 else 700000+j)
    assert r[1:8]==allrows[short[i]][1:8]
    loc.append(i)
assert len(set(loc))==283
inverse=[loc.index(i) if i in loc else 0 for i in range(857)]
deg={"0":0,"C":1,"Q":2}
pw=[deg[allrows[i][4]] for i in short]
assert Counter(pw)=={0:687,1:153,2:17}
assert {i for i,x in enumerate(pw) if x==2}<=(set(loc))
assert Counter(pw[i] for i in loc)=={0:205,1:61,2:17}
print('special endpoint',loc[210],short[loc[210]])
def table(ns,data):
    line=[]
    for j in range(0,len(data),32):
        chunk=', '.join(map(str,data[j:j+32]))
        line.append(textwrap.fill('['+chunk+']',width=98,initial_indent='  ',
                                  subsequent_indent='    '))
    note={'basisNames':'The identifiers of the full basis.',
          'selected':'The retained positions in the basis.',
          'positions':'The places on the path of the shell entries.',
          'numerators':'The numerator powers in the retained order.'}
    private={'back':'Left inverse of the map into the full basis.',
             'undoPositions':'Left inverse of the shell positions.'}
    prefix='/-- '+note[ns]+' -/\ndef ' if ns in note else '/-- '+private[ns]+' -/\nprivate def '
    return prefix+ns+' : List (List ℕ) := [\n'+',\n'.join(line)+']\n\n'

header="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs

/-!
# The order of the 857 functions and the 283 shell entries

All positions are zero based. The tables contain blocks of 32 natural
numbers, with a shorter last block. The two inverse tables are used only
to check injectivity. Function identifiers carry no analytic assertion.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Read a number at a zero-based position in blocks of 32. -/
def entry (T : List (List ℕ)) (i : ℕ) : ℕ :=
  ((T.getD (i / 32) []).getD (i % 32) 0)

"""
out=header
for key,x in [('basisNames',names),('selected',short),('back',lookup),('positions',loc),
              ('undoPositions',inverse),('numerators',pw)]:
    out+=table(key,x)
out+="""
/-- The identifier of a function before the restriction of the equations. -/
def fullName (i : Fin 884) : ℕ := entry basisNames i

/-- The position of the function in the full system. -/
def fullSlot (i : Fin 857) : Fin 884 := Fin.ofNat 884 (entry selected i)

/-- The identifier of the function carried on the path. -/
def pathName (i : Fin 857) : ℕ := fullName (fullSlot i)

/-- The path slot at which to read a shell entry, indexed from zero. -/
def shellSlot (k : ℕ) : Fin 857 := Fin.ofNat 857 (entry positions k)

/-- Number of copies of the scalar product in the numerator. -/
def degree (i : Fin 857) : ℕ := entry numerators i

/-- A stored scalar product is twice the actual scalar product. -/
def divisor (i : Fin 857) : ℕ := 2 ^ degree i

/-- All 857 positions in the full system are different. -/
theorem fullSlot_injective : Function.Injective fullSlot := by
  have h : ∀ i : Fin 857, entry back (fullSlot i) = i.val := by decide +kernel
  intro i j hij
  exact Fin.ext ((h i).symm.trans ((congrArg (fun k : Fin 884 => entry back k) hij).trans
    (h j)))

/-- All 283 positions of the final integrals are different. -/
theorem shellSlot_injective : Function.Injective (fun i : Fin 283 => shellSlot i) := by
  have h : ∀ i : Fin 283, entry undoPositions (shellSlot i) = i.val := by decide +kernel
  intro i j hij
  exact Fin.ext ((h i).symm.trans
    ((congrArg (fun k : Fin 857 => entry undoPositions k) hij).trans (h j)))

/-- The 211th shell entry is the replacement function. -/
theorem pathName_shellSlot : ∀ k : Fin 283,
    pathName (shellSlot k) = if k.val = 210 then 109398 else 700001 + k.val := by
  decide +kernel

/-- The exponent is at most two on the whole path. -/
theorem degree_le_two : ∀ i, degree i ≤ 2 := by decide +kernel

/-- The positions carrying a quadratic numerator. -/
def squareSlots : List ℕ :=
  [825, 826, 829, 830, 831, 832, 833, 834, 835, 836, 839, 840, 841, 842, 843, 844, 845]

/-- Exactly these positions have a square. -/
theorem degree_eq_two : ∀ i, degree i = 2 ↔ i.val ∈ squareSlots := by decide +kernel

/-- Every square has a shell entry. -/
theorem square_on_shell (i : Fin 857) (hi : degree i = 2) :
    ∃ k : Fin 283, shellSlot k = i := by
  have h : ∀ j : Fin 857, degree j = 2 →
      shellSlot (Fin.ofNat 283 (entry undoPositions j)).val = j := by decide +kernel
  exact ⟨_, h i hi⟩

/-- None of the path denominators is zero. -/
theorem divisor_pos (i : Fin 857) : 0 < divisor i := Nat.pow_pos (by decide)

end QED.FourLoop.GroupV.OtherFive
"""
target=Path('QED/FourLoop/GroupV/OtherFive/JointLayout.lean')
text=out.replace("\n\n\n/--","\n\n/--")
if sys.argv[1:]==['--write']:
    if not target.exists() or target.read_text()!=text:
        target.write_text(text)
elif len(sys.argv)==1:
    assert target.read_text()==text, 'layout does not match the source files'
    print('checked',target)
else:
    raise SystemExit('use --write to regenerate the layout')
