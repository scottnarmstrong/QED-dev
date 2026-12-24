/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordChain
public import QED.Polylog.MovingWordConst
public import QED.ThreeLoopE.SetEI1UStepData

/-!
# Iterated integrals in `t`, `q`, `p`, and the kernel check

`i1uWord w p q t` is the iterated integral of the word `w`, innermost letter first, along the path
from the origin to `(0, 0, t)`, to `(0, q, t)`, to `(p, q, t)`: a letter contributes on a segment
where it is not constant. The five checks `i1u_check₁, …, i1u_check₅` compare the five numbers in
the principal value of group `0` with the 279 terms.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The letters on the segment in `p`. -/
noncomputable def i1uLetP (q t : ℝ) (i : ℕ) : ℝ :=
  if i = 6 then 1 / (t + 1) else if i = 7 then q / ((q + 1) * (t + 1)) else
    if i = 8 then (q * t + q + t) / ((q + 1) * (t + 1) ^ 2) else 0

/-- The letters on the segment in `q`. -/
noncomputable def i1uLetQ (t : ℝ) (i : ℕ) : ℝ :=
  if i = 3 then 1 else if i = 5 ∨ i = 8 then t / (t + 1) else 0

/-- The letters on the segment in `t`. -/
noncomputable def i1uLetT (i : ℕ) : ℝ := if i = 4 then 1 else 0

/-- Words on the segment in `p`. -/
noncomputable def i1uInP (p q t : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, i ∈ [2, 6, 7, 8] then mword (w.map (i1uLetP q t)) p else 0

/-- Words on the segment in `q`. -/
noncomputable def i1uInQ (q t : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, i ∈ [0, 3, 5, 7, 8] then mword (w.map (i1uLetQ t)) q else 0

/-- Words on the segment in `t`. -/
noncomputable def i1uInT (t : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, i ∈ [1, 4, 5, 8] then mword (w.map i1uLetT) t else 0

/-- The iterated integral of a word, innermost letter first. -/
noncomputable def i1uWord (p q t : ℝ) (w : List ℕ) : ℝ :=
  mwordConv (i1uInP p q t) (mwordConv (i1uInQ q t) (i1uInT t)) w.reverse

/-- Value of a list of terms. -/
noncomputable def i1uSum (L : List (List ℕ × ℤ × ℤ × ℤ)) (p q t : ℝ) : ℝ :=
  (L.map fun a => (a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3) * i1uWord p q t a.1).sum

/-! ### The symbolic form -/

/-- Kernel of a letter on the segment in `p`. -/
def i1uCodeP : ℕ → Option ℕ
  | 2 => some 0
  | 6 => some 1
  | 7 => some 2
  | 8 => some 3
  | _ => none

/-- Kernel of a letter on the segment in `q`. -/
def i1uCodeQ : ℕ → Option ℕ
  | 0 => some 0
  | 3 => some 1
  | 5 => some 2
  | 7 => some 0
  | 8 => some 2
  | _ => none

/-- Kernel of a letter on the segment in `t`. -/
def i1uCodeT : ℕ → Option ℕ
  | 1 => some 0
  | 4 => some 1
  | 5 => some 0
  | 8 => some 0
  | _ => none

/-- One term as a target, multiplied by `m`. -/
def i1uTerm (m : ℤ) (a : List ℕ × ℤ × ℤ × ℤ) : MwordTarget :=
  (wordCuts i1uCodeP a.1.reverse).flatMap fun u => (wordCuts i1uCodeQ u.2).flatMap fun v =>
    (wordTrans i1uCodeT v.2).flatMap fun x =>
      [(u.1, v.1, [x], [m * a.2.1]), (u.1, v.1, [x, [0, 1]], [m * a.2.2.1]),
        (u.1, v.1, [x, [0, 1, 1]], [m * a.2.2.2])]

/-- A list of terms as a target. -/
def i1uTarget (m : ℤ) (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordTarget := L.flatMap (i1uTerm m)

/-- The kernels are evaluated by `mwordChain`. -/
abbrev i1uCheck (F : MwordTable.Input) (E : MwordTarget) : Bool :=
  mwordChain i1uTabP i1uTabQ i1uTabT i1uU i1uV F E

theorem i1u_check₁ : i1uCheck i1uIn1 (i1uTarget 1 i1uWords1) = true := by decide +kernel

theorem i1u_check₂ : i1uCheck i1uIn2 (i1uTarget (-1) i1uWords5) = true := by decide +kernel

theorem i1u_check₃ : i1uCheck i1uIn3 (i1uTarget (-1) i1uWords3) = true := by decide +kernel

theorem i1u_check₄ :
    i1uCheck i1uIn4 (i1uTarget 1 i1uWords5 ++ i1uTarget (-1) i1uWords4) = true := by
  decide +kernel

theorem i1u_check₅ :
    i1uCheck i1uIn5 (i1uTarget 1 i1uWords2 ++ i1uTarget (-1) i1uWords5) = true := by
  decide +kernel

end QED.ThreeLoopE
