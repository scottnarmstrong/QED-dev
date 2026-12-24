/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMir
public import QED.ChainProof.SetELetterMassVal
public import QED.ChainProof.SetELetterOk

/-!
# The soft row of f2a

The letters `D` of f3b and f3g are `fFix` times one scalar integral each: that of f3b has one more
power of the last line, that of f3g one more power of the middle line. In the mean over the two
photons they add up to the part f2a of the letter `D` of `j₂`, in which each line in turn has one
more power. The numerators of f3b and f3g are these scalars with each line raised by one integration
by parts (`certEb`, `certEg`); the rest is the mirror symmetry of the block.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine
open QED.ChainProof.SetECrossMaj.LetJ2

namespace QED.ChainProof.SetECrossMaj

/-- The certificate for f3b: its numerator is the scalar integral with one more power of the last
line, with each line raised by one integration by parts. -/
def certEb : LetterCert := liftCert (massTwoTab crossMom) [([0, 0, 1], 1)] [(0, 1), (1, 1), (2, 2)]

/-- The certificate for f3g, with one more power of the middle line. -/
def certEg : LetterCert := liftCert (massTwoTab crossMom) [([0, 1], 1)] [(0, 1), (1, 2), (2, 1)]

/-- A lifted scalar integral with the factor `2`. -/
private theorem val_lift {C : LetterCert} {G V : CPoly} {p : Pack.Par}
    (h : C.packedCheck p (massTwoTab crossMom) = true) (hG : CPoly.eqv G C.data = true)
    (hV : C.value = V) (h1 : C.kNum = [([], 2)]) (h2 : C.kDen = [([], 1)]) {d a b : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal crossMom G d a b = 2 * massVal crossMom V d a b := by
  have h3 := massVal_cert h (massOK_iff (q := crossMom) (by decide)) hd.le ha hb (fun _ => 1)
    (mem_orth.2 fun _ => one_pos) (by rw [h2]; simp [CPoly.eval, Mono.eval])
  rw [h1, h2, hV] at h3
  have h4 : massVal crossMom G d a b = massVal crossMom C.data d a b := by
    unfold massVal
    simp only [CPoly.eval_of_eqv hG]
  rw [h4, h3]
  simp [CPoly.eval, Mono.eval]

private theorem evalV (v : ℕ → ℝ) : j2aDV.eval v = v 0 + v 1 + v 2 := by
  simp [j2aDV, CPoly.eval, Mono.eval, add_assoc]

/-- The scalar integrals of the three families, in the mean. -/
private theorem soft_real {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    massVal crossMom F3b.DG0 d x y + massVal crossMom F3b.DG0 d y x +
        1 / 2 * (massVal crossMom F3g.DG0 d x y + massVal crossMom F3g.DG0 d y x) =
      massVal crossMom j2aDV d x y + massVal crossMom j2aDV d y x := by
  have b {x y : ℝ} (hx : 0 < x) (hy : 0 < y) := val_lift (C := certEb)
    (G := F3b.DG0) (V := [([0, 0, 1], 1)])
    (p := ⟨[3, 3, 4, 2, 2, 5, 5, 7, 7, 6, 5],
      [1, 1, 2, 0, 0, 2, 2, 4, 4, 3, 3], 210, 14⟩)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl hd hx hy
  have g {x y : ℝ} (hx : 0 < x) (hy : 0 < y) := val_lift (C := certEg)
    (G := F3g.DG0) (V := [([0, 1], 1)])
    (p := ⟨[3, 4, 3, 2, 2, 5, 5, 7, 7, 6, 5],
      [1, 2, 1, 0, 0, 2, 2, 4, 4, 3, 3], 210, 14⟩)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl hd hx hy
  have mb := massVal_mir (N := [([0, 0, 1], 1)]) (by decide) d x y
  have mg := massVal_mir (N := [([0, 1], 1)]) (by decide) d x y
  have mv := massVal_mir (N := j2aDV) (by decide) d x y
  rw [b hx hy, b hy hx, g hx hy, g hy hx, mb, mg, mv]
  have h1 := massVal_comb (q := crossMom) (N := [([0, 0, 1], 1)] ++ mirP [([0, 0, 1], 1)])
    (P₁ := [([0, 0, 1], 1)]) (P₂ := mirP [([0, 0, 1], 1)])
    (c₁ := [([], 1)]) (c₂ := [([], 1)]) (by decide)
    (fun v => by rw [CPoly.eval_append]; simp [CPoly.eval, Mono.eval])
    (by decide) (by decide) hd hx hy
  have h2 := massVal_comb (q := crossMom) (N := [([0, 0, 1], 1)] ++ mirP [([0, 0, 1], 1)])
    (P₁ := j2aDV) (P₂ := [([0, 1], 1)]) (c₁ := [([], 1)]) (c₂ := [([], -1)]) (by decide)
    (fun v => by
      rw [evalV]
      simp [CPoly.eval, Mono.eval, mirP, mirM]
      ring) (by decide) (by decide) hd hx hy
  have e1 : massVal crossMom (mirP [([0, 1], 1)]) d x y = massVal crossMom [([0, 1], 1)] d x y := by
    unfold massVal
    simp [CPoly.eval, Mono.eval, mirP, mirM]
  have e2 : massVal crossMom (mirP j2aDV) d x y = massVal crossMom j2aDV d x y := by
    unfold massVal
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [evalV]
    simp [CPoly.eval, Mono.eval, mirP, mirM, j2aDV]
    ring_nf
    simp
  rw [h1] at h2
  simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval] at h2
  push_cast at h2
  rw [e1, e2]
  linear_combination 2 * h2

/-- **The soft row of f2a**: f3b and f3g give the part f2a of the letter `D` of `j₂`, in the mean
over the two photons. -/
theorem relSoftA : RelSoftA := by
  intro d h4 _ x y hx hy
  have h := congrArg (fun t : ℝ => (t : ℂ)) (soft_real (by linarith : 0 < d) hx hy)
  push_cast [crossMom] at h
  change _ = -16 * projP d * (massC crossMom j2aDV d x y + massC crossMom j2aDV d y x)
  simp only [closedRows, massC, Complex.ofReal_re, projP, crossMom]
  linear_combination -128 * ((d : ℂ) - 1) * (d - 2) * h

end QED.ChainProof.SetECrossMaj
