/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8I3Forms
public import QED.ThreeLoopD.SetDMastersGamma

/-!
# The six-line master I₃ in Laporta–Remiddi normalization

The list following eq. (12) of Laporta–Remiddi (1996), pinned in
`sources/manifest.json`, gives the six denominators D₁ D₂ D₄ D₅ D₆ D₈.
In the coordinates of `QED/DimReg/ThreeLoopPoly.lean`, these are the
two photon lines, the two outside electron lines and the two bubble lines.
The scalar integral is represented near dimension four by the sector
Mellin continuation of its six-parameter Lee–Pomeransky integral.
The factor per loop is as in `QED/DimReg/LR96Family.lean`. The conversion
to the master used in the Laurent table divides by the C of eq. (14).
-/

@[expose] public section

open Complex Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont

namespace QED.ThreeLoopD

/-- The active powers of I₃, with an optional dot on the last line. -/
def i3ActivePowers (dot : Bool) (i : Fin 6) : ℤ :=
  if dot && i == 5 then 2 else 1

/-- The constant powers on the physical dimension line. -/
def i3PhysNu (dot : Bool) (_ : ℂ) (i : Fin 6) : ℂ := i3ActivePowers dot i

/-- The complex dimension corresponding to ε. -/
def i3PhysDim (ε : ℂ) : ℂ := 4 - 2 * ε

/-- The reduced LP integral after one subtraction per sector coordinate. -/
noncomputable def i3PhysLP (dot : Bool) : ℂ → ℂ :=
  i3ActiveSector.lpCont 1 (i3PhysNu dot) i3PhysDim

/-- The six-line integral before division by LR96's C. -/
noncomputable def lr96I3 (ε : ℂ) : ℂ :=
  lr96LoopFactor (i3PhysDim ε) ^ 3 *
    (Gamma (i3PhysDim ε / 2) / Gamma (2 * i3PhysDim ε - 6) * i3PhysLP false ε)

/-- Laporta–Remiddi's master I₃ divided by C(ε). -/
noncomputable def setDMasterI3 (ε : ℂ) : ℂ := lr96I3 ε / lr96C ε

theorem differentiable_i3PhysDim : Differentiable ℂ i3PhysDim := by
  unfold i3PhysDim
  fun_prop

theorem i3PhysNu_false (ε : ℂ) (i : Fin 6) : i3PhysNu false ε i = 1 := by
  simp [i3PhysNu, i3ActivePowers]

theorem i3PhysNu_true (ε : ℂ) (i : Fin 6) :
    i3PhysNu true ε i = 1 + if i = 5 then 1 else 0 := by
  by_cases h : i = 5
  · subst i; norm_num [i3PhysNu, i3ActivePowers]
  · simp [i3PhysNu, i3ActivePowers, h]

/-- The integer-affine form of a physical leaf. -/
def i3LeafForm (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) : AffForm :=
  leafForm i3ActiveDeg (flagsOf T) ps (i3ActiveSector.leafMin T ps) k

/-- The constant term of a physical exponent, including the optional dot. -/
def i3PhysBase (dot : Bool) (f : AffForm) : ℤ :=
  i3FormBase f + if dot then f.2.1.getD 5 0 else 0

theorem i3LeafS_eq (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6)
    (ν : ℂ → Fin 6 → ℂ) (d : ℂ → ℂ) (l : ℂ) :
    i3ActiveSector.leafS T ps ν d l k = (i3LeafForm T ps k).eval (ν l) (d l) := by
  rw [i3LeafForm, ← leafExp_eq_eval_leafForm, flagSet_flagsOf]
  rfl

private theorem i3Eval_phys (f : AffForm) (dot : Bool) (ε : ℂ) :
    f.eval (i3PhysNu dot ε) (i3PhysDim ε) = (i3PhysBase dot f : ℂ) - (f.2.2 : ℂ) * ε := by
  simp only [AffForm.eval, i3PhysDim, i3PhysBase, i3FormBase, sum_map_finRange]
  cases dot
  · simp only [i3PhysNu_false, mul_one, Bool.false_eq_true, ↓reduceIte, add_zero]
    push_cast
    ring
  · simp only [i3PhysNu_true, ↓reduceIte, mul_add, mul_one, Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    push_cast
    have H : ((5 : Fin 6) : ℕ) = 5 := rfl
    simp only [H]
    ring

theorem i3LeafS_phys (dot : Bool) (ε : ℂ) (T : Finset (Fin 6))
    (ps : List (Fin 6 × Fin 6)) (k : Fin 6) :
    i3ActiveSector.leafS T ps (i3PhysNu dot) i3PhysDim ε k =
      (i3PhysBase dot (i3LeafForm T ps k) : ℂ) - ((i3LeafForm T ps k).2.2 : ℂ) * ε := by
  rw [i3LeafS_eq, i3Eval_phys]

theorem i3Form_bounds {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (i3ActiveSector.tree T).paths) (k : Fin 6) :
    let f := i3LeafForm T ps k
    0 ≤ i3FormBase f ∧ (i3FormBase f = 0 → f.2.2 < 0) ∧
      -4 ≤ f.2.2 ∧ f.2.2 ≤ 4 ∧ 1 ≤ i3PhysBase true f := by
  simpa only [i3PhysicalFormOk, decide_eq_true_eq, i3LeafForm, i3PhysBase, ↓reduceIte]
    using i3PhysicalForm_check T ps hps k

private theorem i3Form_mul_lt {f : AffForm} {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hl : -4 ≤ f.2.2) (hu : f.2.2 ≤ 4) : |(f.2.2 : ℝ) * ε.re| < 1 / 10 := by
  rw [abs_mul]
  have h' : |(f.2.2 : ℝ)| ≤ 4 := by
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  nlinarith [mul_le_mul_of_nonneg_right h' (abs_nonneg ε.re)]

theorem i3Phys_reGt (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    i3ActiveSector.ReGt (i3PhysNu dot) i3PhysDim (-1) ε := by
  intro T ps hps k
  rw [i3LeafS_phys]
  simp only [sub_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero]
  let f := i3LeafForm T ps k
  change -1 < (i3PhysBase dot f : ℝ) - (f.2.2 : ℝ) * ε.re
  obtain ⟨hb, _, hl, hu, hd⟩ := i3Form_bounds hps k
  have he := (abs_lt.mp (i3Form_mul_lt hε hl hu)).2
  cases dot
  · have h : (0 : ℝ) ≤ i3PhysBase false f := by
      exact_mod_cast (show 0 ≤ i3PhysBase false f by simpa [i3PhysBase] using hb)
    linarith
  · have h : (1 : ℝ) ≤ i3PhysBase true f := by exact_mod_cast hd
    linarith

theorem i3PhysLeaf_ne (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dot = true ∨ ε ≠ 0) {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (i3ActiveSector.tree T).paths) (k : Fin 6) (j : ℕ) :
    i3ActiveSector.leafS T ps (i3PhysNu dot) i3PhysDim ε k + j ≠ 0 := by
  rw [i3LeafS_phys]
  let f := i3LeafForm T ps k
  change ((i3PhysBase dot f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0
  obtain ⟨hb, hp, hl, hu, hd⟩ := i3Form_bounds hps k
  change 0 ≤ i3FormBase f at hb
  have he := (abs_lt.mp (i3Form_mul_lt hε hl hu)).2
  have hpos (h : 1 ≤ i3PhysBase dot f) :
      0 < (i3PhysBase dot f : ℝ) - (f.2.2 : ℝ) * ε.re + (j : ℝ) := by
    have hh : (1 : ℝ) ≤ i3PhysBase dot f := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpole (h : 1 ≤ i3PhysBase dot f) :
      ((i3PhysBase dot f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0 := by
    intro hz
    have H := congrArg Complex.re hz
    simp only [add_re, sub_re, intCast_re, natCast_re, mul_re, intCast_im, zero_mul,
      sub_zero, zero_re] at H
    exact (hpos h).ne' H
  cases dot
  · by_cases hz : i3FormBase f = 0
    · have hbase : i3PhysBase false f = 0 := by simpa [i3PhysBase] using hz
      have hB : f.2.2 ≠ 0 := (hp hz).ne
      rw [hbase, Int.cast_zero, zero_sub]
      by_cases hj : j = 0
      · subst j
        simp only [Nat.cast_zero, add_zero, neg_ne_zero, mul_ne_zero_iff, Int.cast_ne_zero]
        exact ⟨hB, hε'.resolve_left (by decide)⟩
      · intro hz'
        have H := congrArg Complex.re hz'
        simp only [add_re, neg_re, natCast_re, mul_re, intCast_re, intCast_im, zero_mul,
          sub_zero, zero_re] at H
        have hJ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        linarith
    · apply hpole
      simp only [i3PhysBase, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
  · exact hpole hd

theorem analyticAt_i3PhysLP (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dot = true ∨ ε ≠ 0) : AnalyticAt ℂ (i3PhysLP dot) ε := by
  unfold i3PhysLP
  refine i3ActiveSector.analyticAt_lpCont (ν := i3PhysNu dot) (d := i3PhysDim) 1
    (fun i => (differentiable_const (c := (i3ActivePowers dot i : ℂ))))
    differentiable_i3PhysDim (by simpa only [Nat.cast_one] using i3Phys_reGt dot hε) ?_
  intro T ps hps k j
  exact i3PhysLeaf_ne dot hε hε' hps k j

/-- On the physical convergence strip the continued integral equals the LP integral. -/
theorem i3PhysLP_eq_integral (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dot = true ∨ 0 < ε.re) :
    i3PhysLP dot ε = lpIntegral (fun x => i3ActivePoly.eval x) (i3PhysNu dot ε) (i3PhysDim ε) := by
  symm
  refine i3ActiveSector.lpIntegral_eq_lpCont 1 differentiable_i3PhysDim ?_
  intro T ps hps k
  rw [i3LeafS_phys]
  simp only [sub_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero]
  let f := i3LeafForm T ps k
  change 0 < (i3PhysBase dot f : ℝ) - (f.2.2 : ℝ) * ε.re
  obtain ⟨hb, hp, hl, hu, hd⟩ := i3Form_bounds hps k
  change 0 ≤ i3FormBase f at hb
  have he' := (abs_lt.mp (i3Form_mul_lt hε hl hu)).2
  by_cases h : dot = true
  · subst dot
    have : (1 : ℝ) ≤ i3PhysBase true f := by exact_mod_cast hd
    linarith
  · have hdot : dot = false := Bool.eq_false_of_not_eq_true h
    subst dot
    rw [show i3PhysBase false f = i3FormBase f by simp [i3PhysBase]]
    by_cases hz : i3FormBase f = 0
    · have hneg : (f.2.2 : ℝ) < 0 := by exact_mod_cast hp hz
      have hpos : 0 < ε.re := hε'.resolve_left (by decide)
      rw [hz, Int.cast_zero, zero_sub]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg hpos)
    · have hb' : (1 : ℝ) ≤ i3FormBase f := by
        exact_mod_cast (show 1 ≤ i3FormBase f by omega)
      linarith

end QED.ThreeLoopD
