/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8SectorComparison
public import QED.DimReg.ThreeLoopVal8D8Schwinger
public import QED.DimReg.IrrDim

/-!
# Continuation of checked faces with unit powers

A sector certificate bounds the physical leaf exponents on the dimension
strip. The same continuation represents val8 and agrees with the Schwinger
integral wherever the unshifted exponents are absolutely convergent.
-/

@[expose] public section

open Complex MeasureTheory Set MvPolynomial
open QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

/-- The physical dimension parameter. -/
def d8UnitDim (ε : ℂ) : ℂ := 4 - 2 * ε

theorem differentiable_d8UnitDim : Differentiable ℂ d8UnitDim := by
  unfold d8UnitDim
  fun_prop

/-- The constant term of a sector exponent at dimension four and unit powers. -/
def d8UnitBase (f : AffForm) : ℤ :=
  f.1 + ((List.finRange N).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

/-- The exact affine form corresponding to a particular sector variable. -/
def d8UnitForm (S : LPSectorData N) (T : Finset (Fin N)) (ps : List (Fin N × Fin N))
    (k : Fin N) : AffForm :=
  leafForm S.D (flagsOf T) ps (S.leafMin T ps) k

theorem d8UnitLeafS (S : LPSectorData N) (T : Finset (Fin N)) (ps : List (Fin N × Fin N))
    (k : Fin N) (ε : ℂ) :
    let f := d8UnitForm S T ps k
    S.leafS T ps (fun _ _ => 1) d8UnitDim ε k = (d8UnitBase (N := N) f : ℂ) - (f.2.2 : ℂ) * ε := by
  dsimp only
  unfold d8UnitForm
  have H := leafExp_eq_eval_leafForm S.D (flagsOf T) ps
    (S.leafMin T ps) (fun _ => 1) (d8UnitDim ε) k
  rw [flagSet_flagsOf] at H
  rw [LPSectorData.leafS, H]
  simp only [AffForm.eval, d8UnitBase, sum_map_finRange, mul_one, d8UnitDim]
  push_cast
  ring

theorem d8UnitLeafS_re (S : LPSectorData N) (T : Finset (Fin N)) (ps : List (Fin N × Fin N))
    (k : Fin N) (ε : ℂ) :
    let f := d8UnitForm S T ps k
    (S.leafS T ps (fun _ _ => 1) d8UnitDim ε k).re =
      (d8UnitBase (N := N) f : ℝ) - (f.2.2 : ℝ) * ε.re := by
  rw [d8UnitLeafS]
  simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

theorem d8Unit_reGt (S : LPSectorData N)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      (-1 : ℤ) ≤ d8UnitBase (N := N) f ∧ |f.2.2| ≤ 6)
    {ε : ℂ} (hε : |ε.re| < 1 / 2) : S.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm S T ps k
  have ha : (-1 : ℝ) ≤ (d8UnitBase (N := N) f : ℝ) := by
    exact_mod_cast (bounds T ps hp k).1
  have hb : |(f.2.2 : ℝ)| ≤ 6 := by exact_mod_cast (bounds T ps hp k).2
  have H : |(f.2.2 : ℝ) * ε.re| < 3 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg ε.re)]
  change (-5 : ℝ) < (d8UnitBase (N := N) f : ℝ) - (f.2.2 : ℝ) * ε.re
  linarith [(abs_lt.mp H).2]

theorem d8Unit_regular_of_irr (S : LPSectorData N)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      f.2.2 = 0 → 1 ≤ d8UnitBase (N := N) f)
    {ε : ℂ} (hd : Irr (4 - 2 * ε)) (T : Finset (Fin N)) (ps : List (Fin N × Fin N))
    (hp : ps ∈ (S.tree T).paths) (k : Fin N) (j : ℕ) :
    S.leafS T ps (fun _ _ => 1) d8UnitDim ε k + j ≠ 0 := by
  rw [d8UnitLeafS]
  let f := d8UnitForm S T ps k
  change ((d8UnitBase (N := N) f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0
  intro he
  by_cases h : f.2.2 = 0
  · have H : (1 : ℝ) ≤ d8UnitBase (N := N) f := by exact_mod_cast bounds T ps hp k h
    have hr := congrArg Complex.re he
    simp only [h, Int.cast_zero, zero_mul, sub_zero, add_re, intCast_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact hd.exponent_ne_zero h j he

theorem d8Unit_regular (S : LPSectorData N)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      f.2.2 = 0 → 1 ≤ d8UnitBase (N := N) f)
    {ε : ℂ} (him : ε.im ≠ 0) (T : Finset (Fin N)) (ps : List (Fin N × Fin N))
    (hp : ps ∈ (S.tree T).paths) (k : Fin N) (j : ℕ) :
    S.leafS T ps (fun _ _ => 1) d8UnitDim ε k + j ≠ 0 :=
  d8Unit_regular_of_irr S bounds (irr_dim him) T ps hp k j

/-- The physical sector value with the Lee–Pomeransky Gamma prefactor. -/
noncomputable def d8UnitVal (S : LPSectorData N) (ε : ℂ) : ℂ :=
  Gamma (d8UnitDim ε / 2) / Gamma (2 * d8UnitDim ε - N) *
    S.lpCont 5 (fun _ _ => 1) d8UnitDim ε

theorem meromorphicAt_d8UnitVal (S : LPSectorData N) {ε : ℂ}
    (hε : S.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε) :
    MeromorphicAt (d8UnitVal S) ε := by
  have h := S.meromorphicAt_lpCont 5 (fun _ => differentiable_const _) differentiable_d8UnitDim hε
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  exact ((g (f := fun z => d8UnitDim z / 2) (by unfold d8UnitDim; fun_prop)).div
    (g (f := fun z => 2 * d8UnitDim z - N) (by unfold d8UnitDim; fun_prop))).mul h

/-- A checked unit-power sector value agrees with the corresponding irrational val8 value. -/
theorem d8UnitVal_eq_val8_of_irr {K : ℕ} (S : LPSectorData N) (w : Fin N → ℕ)
    (h : ℕ) (hh : 0 < h) (g : Fin N ↪ Fin 9) (σ : Fin (N + K) ≃ Fin 8)
    (he : g = mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb))
    (n : Fin 9 → ℤ) (hn : ∀ i, 0 ≤ n i) (h8 : n 8 = 0)
    (ha : ∀ j, j ∈ range g ↔ 0 < n j) (hunit : ∀ i, n (g i) = 1)
    (hsum : ∑ i : Fin 9, (n i : ℂ) = N) (hmax : ∀ i, max 1 (n i) = 1)
    (hEq : ∀ x, S.G.eval x = lpPoly.eval (mellinZeroExtend g x))
    (hp : ∀ x ∈ posOrthant N, 0 < S.G.eval x)
    (hlin : ∀ j ∉ range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j.val 0 = 1 ∧
      ∀ i ∉ range g, i ≠ j → t.1.getD i.val 0 = 0)
    (hs : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k, 1 ≤ slopeZ w h (d8UnitForm S T ps k))
    {ε : ℂ} (hd : Irr (4 - 2 * ε)) (hr : S.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε)
    (hreg : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k (j : ℕ),
      S.leafS T ps (fun _ _ => 1) d8UnitDim ε k + j ≠ 0) :
    d8UnitVal S ε = val8 n (d8UnitDim ε) := by
  have hν : (fun _ : Fin N => (1 : ℂ)) = fun i => (n (g i) : ℂ) := by
    funext i
    simp [hunit]
  rw [val8_eq_lpCont_active S w h hh g σ he n hn h8 ha hEq hp hlin hs
    (ν := fun _ _ => 1) (d := d8UnitDim) (z := ε) 5 hν hd hr hreg]
  simp only [d8UnitVal, mellinActiveFactor8, hsum, hmax, Int.cast_one, Gamma_one, inv_one,
    Finset.prod_const_one, mul_one, div_eq_mul_inv]

/-- A checked unit-power sector value agrees with the corresponding nonreal val8 value. -/
theorem d8UnitVal_eq_val8 {K : ℕ} (S : LPSectorData N) (w : Fin N → ℕ)
    (h : ℕ) (hh : 0 < h) (g : Fin N ↪ Fin 9) (σ : Fin (N + K) ≃ Fin 8)
    (he : g = mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb)) (n : Fin 9 → ℤ)
    (hn : ∀ i, 0 ≤ n i) (h8 : n 8 = 0) (ha : ∀ j, j ∈ range g ↔ 0 < n j)
    (hunit : ∀ i, n (g i) = 1) (hsum : ∑ i : Fin 9, (n i : ℂ) = N) (hmax : ∀ i, max 1 (n i) = 1)
    (hEq : ∀ x, S.G.eval x = lpPoly.eval (mellinZeroExtend g x))
    (hp : ∀ x ∈ posOrthant N, 0 < S.G.eval x)
    (hlin : ∀ j ∉ range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j.val 0 = 1 ∧
      ∀ i ∉ range g, i ≠ j → t.1.getD i.val 0 = 0)
    (hs : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k, 1 ≤ slopeZ w h (d8UnitForm S T ps k))
    {ε : ℂ} (him : ε.im ≠ 0) (hr : S.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε)
    (hreg : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k (j : ℕ),
      S.leafS T ps (fun _ _ => 1) d8UnitDim ε k + j ≠ 0) :
    d8UnitVal S ε = val8 n (d8UnitDim ε) :=
  d8UnitVal_eq_val8_of_irr S w h hh g σ he n hn h8 ha hunit hsum hmax hEq hp hlin hs
    (irr_dim him) hr hreg

/-- At absolute convergence a checked unit-power value is the Schwinger integral. -/
theorem d8UnitVal_eq_schwinger {m : ℕ} (S : LPSectorData (m + 1)) (P : FeynmanFamily (m + 1))
    (hPoly : P.lpPoly = fun x => S.G.eval x) (hP : P.IsHomogeneous)
    (hU : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → 0 < eval x P.U)
    (hF : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → 0 < eval x P.F)
    (hL : P.loops = 3) {ε : ℂ}
    (ha : 0 < (P.projA (fun _ => 1) (d8UnitDim ε)).re)
    (hb : 0 < (P.projB (fun _ => 1) (d8UnitDim ε)).re)
    (hε : S.ReGt (fun _ _ => 1) d8UnitDim 0 ε) :
    IntegrableOn (P.schwIntegrand (fun _ => 1) (d8UnitDim ε)) (posOrthant (m + 1)) ∧
      d8UnitVal S ε = ∫ x in posOrthant (m + 1), P.schwIntegrand (fun _ => 1) (d8UnitDim ε) x := by
  have hI := S.lpConvergent_of_re differentiable_d8UnitDim hε
  have he := S.lpIntegral_eq_lpCont 5 differentiable_d8UnitDim hε
  rw [← hPoly] at hI he
  obtain ⟨hI', hE⟩ := d8_integral_eq_schwinger P (fun _ => 1) (d8UnitDim ε) hP hU hF ha hb hI
  refine ⟨hI', ?_⟩
  simp only [Gamma_one, Finset.prod_const_one, div_one] at hE
  rw [← hE, FeynmanFamily.integral, he]
  have hs : ∑ _ : Fin (m + 1), (1 : ℂ) = (↑(m + 1) : ℂ) := by simp
  have hp : P.prefactor (fun _ => 1) (d8UnitDim ε) =
      Gamma (d8UnitDim ε / 2) / Gamma (2 * d8UnitDim ε - (↑(m + 1) : ℂ)) := by
    unfold FeynmanFamily.prefactor
    rw [hL, hs]
    simp only [Gamma_one, Finset.prod_const_one, mul_one]
    congr 2
    push_cast
    ring
  rw [d8UnitVal, hp]

end QED.DimReg.ThreeLoop
