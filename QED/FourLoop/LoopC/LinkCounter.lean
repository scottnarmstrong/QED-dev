/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkInner
public import QED.FourLoop.LoopC.Density

/-!
# Group IV(c): the integral of the subtracted terms over the inner photon

* `counter_line`: the subtracted terms and the two counterterms of the open line, integrated over
  the inner photon with the Gaussian function, are the line without inner photon with the factor
  `kappaOne` and the line with a slashed photon momentum with the factor `-kappaTwo`;
* `counter_sum`: the same for the products of two traces.
-/

@[expose] public section

open Matrix MeasureTheory Complex
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopC

/-- The function is integrable, with the integral `v`. -/
def HasInt (f : E4 → ℂ) (v : ℂ) : Prop := Integrable f ∧ ∫ r, f r = v

theorem HasInt.add {f g : E4 → ℂ} {v w : ℂ} (hf : HasInt f v) (hg : HasInt g w) :
    HasInt (fun r => f r + g r) (v + w) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (by rw [hf.2, hg.2])⟩

theorem HasInt.const_mul {f : E4 → ℂ} {v : ℂ} (hf : HasInt f v) (c : ℂ) :
    HasInt (fun r => c * f r) (c * v) :=
  ⟨hf.1.const_mul c, (integral_const_mul c _).trans (by rw [hf.2])⟩

theorem HasInt.congr {f g : E4 → ℂ} {v w : ℂ} (hf : HasInt f v) (h : ∀ᵐ r, f r = g r)
    (hv : v = w) : HasInt g w := ⟨hf.1.congr h, by rw [← integral_congr_ae h, hf.2, hv]⟩

private theorem hasInt_of {f : E4 → ℂ} {v : ℂ} (h1 : Integrable f)
    (h2 : (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ r, f r = v) : HasInt f (4 * (Real.pi : ℂ) ^ 2 * v) :=
  ⟨h1, by
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← h2]; field_simp⟩

/-! ### Matrices -/

/-- The square of the numerator of the electron. -/
theorem numE_sq (w : Fin 4 → ℂ) : numE 1 (restE 1 + w) * numE 1 (restE 1 + w) =
    (2 : ℂ) • numE 1 (restE 1 + w) - shellAt w • (1 : Mat) := by
  have h := QED.TotalProof.Lbl.Word.slashE_sq (restE 1 + w)
  have e : shellAt w = 1 + ∑ μ, (restE 1 + w) μ ^ 2 := by
    rw [← dotC_rest, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => by simp only [Pi.add_apply]; ring
  rw [neg_smul] at h
  simp only [numE, ofReal_one, one_smul, sub_mul, mul_sub, one_mul, mul_one, h, e]
  module

/-- The slashed external momentum between two electrons. -/
theorem numE_rest (w : Fin 4 → ℂ) : numE 1 (restE 1 + w) * slashE (restE 1) *
    numE 1 (restE 1 + w) = shellAt w • numE 1 (restE 1 + w) -
      numE 1 (restE 1 + w) * numE 1 (restE 1 + w) -
        numE 1 (restE 1 + w) * slashE w * numE 1 (restE 1 + w) := by
  have h : slashE (restE 1) = 1 - numE 1 (restE 1 + w) - slashE w := by
    simp only [numE, slashE_add, ofReal_one, one_smul]; abel
  rw [h]
  set N := numE 1 (restE 1 + w)
  have hN : N * N = (2 : ℂ) • N - shellAt w • (1 : Mat) := numE_sq w
  have h3 : N * N * N = (2 : ℂ) • (N * N) - shellAt w • N := by
    rw [hN, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hN]
  simp only [mul_sub, sub_mul, mul_one, h3]
  module

/-! ### The open line -/

section Line

variable {s : ℝ} {M : ℂ} {q₁ q₃ l : Fin 4 → ℂ}

/-- The values of the letters at the momentum `r`. -/
theorem low_r (q₁ q₃ l r : Fin 4 → ℂ) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (low rU) = numE 1 r := by
  have h : vecAt (moms q₁ q₃ l r) rU = r := by rw [vecAt_moms]; funext μ; simp [rU]
  rw [low, factorMat, h, numE, slashE, ofReal_one]

theorem sl_one (q₁ q₃ l r : Fin 4 → ℂ) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (sl k₁) = slashE q₁ := by
  have h : vecAt (moms q₁ q₃ l r) k₁ = q₁ := by rw [vecAt_moms]; funext μ; simp [k₁]
  rw [sl, factorMat, letterMat, h, slashE]

theorem sl_three (q₁ q₃ l r : Fin 4 → ℂ) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (sl k₃) = slashE q₃ := by
  have h : vecAt (moms q₁ q₃ l r) k₃ = q₃ := by rw [vecAt_moms]; funext μ; simp [k₃]
  rw [sl, factorMat, letterMat, h, slashE]

theorem lineVal_twelve (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ) :
    lineVal M (moms q₁ q₃ l r) 12 = dotC r r + 1 := by
  rw [← lineVal_three M q₁ q₃ l r]; rfl

/-- The open line without inner photon. -/
theorem tree_form {r : Fin 4 → ℂ} (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    openVal M (moms q₁ q₃ l r) [treeTerm []] (idxAt a u ρ) =
      (shellAt q₁)⁻¹ * (shellAt q₃)⁻¹ * (gammaE (a 0) * numE 1 (restE 1 + q₁) * gammaE (a 1) *
        numE 1 (restE 1 + q₃) * gammaE (a 2) * pauliE 1 u ρ).trace := by
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, treeTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, lineVal_four,
    lineVal_five, e0, e1, e2, e3, e4, mul_assoc, mul_one, add_zero, Int.cast_one, one_mul]
  ring

/-- The open line with the square of the electron line on the mass shell. -/
theorem whole_form {r : Fin 4 → ℂ} (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    openVal M (moms q₁ q₃ l r) [⟨-4, (treeTerm []).word, [3, 6, 6, 4, 5]⟩] (idxAt a u ρ) =
      (dotC r r)⁻¹ * (-4 * ((shellAt q₁)⁻¹ * (shellAt q₃)⁻¹) * (gammaE (a 0) *
        numE 1 (restE 1 + q₁) * gammaE (a 1) * numE 1 (restE 1 + q₃) * gammaE (a 2) *
          pauliE 1 u ρ).trace * (shellAt r)⁻¹ ^ 2) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, treeTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, lineVal_four,
    lineVal_five, lineVal_three, lineVal_six, e0, e1, e2, e3, e4, mul_assoc, mul_one, add_zero]
  push_cast
  ring

/-- The open line with a mass insertion. -/
theorem mass_form {r : Fin 4 → ℂ} (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    openVal M (moms q₁ q₃ l r) (massTerms []) (idxAt a u ρ) =
      (shellAt q₁)⁻¹ * (shellAt q₁)⁻¹ * (shellAt q₃)⁻¹ * (gammaE (a 0) *
        (numE 1 (restE 1 + q₁) * numE 1 (restE 1 + q₁)) * gammaE (a 1) * numE 1 (restE 1 + q₃) *
          gammaE (a 2) * pauliE 1 u ρ).trace +
      (shellAt q₁)⁻¹ * (shellAt q₃)⁻¹ * (shellAt q₃)⁻¹ * (gammaE (a 0) *
        numE 1 (restE 1 + q₁) * gammaE (a 1) * (numE 1 (restE 1 + q₃) * numE 1 (restE 1 + q₃)) *
          gammaE (a 2) * pauliE 1 u ρ).trace := by
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, massTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, lineVal_four,
    lineVal_five, e0, e1, e2, e3, e4, mul_assoc, mul_one, add_zero, Int.cast_one, one_mul]
  ring

/-- The open line with a slashed photon momentum. -/
theorem ins_form {r : Fin 4 → ℂ} (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    openVal M (moms q₁ q₃ l r) (insTerms []) (idxAt a u ρ) =
      (shellAt q₁)⁻¹ * (shellAt q₁)⁻¹ * (shellAt q₃)⁻¹ * (gammaE (a 0) *
        (numE 1 (restE 1 + q₁) * slashE q₁ * numE 1 (restE 1 + q₁)) * gammaE (a 1) *
          numE 1 (restE 1 + q₃) * gammaE (a 2) * pauliE 1 u ρ).trace +
      (shellAt q₁)⁻¹ * (shellAt q₃)⁻¹ * (shellAt q₃)⁻¹ * (gammaE (a 0) *
        numE 1 (restE 1 + q₁) * gammaE (a 1) * (numE 1 (restE 1 + q₃) * slashE q₃ *
          numE 1 (restE 1 + q₃)) * gammaE (a 2) * pauliE 1 u ρ).trace := by
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, insTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, sl_one, sl_three,
    lineVal_four, lineVal_five, e0, e1, e2, e3, e4, mul_assoc, mul_one, add_zero, Int.cast_one,
    one_mul]
  ring

/-- The seven subtracted terms with an inner photon. -/
theorem counter_form {r : E4} (a : Fin 3 → Fin 4) (u ρ ν : Fin 4) :
    let E₁ := numE 1 (restE 1 + q₁)
    let E₃ := numE 1 (restE 1 + q₃)
    let d₁ := (shellAt q₁)⁻¹
    let d₃ := (shellAt q₃)⁻¹
    let P := pauliE 1 u ρ
    let N := numE 1 (castE r)
    let v (X w Y : Mat) := (X * (gammaE ν * N * w * N * gammaE ν) * Y).trace
    let e (X Y : Mat) := (X * (gammaE ν * numE 1 (restE 1 + castE r) * gammaE ν) * Y).trace
    openVal M (moms q₁ q₃ l (castE r)) (vertexCounter rU ++ selfCounter rU) (idxIn a u ρ ν) =
      (dotC (castE r) (castE r))⁻¹ * (((sqE r : ℂ) + 1)⁻¹ ^ 2 * (d₁ * d₃) *
          v 1 (gammaE (a 0)) (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P) +
        ((sqE r : ℂ) + 1)⁻¹ ^ 2 * (d₁ * d₃) *
          v (gammaE (a 0) * E₁) (gammaE (a 1)) (E₃ * gammaE (a 2) * P) +
        ((sqE r : ℂ) + 1)⁻¹ ^ 2 * (d₁ * d₃) *
          v (gammaE (a 0) * E₁ * gammaE (a 1) * E₃) (gammaE (a 2)) P +
        (shellAt (castE r))⁻¹ * (d₁ * d₁ * d₃) *
          e (gammaE (a 0) * E₁) (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P) +
        (shellAt (castE r))⁻¹ * (d₁ * d₃ * d₃) *
          e (gammaE (a 0) * E₁ * gammaE (a 1) * E₃) (E₃ * gammaE (a 2) * P) +
        ((sqE r : ℂ) + 1)⁻¹ ^ 2 * (-(d₁ * d₁ * d₃)) *
          v (gammaE (a 0) * E₁) (slashE q₁) (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P) +
        ((sqE r : ℂ) + 1)⁻¹ ^ 2 * (-(d₁ * d₃ * d₃)) *
          v (gammaE (a 0) * E₁ * gammaE (a 1) * E₃) (slashE q₃) (E₃ * gammaE (a 2) * P)) := by
  intro E₁ E₃ d₁ d₃ P N v e
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ : idxIn a u ρ ν 0 = a 0 ∧ idxIn a u ρ ν 1 = a 1 ∧
      idxIn a u ρ ν 2 = a 2 ∧ idxIn a u ρ ν 3 = u ∧ idxIn a u ρ ν 4 = ρ ∧ idxIn a u ρ ν 5 = ν :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, vertexCounter, selfCounter, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, wordMat,
    factorMat_ix, el_one, el_three, el_r, low_r, sl_one, sl_three, lineVal_three, lineVal_four,
    lineVal_five, lineVal_six, lineVal_twelve, e0, e1, e2, e3, e4, e5, mul_one, add_zero,
    Int.cast_one, Int.cast_neg, one_mul, v, e, mul_assoc]
  simp only [dotC_castE, E₁, E₃, d₁, d₃, P, N]
  ring

/-- The subtracted terms and the counterterms of the open line. -/
noncomputable def counterLine (s : ℝ) (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  lineVal M m 3 * (∑ ν, openVal M m (vertexCounter rU ++ selfCounter rU) (idxIn a u ρ ν) +
    openVal M m [⟨-4, (treeTerm []).word, [3, 6, 6, 4, 5]⟩] (idxAt a u ρ)) +
      4 * (s : ℂ) ^ 2 * (waveOne s * openVal M m [treeTerm []] (idxAt a u ρ) -
        massOne s * openVal M m (massTerms []) (idxAt a u ρ))

/-- **The integral of the subtracted terms** of the open line. -/
theorem counter_line (hs : 0 < s) (h₁ : shellAt q₁ ≠ 0) (h₃ : shellAt q₃ ≠ 0)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    HasInt (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) *
      counterLine s M (moms q₁ q₃ l (castE r)) a u ρ) (4 * (Real.pi : ℂ) ^ 2 *
        (kappaOne s * openVal M (moms q₁ q₃ l 0) [treeTerm []] (idxAt a u ρ) -
          kappaTwo s * openVal M (moms q₁ q₃ l 0) (insTerms []) (idxAt a u ρ))) := by
  set E₁ := numE 1 (restE 1 + q₁) with hE₁
  set E₃ := numE 1 (restE 1 + q₃) with hE₃
  set P := pauliE 1 u ρ with hP
  set d₁ := (shellAt q₁)⁻¹ with hd₁
  set d₃ := (shellAt q₃)⁻¹ with hd₃
  have es (μ : Fin 4) : slashE (Pi.single μ (1 : ℂ)) = gammaE μ := by
    simp [slashE, Pi.single_apply]
  -- the eight integrals
  have v0 := (hasInt_of (vertex_mean hs (Pi.single (a 0) 1) 1
    (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).1 (vertex_mean hs _ _ _).2).const_mul (d₁ * d₃)
  have v1 := (hasInt_of (vertex_mean hs (Pi.single (a 1) 1) (gammaE (a 0) * E₁)
    (E₃ * gammaE (a 2) * P)).1 (vertex_mean hs _ _ _).2).const_mul (d₁ * d₃)
  have v2 := (hasInt_of (vertex_mean hs (Pi.single (a 2) 1) (gammaE (a 0) * E₁ * gammaE (a 1) * E₃)
    P).1 (vertex_mean hs _ _ _).2).const_mul (d₁ * d₃)
  have s1 := (hasInt_of (self_mean hs (gammaE (a 0) * E₁)
    (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).1 (self_mean hs _ _).2).const_mul (d₁ * d₁ * d₃)
  have s3 := (hasInt_of (self_mean hs (gammaE (a 0) * E₁ * gammaE (a 1) * E₃)
    (E₃ * gammaE (a 2) * P)).1 (self_mean hs _ _).2).const_mul (d₁ * d₃ * d₃)
  have w1 := (hasInt_of (vertex_mean hs q₁ (gammaE (a 0) * E₁)
    (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).1 (vertex_mean hs _ _ _).2).const_mul
      (-(d₁ * d₁ * d₃))
  have w3 := (hasInt_of (vertex_mean hs q₃ (gammaE (a 0) * E₁ * gammaE (a 1) * E₃)
    (E₃ * gammaE (a 2) * P)).1 (vertex_mean hs _ _ _).2).const_mul (-(d₁ * d₃ * d₃))
  set T := (gammaE (a 0) * E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P).trace with hT
  have q := (hasInt_of (square_mean hs).1 (square_mean hs).2).const_mul (-4 * (d₁ * d₃) * T)
  set M₁ := (gammaE (a 0) * (E₁ * E₁) * gammaE (a 1) * E₃ * gammaE (a 2) * P).trace with hM₁
  set M₃ := (gammaE (a 0) * E₁ * gammaE (a 1) * (E₃ * E₃) * gammaE (a 2) * P).trace with hM₃
  set K₁ := (gammaE (a 0) * (E₁ * slashE q₁ * E₁) * gammaE (a 1) * E₃ * gammaE (a 2) * P).trace
    with hK₁
  set K₃ := (gammaE (a 0) * E₁ * gammaE (a 1) * (E₃ * slashE q₃ * E₃) * gammaE (a 2) * P).trace
    with hK₃
  have g : HasInt (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ)) ((Real.pi : ℂ) ^ 2 / s ^ 2) :=
    integral_gauss hs
  have c := g.const_mul (4 * (s : ℂ) ^ 2 * (waveOne s * (d₁ * d₃ * T) -
    massOne s * (d₁ * d₁ * d₃ * M₁ + d₁ * d₃ * d₃ * M₃)))
  have tot := ((((((v0.add v1).add v2).add s1).add s3).add w1).add w3).add (q.add c)
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  -- the slashed external momentum
  have p1 : (gammaE (a 0) * E₁ * slashE (restE 1) *
      (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).trace = shellAt q₁ * T - M₁ - K₁ := by
    have e : gammaE (a 0) * E₁ * slashE (restE 1) * (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P) =
        gammaE (a 0) * (E₁ * slashE (restE 1) * E₁) * (gammaE (a 1) * E₃ * gammaE (a 2) * P) := by
      simp only [mul_assoc]
    rw [e, hE₁, numE_rest, ← hE₁]
    simp only [mul_sub, sub_mul, trace_sub, mul_smul_comm, smul_mul_assoc, trace_smul,
      smul_eq_mul, hT, hM₁, hK₁, mul_assoc]
  have p3 : (gammaE (a 0) * E₁ * gammaE (a 1) * E₃ * slashE (restE 1) *
      (E₃ * gammaE (a 2) * P)).trace = shellAt q₃ * T - M₃ - K₃ := by
    have e : gammaE (a 0) * E₁ * gammaE (a 1) * E₃ * slashE (restE 1) *
        (E₃ * gammaE (a 2) * P) = gammaE (a 0) * E₁ * gammaE (a 1) *
          (E₃ * slashE (restE 1) * E₃) * (gammaE (a 2) * P) := by
      simp only [mul_assoc]
    rw [e, hE₃, numE_rest, ← hE₃]
    simp only [mul_sub, sub_mul, trace_sub, mul_smul_comm, smul_mul_assoc, trace_smul,
      smul_eq_mul, hT, hM₃, hK₃, mul_assoc]
  have o1 : openVal M (moms q₁ q₃ l 0) [treeTerm []] (idxAt a u ρ) = d₁ * d₃ * T :=
    tree_form a u ρ
  have o2 : openVal M (moms q₁ q₃ l 0) (insTerms []) (idxAt a u ρ) =
      d₁ * d₁ * d₃ * K₁ + d₁ * d₃ * d₃ * K₃ := ins_form a u ρ
  refine tot.congr ?_ ?_
  · have ne : ∀ᵐ r : E4, r ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ne] with r hr
    have hr' : dotC (castE r) (castE r) ≠ 0 := dotC_castE_ne hr
    rw [counterLine, tree_form, mass_form, whole_form]
    simp only [counter_form, lineVal_three]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, es, one_mul]
    rw [← hE₁, ← hE₃, ← hP, ← hd₁, ← hd₃, ← hT, ← hM₁, ← hM₃]
    have sh : shellLine r = shellAt (castE r) := by rw [shellLine, shellAt, dotC_castE]; rfl
    rw [dotC_castE] at hr' ⊢
    rw [sh]
    field_simp
    ring
  · have n1 : d₁ * shellAt q₁ = 1 := inv_mul_cancel₀ h₁
    have n3 : d₃ * shellAt q₃ = 1 := inv_mul_cancel₀ h₃
    have t0 : (1 * gammaE (a 0) * (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).trace = T := by
      simp only [hT, one_mul, mul_assoc]
    have t1 : (gammaE (a 0) * E₁ * gammaE (a 1) * (E₃ * gammaE (a 2) * P)).trace = T := by
      simp only [hT, mul_assoc]
    have m1 : (gammaE (a 0) * E₁ * (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).trace = M₁ := by
      simp only [hM₁, mul_assoc]
    have m3 : (gammaE (a 0) * E₁ * gammaE (a 1) * E₃ * (E₃ * gammaE (a 2) * P)).trace = M₃ := by
      simp only [hM₃, mul_assoc]
    have k1 : (gammaE (a 0) * E₁ * slashE q₁ * (E₁ * gammaE (a 1) * E₃ * gammaE (a 2) * P)).trace =
        K₁ := by simp only [hK₁, mul_assoc]
    have k3 : (gammaE (a 0) * E₁ * gammaE (a 1) * E₃ * slashE q₃ *
        (E₃ * gammaE (a 2) * P)).trace = K₃ := by simp only [hK₃, mul_assoc]
    rw [o1, o2, massOne_split hs, kappaOne, kappaTwo]
    simp only [es, t0, t1, m1, m3, k1, k3, p1, p3]
    push_cast
    have z : (s : ℂ) ^ 2 * ((Real.pi : ℂ) ^ 2 / s ^ 2) = (Real.pi : ℂ) ^ 2 := by field_simp
    linear_combination 4 * (Real.pi : ℂ) ^ 2 * selfShell s * T * d₁ * d₃ * (n1 + n3) +
      4 * (waveOne s * (d₁ * d₃ * T) - (selfOne s - selfShell s) *
        (d₁ * d₁ * d₃ * M₁ + d₁ * d₃ * d₃ * M₃)) * z

end Line

/-! ### The products of two traces -/

/-- A vector is no index. -/
theorem one_vec' (q : ℕ) (v : Mom) : one q (Letter.vec v) = 0 := by
  simp [one, count]

theorem inner_counter : ∀ b ∈ vertexCounter rU ++ selfCounter rU, HasInner b := by
  intro b hb q
  simp only [vertexCounter, selfCounter, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [ix, el, low, sl, countF_site, countF_prop, countF_nil, one_idx, one_vec']
    split_ifs <;> omega

theorem plain_whole : ∀ b ∈ [(⟨-4, (treeTerm []).word, [3, 6, 6, 4, 5]⟩ : Term)], HasPlain b := by
  intro b hb
  rw [List.mem_singleton.1 hb]
  exact plain_tree [] (treeTerm []) (by simp)

theorem plain_ins (d : List ℕ) : ∀ b ∈ insTerms d, HasPlain b := by
  intro b hb q
  simp only [insTerms, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [ix, el, sl, countF_site, countF_prop, countF_nil, one_idx, one_vec']
    split_ifs <;> omega

theorem sumV_append (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (L L' : List Term) :
    sumV M m (L ++ L') = sumV M m L + sumV M m L' := by
  rw [sumV_eq, sumV_eq, sumV_eq, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun a _ => by rw [List.map_append, List.sum_append])

/-- The subtracted terms and the counterterms of the products of two traces. -/
noncomputable def counterF (s : ℝ) (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  lineVal M m 3 * sumV M m (counterTerms rU) + 4 * (s : ℂ) ^ 2 *
    (waveOne s * sumV M m [treeTerm []] - massOne s * sumV M m (massTerms []))

theorem counterF_eq (s : ℝ) (M : ℂ) {m : Fin 5 → Fin 4 → ℂ} (h4 : m 4 = restE 1) :
    counterF s M m = photV M m * ∑ a, ∑ u, ∑ ρ, loopVal M m (idxAt a u ρ) *
      counterLine s M m a u ρ := by
  rw [counterF, counterTerms, ← List.append_assoc, sumV_append, sumV_inner h4 inner_counter,
    sumV_plain h4 plain_whole, sumV_plain h4 (plain_tree []), sumV_plain h4 (plain_mass [])]
  simp only [counterLine, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => by ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
  · congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => by ring

theorem HasInt.sum {ι : Type*} (S : Finset ι) {f : ι → E4 → ℂ} {v : ι → ℂ}
    (h : ∀ i, HasInt (f i) (v i)) : HasInt (fun r => ∑ i ∈ S, f i r) (∑ i ∈ S, v i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, (integral_finsetSum _ fun i _ => (h i).1).trans
    (Finset.sum_congr rfl fun i _ => (h i).2)⟩

/-- **The integral of the subtracted terms** over the inner photon. -/
theorem counter_sum {s : ℝ} (hs : 0 < s) (M : ℂ) {q₁ q₃ : Fin 4 → ℂ} (l : Fin 4 → ℂ)
    (h₁ : shellAt q₁ ≠ 0) (h₃ : shellAt q₃ ≠ 0) :
    HasInt (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) *
      counterF s M (moms q₁ q₃ l (castE r))) (4 * (Real.pi : ℂ) ^ 2 *
        (kappaOne s * sumV M (moms q₁ q₃ l 0) [treeTerm []] -
          kappaTwo s * sumV M (moms q₁ q₃ l 0) (insTerms []))) := by
  have h (a : Fin 3 → Fin 4) (u ρ : Fin 4) := (counter_line (M := M) (l := l) hs h₁ h₃ a u ρ
    ).const_mul (loopVal M (moms q₁ q₃ l 0) (idxAt a u ρ))
  have h' := ((HasInt.sum Finset.univ fun a => HasInt.sum Finset.univ fun u =>
    HasInt.sum Finset.univ fun ρ => h a u ρ)).const_mul (photV M (moms q₁ q₃ l 0))
  refine h'.congr (.of_forall fun r => ?_) ?_
  · have e : photV M (moms q₁ q₃ l (castE r)) = photV M (moms q₁ q₃ l 0) := by
      simp only [photV, lineVal, List.getD_cons_succ, List.getD_cons_zero, sqAt, vecAt_moms, k₁,
        k₃]
      simp
    rw [counterF_eq s M rfl, e, mul_left_comm]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    rw [loopVal_inner M _ _ _ (castE r) 0]
    ring
  · rw [sumV_plain rfl (plain_tree []), sumV_plain rfl (plain_ins [])]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => by ring

/-- The whole integrand is the products and the subtracted terms. -/
theorem sumAll_split (s : ℝ) {M : ℂ} {m : Fin 5 → Fin 4 → ℂ} (h4 : m 4 = restE 1)
    (h : ∀ n, lineVal M m n ≠ 0) :
    sumAll s M m = lineVal M m 3 * sumV M m (lineTerms rU) + counterF s M m := by
  have hp : dotC (vecAt m ext) (vecAt m ext) = -1 := by
    rw [vecAt_ext, h4]; simp [dotC, restE, Fin.sum_univ_four]
  rw [sumAll, counterF, sumV_chords h hp]
  ring

end QED.FourLoop.LoopC

end
