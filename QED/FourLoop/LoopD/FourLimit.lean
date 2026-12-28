/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineNumer
public import QED.FourLoop.LoopD.OddZero
public import QED.FourLoop.LoopD.RegulatorLimit
public import QED.FourLoop.SetFour.InnerRotation

/-!
# Group IV(d): the integral of the products in four dimensions

* `integral_loop_first`: the loop momentum integral of the products gives the light-by-light
  tensor;
* `integral_open`: at fixed photon regulators the remaining integral over three momenta is the
  integral of the group. The charge part of the open line is removed by the rotation of the
  external momentum, and the odd part has the integral zero;
* `sumR_conj`: the integral is real;
* `integral_sumR`: **the integral of the products at fixed photon regulators** is `valueReg`;
* `four_value`: **the integral of the products** is the coefficient of the group.
-/

public section

open Complex MeasureTheory Matrix
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.LoopC (Term sqAt vecAt dotC gramC)
open QED.FourLoop.InnerLight

namespace QED.FourLoop.LoopD

/-! ### The path -/

/-- The momenta of the products on the path are those of the integral with half of its shift. -/
theorem momD_snoc (b : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) (j : Fin 3) :
    momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q) j.castSucc.castSucc =
      -constPath (partShift (1 / 2) (-b)) (-b) j := by
  have hj : j.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
  have hs : lengthS (QED.DimReg.spatial (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q) j.castSucc) =
      spaceNorm ((-b) j) := by
    simp only [lengthS, QED.DimReg.spatial, Fin.snoc_castSucc, spaceNorm, Pi.neg_apply, neg_sq]
  have hp : 0 < 1 + spaceNorm ((-b) j) := by
    have : 0 ≤ spaceNorm ((-b) j) := Real.sqrt_nonneg _
    linarith
  rw [momD, Fin.snoc_castSucc]
  funext μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp only [Fin.cons_zero, Fin.snoc_castSucc, pathD, ite_eq_right hj, shiftS, hs, constPath,
      partShift, pathShift, Pi.neg_apply, ofReal_neg]
    have e : spaceNorm ((-b) j) / (4 * (1 + spaceNorm ((-b) j))) =
        1 / 2 * (spaceNorm ((-b) j) / (2 * (1 + spaceNorm ((-b) j)))) := by
      field_simp
      norm_num
    simp only [Pi.neg_apply] at e
    rw [e]
    ring
  · simp [constPath]

theorem momD_last (q : Fin 4 → Fin 4 → ℝ) : momD q 4 = restE 1 := Fin.snoc_last _ _

theorem momD_loop (b : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q) 3 = castE q := by
  have h : momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q) 3 =
      momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q) (Fin.last 3).castSucc := rfl
  rw [h, momD, Fin.snoc_castSucc]
  funext μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · have : (Fin.last 3 : Fin 4) = 3 := rfl
    simp [pathD, this, castE,
      show Fin.snoc (α := fun _ => Fin 4 → ℝ) b q 3 = q from Fin.snoc_last _ _]
  · simp [castE,
      show Fin.snoc (α := fun _ => Fin 4 → ℝ) b q 3 = q from Fin.snoc_last _ _]

/-- Almost everywhere no line vanishes on the path. -/
theorem ae_lineD_ne : ∀ᵐ q : Fin 4 → Fin 4 → ℝ, ∀ F n, lineD F (momD q) n ≠ 0 := by
  filter_upwards [ae_all_iff.2 ae_good] with q hq F n
  by_cases hn : n < 14
  · have h := re_pos (hq F) (t := 0) ⟨n, hn⟩
    rw [gramD_zero, lineAt_gramC] at h
    intro e
    change 0 < (lineD F (momD q) n).re at h
    rw [e, zero_re] at h
    exact lt_irrefl _ h
  · have h : rowU F n = 0 := by
      rw [rowU, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hn)]
      rfl
    rw [lineD, h, ite_eq_right (by omega)]
    simp [sqAt, dotC, vecAt]

/-! ### The loop momentum -/

/-- The integrand over three momenta: the photons, the open line without its charge part and its
odd part, and the light-by-light tensor. -/
@[expose] noncomputable def openR (μ Λ : ℝ) (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ j, photonReg μ Λ (sqC (photon z j))) *
    ∑ ν, (lineRem z ν - 1 / 4 * lineOdd z ν) * box (photon z) ν

/-- **The loop momentum first**: at fixed regulators the products give the tensor. -/
theorem integral_loop_first (μ Λ : ℝ) : ∫ q, sumR μ Λ (momD q) = -(1 / 256) *
    (Real.pi : ℂ) ^ 2 * ∫ a, openR μ Λ (constPath (partShift (1 / 2) a) a) := by
  let Z (b : Fin 3 → Fin 4 → ℝ) := constPath (partShift (1 / 2) (-b)) (-b)
  let P (b : Fin 3 → Fin 4 → ℝ) : ℂ := ∏ j, photonReg μ Λ (sqC (photon (Z b) j))
  obtain ⟨-, -, h⟩ := integral_loop (integrable_sumR μ Λ)
  have hq : ∀ᵐ p : (Fin 3 → Fin 4 → ℝ) × (Fin 4 → ℝ), ∀ F n,
      lineD F (momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) p.1 p.2)) n ≠ 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Fin 4 → ℝ) (Fin.last 3)
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => Fin 4 → ℝ)
      (Fin.last 3)).symm e
    have h1 := he.quasiMeasurePreserving.ae ae_lineD_ne
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin 3 → Fin 4 → ℝ)))
      (ν := (volume : Measure (Fin 4 → ℝ)))).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with p hp
    have h3 : e.symm p.swap = Fin.snoc (α := fun _ => Fin 4 → ℝ) p.1 p.2 :=
      Fin.insertNth_last (α := fun _ => Fin 4 → ℝ) p.2 p.1
    rwa [h3] at hp
  have hin (b : Fin 3 → Fin 4 → ℝ) (hb : ∀ᵐ q : Fin 4 → ℝ, ∀ F n,
      lineD F (momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q)) n ≠ 0) :
      ∫ q, sumR μ Λ (momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q)) =
        -(1 / 256) * (Real.pi : ℂ) ^ 2 * openR μ Λ (Z b) := by
    let M (q : Fin 4 → ℝ) := momD (Fin.snoc (α := fun _ => Fin 4 → ℝ) b q)
    have m0 (q) : M q 0 = -Z b 0 := momD_snoc b q 0
    have m1 (q) : M q 1 = -Z b 1 := momD_snoc b q 1
    have m2 (q) : M q 2 = -Z b 2 := momD_snoc b q 2
    have hB (ν : Fin 4 → Fin 4) := boxV_integral (-b) (six ν 0 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (M := M) m0 m1 m2 (momD_loop b)
    simp only [six_outer] at hB
    have e : ∀ᵐ q : Fin 4 → ℝ, sumR μ Λ (M q) = -(1 / 256) * (P b * ∑ ν,
        (lineRem (Z b) ν - 1 / 4 * lineOdd (Z b) ν) *
          ∑ F : Fin 3, 2 * boxV F (M q) (six ν 0 0)) := by
      filter_upwards [hb] with q hn
      rw [sumR_line (momD_last _) (momD_snoc b q) hn]
      simp only [← photonSq_eq 0, photonSq_photon (momD_snoc b q)]
      rfl
    rw [integral_congr_ae e, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun ν _ => (hB ν).1.const_mul _]
    simp only [integral_const_mul, (hB _).2, openR]
    simp only [P, Z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [h, integral_congr_ae ((Measure.ae_ae_of_ae_prod hq).mono hin), integral_const_mul]
  congr 1
  exact integral_neg_eq_self (fun a : Fin 3 → Fin 4 → ℝ =>
    openR μ Λ (constPath (partShift (1 / 2) a) a)) volume

/-! ### The open line -/

/-- The sum over the places of one insertion. -/
private theorem sum_inserted (μ Λ : ℝ) (G A : Spin) (S : Fin 3 → Spin) (z : Fin 3 → Fin 4 → ℂ) :
    ∑ i : Fin 3, lineInt μ Λ G (inserted S A (some i)) z =
      (∏ j, photonReg μ Λ (sqC (photon z j))) *
        ∑ ν, trace (G * insOne S ν A) * box (photon z) ν := by
  simp only [lineInt, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun ν _ => ?_)
  simp only [insOne, Finset.mul_sum, trace_sum, Finset.sum_mul, inserted]

private theorem openR_eq (μ Λ : ℝ) (z : Fin 3 → Fin 4 → ℂ) : openR μ Λ z =
    kernelReg μ Λ 1 z + 1 / 12 * (∑ k : Fin 3, ∑ i : Fin 3, lineInt μ Λ (gammaE k.succ)
      (inserted (fun j => electron (z j)) (gammaE k.succ) (some i)) z) -
    1 / 4 * lineInt μ Λ (slashE (restE 1)) (inserted (fun j => electron (z j)) 1 none) z +
    1 / 4 * restInt μ Λ (slashE (restE 1)) 1 none z -
    1 / 4 * ∑ i : Fin 3, restInt μ Λ 1 (slashE (restE 1)) (some i) z := by
  simp only [restInt, sum_inserted]
  simp only [lineInt, inserted, kernelReg, openR, inv_one, ofReal_one, one_smul, one_mul,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, lineRem, lineOdd,
    ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h (k : Fin 3) : lineOne (fun j => electron (z j)) ν k.succ =
      insOne (fun j => electron (z j)) ν (gammaE k.succ) := rfl
  simp only [h, ← Finset.mul_sum]
  ring

/-- The integral of five terms. -/
private theorem integral_five {f₁ f₂ f₃ f₄ f₅ : (Fin 3 → Fin 4 → ℝ) → ℂ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅) :
    ∫ a, (f₁ a + f₂ a - f₃ a + f₄ a - f₅ a) =
      (∫ a, f₁ a) + (∫ a, f₂ a) - (∫ a, f₃ a) + (∫ a, f₄ a) - ∫ a, f₅ a := by
  have h12 : Integrable fun a => f₁ a + f₂ a := h₁.add h₂
  have h13 : Integrable fun a => f₁ a + f₂ a - f₃ a := h12.sub h₃
  have h14 : Integrable fun a => f₁ a + f₂ a - f₃ a + f₄ a := h13.add h₄
  rw [integral_sub h14 h₅, integral_add h13 h₄, integral_sub h12 h₃, integral_add h₁ h₂]

/-- **The integral over the three photon momenta.** The charge part and the odd part drop out. -/
theorem integral_open {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    ∫ a, openR μ Λ (constPath (partShift (1 / 2) a) a) =
      ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ 1 fun j => path (a j) := by
  have t0 : (0 : ℝ) < 1 / 2 := by norm_num
  have t1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hK := kernelReg_shift hμ hΛ le_rfl t0 t1
  have hE (G A : Spin) (i : Option (Fin 3)) := lineInt_shift hμ hΛ G A i t0.le t1
  have hR (G A : Spin) (i : Option (Fin 3)) := (restInt_shift hμ hΛ G A i t0.le t1).1
  simp only at hE
  have fG : flip5 (slashE (restE 1)) = -slashE (restE 1) := flip5_slashE _
  have o1 := restInt_zero hμ hΛ (G := slashE (restE 1)) (A := 1) (i := none)
    (.inl ⟨rfl, fG⟩) t0.le t1
  have o2 (i : Fin 3) := restInt_zero hμ hΛ (G := 1) (A := slashE (restE 1)) (i := some i)
    (.inr ⟨by simp, flip5_one, fG⟩) t0.le t1
  -- the rotation at real momenta
  have rot := rotation μ Λ hμ hΛ
  simp only at rot
  have r1 : ∑ k : Fin 3, ∑ i : Fin 3, ∫ a : Fin 3 → Fin 4 → ℝ, lineInt μ Λ (gammaE k.succ)
      (inserted (fun j => electron (castE (a j))) (gammaE k.succ) (some i))
        (fun j => castE (a j)) = 3 * ∫ a : Fin 3 → Fin 4 → ℝ, lineInt μ Λ (slashE (restE 1))
          (inserted (fun j => electron (castE (a j))) 1 none) fun j => castE (a j) := by
    refine Eq.trans ?_ (rot.trans rfl)
    have hi (k i : Fin 3) := integrable_lineInt hμ hΛ (gammaE k.succ) (gammaE k.succ) (some i)
    rw [Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun i _ => hi k i).symm,
      ← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hi k i]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [sum_inserted, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun ν _ => ?_)
    rw [← Finset.sum_mul]
    rfl
  have i1 : Integrable fun a : Fin 3 → Fin 4 → ℝ => (1 / 12 : ℂ) * ∑ k : Fin 3, ∑ i : Fin 3,
      lineInt μ Λ (gammaE k.succ) (inserted (fun j =>
        electron (constPath (partShift (1 / 2) a) a j)) (gammaE k.succ) (some i))
          (constPath (partShift (1 / 2) a) a) :=
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (hE (gammaE k.succ) (gammaE k.succ) (some i)).1).const_mul _
  have i2 := (hE (slashE (restE 1)) 1 none).1.const_mul (1 / 4)
  have i3 := (hR (slashE (restE 1)) 1 none).const_mul (1 / 4)
  have i4 : Integrable fun a : Fin 3 → Fin 4 → ℝ => (1 / 4 : ℂ) * ∑ i : Fin 3,
      restInt μ Λ 1 (slashE (restE 1)) (some i) (constPath (partShift (1 / 2) a) a) :=
    (integrable_finsetSum _ fun i _ => hR 1 (slashE (restE 1)) (some i)).const_mul _
  have v1 : ∫ a : Fin 3 → Fin 4 → ℝ, (1 / 12 : ℂ) * ∑ k : Fin 3, ∑ i : Fin 3,
      lineInt μ Λ (gammaE k.succ) (inserted (fun j =>
        electron (constPath (partShift (1 / 2) a) a j)) (gammaE k.succ) (some i))
          (constPath (partShift (1 / 2) a) a) =
      1 / 4 * ∫ a : Fin 3 → Fin 4 → ℝ, lineInt μ Λ (slashE (restE 1))
        (inserted (fun j => electron (castE (a j))) 1 none) fun j => castE (a j) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (hE (gammaE k.succ) (gammaE k.succ) (some i)).1]
    have h (k : Fin 3) := integral_finsetSum (μ := volume) Finset.univ fun i _ =>
      (hE (gammaE k.succ) (gammaE k.succ) (some i)).1
    simp only [h, (hE _ _ _).2, r1]
    ring
  have v4 : ∫ a : Fin 3 → Fin 4 → ℝ, (1 / 4 : ℂ) * ∑ i : Fin 3,
      restInt μ Λ 1 (slashE (restE 1)) (some i) (constPath (partShift (1 / 2) a) a) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hR 1 (slashE (restE 1)) (some i)]
    simp only [o2, Finset.sum_const_zero, mul_zero]
  simp only [openR_eq]
  rw [integral_five hK.1 i1 i2 i3 i4, v1, v4, integral_const_mul, integral_const_mul, o1,
    (hE _ _ _).2, hK.2]
  ring

/-! ### The integral is real -/

private theorem momD_neg (q : Fin 4 → Fin 4 → ℝ) (a : Fin 5) (μ : Fin 4) :
    momD (-q) a μ = -(starRingEnd ℂ) (momD q a μ) := by
  have hp (i : Fin 4) : pathD (QED.DimReg.spatial (-q)) i = pathD (QED.DimReg.spatial q) i := by
    simp only [pathD, shiftS, lengthS, QED.DimReg.spatial, Pi.neg_apply, neg_sq]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [momD, Fin.snoc_last]
    fin_cases μ <;> simp [restE]
  · simp only [momD, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun b => ?_) μ
    · simp [hp]
      ring
    · simp

/-- **The reflection of all momenta** gives the complex conjugate. -/
theorem sumR_conj (μ Λ : ℝ) (q : Fin 4 → Fin 4 → ℝ) :
    sumR μ Λ (momD (-q)) = (starRingEnd ℂ) (sumR μ Λ (momD q)) := by
  have hv (v : LoopC.Mom) (ρ : Fin 4) :
      vecAt (momD (-q)) v ρ = -(starRingEnd ℂ) (vecAt (momD q) v ρ) := by
    simp only [vecAt, map_sum, map_mul, map_intCast, momD_neg, mul_neg, Finset.sum_neg_distrib]
  have hg (a b : Fin 5) : gramC (momD (-q)) a b = (starRingEnd ℂ) (gramC (momD q) a b) := by
    simp only [gramC, dotC, map_sum, map_mul, momD_neg, neg_mul_neg]
  have hl (F : Fin 3) (n : ℕ) :
      lineD F (momD (-q)) n = (starRingEnd ℂ) (lineD F (momD q) n) := by
    have h1 : (starRingEnd ℂ) (if n < 4 then 0 else 1) = if n < 4 then 0 else 1 := by
      split_ifs <;> simp
    simp only [lineD, sqAt, dotC, hv, map_add, map_sum, map_mul, neg_mul_neg, h1]
  have hr (s : ℂ) : photonReg μ Λ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (photonReg μ Λ s) := by
    simp only [photonReg, map_sub, map_inv₀, map_add, map_pow, conj_ofReal]
  have hf (F : Fin 3) (τ : List (Factor LoopC.Mom) × Term) :
      fracR μ Λ F (momD (-q)) τ = (starRingEnd ℂ) (fracR μ Λ F (momD q) τ) := by
    have hn := LoopC.map_numer (starRingEnd ℂ) ((4 : ℝ) : ℂ) 1 (gramC (momD q)) τ
    have ha (h : Fin 17) : (formU F).lineAt (gramC (momD (-q))) h =
        (starRingEnd ℂ) ((formU F).lineAt (gramC (momD q)) h) := by
      simp only [GaussForm.lineAt, map_add, map_sum, map_mul, conj_ofReal, hg]
    simp only [fracR, fracV, hl, hr, ha, map_mul, map_div₀, map_prod, map_pow, hn, map_one,
      conj_ofReal]
    rw [show gramC (momD (-q)) = fun a b => (starRingEnd ℂ) (gramC (momD q) a b) from
      funext fun a => funext fun b => hg a b]
  have hs (L : List (List (Factor LoopC.Mom) × Term)) (F : Fin 3) :
      (L.map (fracR μ Λ F (momD (-q)))).sum =
        (starRingEnd ℂ) (L.map (fracR μ Λ F (momD q))).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun τ _ => hf F τ)
  simp only [sumR, combine, hs, map_mul, map_sum, map_add, map_neg, map_div₀, map_one, map_ofNat,
    conj_ofReal]

/-- **The integral of the products at fixed photon regulators.** -/
theorem integral_sumR {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, sumR μ Λ (momD q) = (valueReg μ Λ 1 : ℂ) := by
  set J := ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ 1 fun j => path (a j) with hJ
  have h1 : ∫ q, sumR μ Λ (momD q) = -(1 / 256) * (Real.pi : ℂ) ^ 2 * J := by
    rw [integral_loop_first, integral_open hμ hΛ]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the integral is real
  have h2 : (starRingEnd ℂ) (∫ q, sumR μ Λ (momD q)) = ∫ q, sumR μ Λ (momD q) := by
    rw [← integral_conj]
    simp only [← sumR_conj]
    exact integral_neg_eq_self (fun q => sumR μ Λ (momD q)) volume
  have h3 : (starRingEnd ℂ) J = J := by
    rw [h1] at h2
    simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_pow, conj_ofReal] at h2
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) h2
  have h4 : (J.re : ℂ) = J := conj_eq_iff_re.1 h3
  have h5 : ∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ 1 fun j => path (a j)).re = J.re :=
    integral_re (integrable_kernelReg hμ hΛ le_rfl)
  rw [h1, valueReg, h5]
  push_cast
  rw [h4]
  field_simp

/-- **The integral of the products in four dimensions** is the coefficient of group IV(d). -/
theorem four_value :
    ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, integrand q = (a1EightSetIVd : ℂ) :=
  four_of_regulated fun _ _ hμ hΛ => integral_sumR hμ hΛ

end QED.FourLoop.LoopD

end
