/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.ClosedWord
public import QED.FourLoop.GroupV.SoftLimit.Dual

/-!
# The first component of a side in dual numbers

`GammaRep.fst_halfSeries_dual`: if the matrices of the crossing photons have no second component,
then the first component of a side in dual numbers is the side for the matrices.

A half word is integrated over its side photons. The first component is a continuous linear map and
commutes with the integral, because the integrand is integrable: behind each point at least one
photon is open, so each line has a fixed positive height and is bounded by a power of the aspects,
and the weights of the photons have all moments.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The heights of photon momenta add, and the aspect of the sum is at most the product of the
aspects. -/
private theorem height_sum (u : Times) (hu : ∀ i, 0 < u i)
    (z : MomentumSample D) (s : Finset Photon) :
    let h := ∑ i ∈ s, u i / 16
    let K := ∑ i ∈ s, scaledMomentum (u i) (z i)
    IsInStripOrZero h K ∧ height K = h ∧ aspect K ≤ ∏ i ∈ s, aspect (scaledMomentum 1 (z i)) := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp [IsInStripOrZero, height, aspect]
  | @insert i s hi ih =>
    let h : ℝ := ∑ k ∈ s, u k / 16
    let K : Momentum D := ∑ k ∈ s, scaledMomentum (u k) (z k)
    have hh : 0 ≤ h := Finset.sum_nonneg fun k _ => by positivity [hu k]
    obtain ⟨_, _, hs, hheight, hasp⟩ :=
      (height_add_scaledMomentum D (u i) (z i) (hu i)).2.2.2 h K hh ih.1
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    change IsInStripOrZero (u i / 16 + h) (scaledMomentum (u i) (z i) + K) ∧
      height (scaledMomentum (u i) (z i) + K) = u i / 16 + h ∧
      aspect (scaledMomentum (u i) (z i) + K) ≤
        aspect (scaledMomentum 1 (z i)) * ∏ k ∈ s, aspect (scaledMomentum 1 (z k))
    rw [add_comm (u i / 16) h, add_comm (scaledMomentum (u i) (z i)) K]
    refine ⟨Or.inr hs, hheight.trans (congrArg (· + u i / 16) ih.2.1), ?_⟩
    rw [mul_comm]
    exact hasp.trans (mul_le_mul_of_nonneg_right ih.2.2
      (zero_le_one.trans (ClosedWord.one_le_aspect (z i))))

/-- The momentum of a photon is continuous in the integrated momenta. -/
private theorem continuous_photonFlow (u : Times) (x : MomentumSample D)
    (U : Finset Photon) (i : Photon) :
    Continuous (fun y : (U → Fin D → ℝ) => photonFlow u x U y i) := by
  have hm : Continuous (scaledMomentum (D := D) (u i)) := by
    unfold scaledMomentum
    fun_prop
  unfold photonFlow
  refine hm.comp ?_
  by_cases hi : i ∈ U
  · simpa only [dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : U) :
      Continuous (fun y : U → Fin D → ℝ => y ⟨i, hi⟩))
  · simpa only [dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : U → Fin D → ℝ => x i))

/-- The product of the aspects of the photon momenta, at the scale `1`. -/
private def aspectProduct (x : MomentumSample D) (U : Finset Photon) (y : U → Fin D → ℝ) : ℝ :=
  ∏ i : Photon, aspect (photonFlow 1 x U y i)

/-- The factors of the given and of the integrated momenta. -/
private theorem aspectProduct_eq (x : MomentumSample D) (U : Finset Photon) (y : U → Fin D → ℝ) :
    aspectProduct x U y =
    (∏ i ∈ Uᶜ, aspect (scaledMomentum 1 (x i))) * ∏ i : U, aspect (scaledMomentum 1 (y i)) := by
  unfold aspectProduct
  rw [← Finset.prod_compl_mul_prod U]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [photonFlow, Finset.mem_compl.mp hi]
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro i _
    simp [photonFlow, i.property]

/-- The momentum of a line with at least one open photon is in the strip, its height does not
depend on the integrated momenta, and its aspect is at most `aspectProduct`. -/
private theorem isInStrip_sum (u : Times) (hu : u ∈ unitScales)
    (x : MomentumSample D) (U s : Finset Photon) (hs : s.Nonempty) :
    let K := fun y : U → Fin D → ℝ => ∑ i ∈ s, photonFlow u x U y i
    let h := ∑ i ∈ s, u i / 16
    0 < h ∧ Continuous K ∧ ∀ y, IsInStrip 1 (K y) ∧ height (K y) = h ∧
      aspect (K y) ≤ aspectProduct x U y := by
  dsimp only
  have hp := mem_orth.mp hu.2
  have hh : 0 < ∑ i ∈ s, u i / 16 := Finset.sum_pos (fun i _ => by positivity [hp i]) hs
  have hmax : (∑ i ∈ s, u i / 16) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) / 16 :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ((hu.1 i).2) (by norm_num)
      _ = (s.card : ℝ) / 16 := by simp [div_eq_mul_inv]
      _ ≤ 1 := by
        have hc : s.card ≤ 4 := Finset.card_le_univ s
        have hc' : (s.card : ℝ) ≤ 4 := by exact_mod_cast hc
        linarith
  refine ⟨hh, continuous_finsetSum _ (fun i _ => continuous_photonFlow u x U i), fun y => ?_⟩
  let z : MomentumSample D := fun i => if hi : i ∈ U then y ⟨i, hi⟩ else x i
  obtain ⟨hstrip, hheight, hasp⟩ := height_sum u hp z s
  change IsInStrip 1 (∑ i ∈ s, scaledMomentum (u i) (z i)) ∧
    height (∑ i ∈ s, scaledMomentum (u i) (z i)) = _ ∧
      aspect (∑ i ∈ s, scaledMomentum (u i) (z i)) ≤ _
  refine ⟨?_, hheight, hasp.trans ?_⟩
  · rcases hstrip with hz | hz
    · rw [hz] at hheight
      exact (hh.ne' (by simpa [height] using hheight.symm)).elim
    · exact ⟨hz.1, hz.2.1.trans hmax, hz.2.2⟩
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ s)
      (fun i _ => zero_le_one.trans (ClosedWord.one_le_aspect (z i)))
      (fun i _ _ => ClosedWord.one_le_aspect (z i))

/-- A continuous function with a polynomial bound in the aspects is integrable with the weights of
the photons. -/
private theorem integrable_density_smul {t u : Times} {x : MomentumSample D} {U : Finset Photon}
    (hp : ∀ i : U, (ScaledPhoton.mk (u i) (t i)).IsAdmissible) {F : (U → Fin D → ℝ) → 𝔄}
    (hF : Continuous F) {C : ℝ} (n : ℕ)
    (hb : ∀ y, ‖F y‖ ≤ C * aspectProduct x U y ^ n) :
    Integrable (fun y => (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) • F y) := by
  let q := ∏ i ∈ Uᶜ, aspect (scaledMomentum 1 (x i))
  have hd : Continuous (fun y : U → Fin D → ℝ => ∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) :=
    continuous_finsetProd _ fun i _ =>
      (integrable_photonDensity_mul_aspect_pow D _ (hp i)).1.comp (continuous_apply i)
  have hm : Integrable (fun y : U → Fin D → ℝ =>
      ∏ i : U, ‖photonDensity ⟨u i, t i⟩ (y i)‖ * aspect (scaledMomentum 1 (y i)) ^ n) := by
    refine Integrable.fintype_prod
      (f := fun (i : U) (z : Fin D → ℝ) =>
        ‖photonDensity ⟨u i, t i⟩ z‖ * aspect (scaledMomentum 1 z) ^ n)
      (μ := fun _ => volume) fun i => ?_
    obtain ⟨_, hscale, hi⟩ := integrable_photonDensity_mul_aspect_pow D _ (hp i)
    simpa only [hscale, mul_assoc] using (hi n).const_mul (u i ^ 2)
  refine (hm.const_mul (C * q ^ n)).mono' (hd.smul hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul, norm_prod]
  calc
    _ ≤ (∏ i : U, ‖photonDensity ⟨u i, t i⟩ (y i)‖) * (C * aspectProduct x U y ^ n) :=
      mul_le_mul_of_nonneg_left (hb y) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [aspectProduct_eq, mul_pow, ← Finset.prod_pow (Finset.univ : Finset U),
        Finset.prod_mul_distrib]
      ring

/-- A line with at least one open photon is continuous in the integrated momenta and has a linear
bound in `aspectProduct`. -/
private theorem norm_line_sum_le [CompleteSpace 𝔄] (T : LineAlgebra D 𝔄) (hT : T.IsRegular)
    (u : Times) (hu : u ∈ unitScales) (x : MomentumSample D) (U s : Finset Photon)
    (hs : s.Nonempty) :
    let L := fun y : U → Fin D → ℝ => T.line (∑ i ∈ s, photonFlow u x U y i)
    ∃ C : ℝ, Continuous L ∧ ∀ y, ‖L y‖ ≤ C * aspectProduct x U y := by
  dsimp only
  obtain ⟨hh, hK, hb⟩ := isInStrip_sum u hu x U s hs
  obtain ⟨C, hC, hline⟩ := (line_bounds _ hT).2.2
  refine ⟨C / (∑ i ∈ s, u i / 16), (line_bounds _ hT).1.comp_continuous hK (fun y => (hb y).1),
    fun y => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hh, ← (hb y).2.1]
  exact (hline _ (hb y).1 0).1.trans (mul_le_mul_of_nonneg_left (hb y).2.2 hC.le)

omit [NormedAlgebra ℂ 𝔄] in
/-- A bound for a product of matrices from the bounds for the factors. -/
private theorem norm_ofFn_reverse_prod_le {n : ℕ} (F : Fin n → 𝔄) (c : Fin n → ℝ) (p : Fin n → ℕ)
    (W : ℝ) (hb : ∀ e, ‖F e‖ ≤ c e * W ^ p e) :
    ‖(List.ofFn F).reverse.prod‖ ≤ ((∏ e, c e) * ‖(1 : 𝔄)‖) * W ^ (∑ e, p e) := by
  have hn := List.norm_prod_le' (l := (List.ofFn F).reverse ++ [1]) (by simp)
  calc
    _ ≤ (∏ e, ‖F e‖) * ‖(1 : 𝔄)‖ := by
      simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        List.map_append, List.map_cons, List.map_nil, List.map_reverse, List.prod_reverse,
        List.map_ofFn, List.prod_ofFn, Function.comp_apply] using hn
    _ ≤ (∏ e, c e * W ^ p e) * ‖(1 : 𝔄)‖ :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun e _ => norm_nonneg (F e)) (fun e _ => hb e)) (norm_nonneg _)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_right_comm]

/-- The open photons behind the point `e`. -/
private def openPhotons (w : List Photon) (e : Fin w.length) : Finset Photon :=
  Finset.univ.filter fun i => (w.take (e.val + 1)).count i = 1

/-- In a half word there is an open photon behind each point. -/
private theorem openPhotons_nonempty {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U)
    (e : Fin (List.ofFn f).length) : (openPhotons (List.ofFn f) e).Nonempty := by
  have hprefix := (Finset.mem_filter.mp hf).2.2.2.2
  obtain ⟨i, _, hi⟩ := hprefix (e.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt e.isLt)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- The integrand of `halfWordIntegral`, with the sets of open photons. -/
private def halfWordIntegrand (T : LineAlgebra D 𝔄) (t u : Times) (x : MomentumSample D)
    (v : Photon → 𝔄)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) (y : U → Fin D → ℝ) : 𝔄 :=
  (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) • ∑ r : U → Fin D,
    (List.ofFn fun e : Fin w.length =>
      let K := ∑ i ∈ openPhotons w e, photonFlow u x U y i
      let G := if h : w.get e ∈ U then T.gamma (r ⟨_, h⟩) else v (w.get e)
      T.line K ^ ((a e).val + 1) * G).reverse.prod

/-- `halfWordIntegral` is the integral of `halfWordIntegrand`. -/
private theorem halfWordIntegral_eq_integral (T : LineAlgebra D 𝔄) (t u : Times)
    (x : MomentumSample D) (v : Photon → 𝔄)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) :
    halfWordIntegral T t u x v U w a = ∫ y, halfWordIntegrand T t u x v U w a y := by
  simp only [halfWordIntegral, halfWordIntegrand, openPhotons, Finset.sum_filter, photonFlow]

/-- The integrand of a half word is integrable. -/
private theorem integrable_halfWordIntegrand [CompleteSpace 𝔄] (T : LineAlgebra D 𝔄)
    (hT : T.IsRegular)
    (t u : Times) (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D)
    (v : Photon → 𝔄)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5)
    (hs : ∀ e, (openPhotons w e).Nonempty) : Integrable (halfWordIntegrand T t u x v U w a) := by
  let K (e : Fin w.length) (y : U → Fin D → ℝ) := ∑ i ∈ openPhotons w e, photonFlow u x U y i
  let p (e : Fin w.length) := (a e).val + 1
  have hL (e : Fin w.length) : ∃ C : ℝ, Continuous (fun y => T.line (K e y)) ∧
      ∀ y, ‖T.line (K e y)‖ ≤ C * aspectProduct x U y :=
    norm_line_sum_le T hT u hu x U _ (hs e)
  choose c hc hb using hL
  have hp (i : U) : (ScaledPhoton.mk (u i) (t i)).IsAdmissible :=
    ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩
  change Integrable (fun y => halfWordIntegrand T t u x v U w a y)
  simp only [halfWordIntegrand, Finset.smul_sum]
  refine integrable_finsetSum _ (fun r _ => ?_)
  let G (e : Fin w.length) := if h : w.get e ∈ U then T.gamma (r ⟨_, h⟩) else v (w.get e)
  let F (e : Fin w.length) (y : U → Fin D → ℝ) := T.line (K e y) ^ p e * G e
  have hF (e : Fin w.length) : Continuous (F e) := ((hc e).pow (p e)).mul continuous_const
  have hprod : Continuous (fun y => (List.ofFn fun e => F e y).reverse.prod) := by
    simpa only [List.map_reverse, ← List.ofFn_eq_map] using
      (continuous_list_prod (List.finRange w.length).reverse fun e _ => hF e)
  have hbound (e : Fin w.length) (y : U → Fin D → ℝ) :
      ‖F e y‖ ≤ (c e ^ p e * ‖G e‖) * aspectProduct x U y ^ p e := by
    calc
      _ ≤ ‖T.line (K e y)‖ ^ p e * ‖G e‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' _ (show 0 < p e from Nat.succ_pos _))
          (norm_nonneg _))
      _ ≤ (c e * aspectProduct x U y) ^ p e * ‖G e‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb e y) _) (norm_nonneg _)
      _ = _ := by rw [mul_pow, mul_right_comm]
  exact integrable_density_smul hp hprod _ (fun y =>
    norm_ofFn_reverse_prod_le (fun e => F e y) (fun e => c e ^ p e * ‖G e‖)
      p _ (fun e => hbound e y))

/-- The first component of the integrand in dual numbers is the integrand for the matrices. -/
private theorem fst_halfWordIntegrand (R : GammaRep D 𝔄) (j : Fin D) (t u : Times)
    (x : MomentumSample D)
    (v : Photon → 𝔄) (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5)
    (y : U → Fin D → ℝ) :
    (halfWordIntegrand (R.dualLines j) t u x (fun i => .inl (v i)) U w a y).fst =
      halfWordIntegrand R.lines t u x v U w a y := by
  let P : Dual 𝔄 →ₐ[ℂ] 𝔄 := TrivSqZeroExt.fstHom ℂ 𝔄 𝔄
  have hS (K : Momentum D) : P ((R.dualLines j).line K) = R.lines.line K := by
    change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : Dual 𝔄).fst = _
    simp
  simp only [halfWordIntegrand, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_sum]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  change P _ = _
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  refine congrArg (fun F : Fin w.length → 𝔄 => (List.ofFn F).reverse.prod) ?_
  funext e
  simp only [Function.comp_apply, map_mul, map_pow, hS]
  split <;> rfl

/-- The first component of a half word in dual numbers is the half word for the matrices. -/
private theorem fst_halfWordIntegral [CompleteSpace 𝔄]
    (R : GammaRep D 𝔄) (j : Fin D) (hT : (R.dualLines j).IsRegular) (t u : Times)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (v : Photon → 𝔄)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5)
    (hs : ∀ e, (openPhotons w e).Nonempty) :
    (halfWordIntegral (R.dualLines j) t u x (fun i => .inl (v i)) U w a).fst =
      halfWordIntegral R.lines t u x v U w a := by
  let P : Dual 𝔄 →L[ℂ] 𝔄 :=
    ⟨(TrivSqZeroExt.fstHom ℂ 𝔄 𝔄).toLinearMap, TrivSqZeroExt.continuous_fst⟩
  have hi := integrable_halfWordIntegrand (R.dualLines j) hT t u ht hu x (fun i => .inl (v i))
    U w a hs
  simp only [halfWordIntegral_eq_integral]
  change P _ = _
  exact (P.integral_comp_comm hi).symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun y =>
      fst_halfWordIntegrand R j t u x v U w a y))

end

section

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- **The first component of a side in dual numbers is the side for the matrices.** -/
theorem GammaRep.fst_halfSeries_dual (hD : Even D) (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (t : Times) (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales) (x : MomentumSample D)
    (Z B : Finset Photon) (v : Photon → 𝔄) :
    (halfSeries (R.dualLines j) t u x Z B fun i => .inl (v i)).fst =
      halfSeries R.lines t u x Z B v := by
  let _ : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have hT : (R.dualLines j).IsRegular := (isRegular_lines hD R).2 j hj
  by_cases hZ : Z = ∅
  · by_cases hB : B = ∅ <;> simp [halfSeries, hZ, hB]
  · simp only [halfSeries, ite_eq_right hZ, TrivSqZeroExt.fst_sum]
    refine Finset.sum_congr rfl (fun U _ => Finset.sum_congr rfl (fun f hf =>
      Finset.sum_congr rfl (fun a _ => ?_)))
    split
    · rw [TrivSqZeroExt.fst_smul, fst_halfWordIntegral R j hT t u ht hu x v U
          (List.ofFn f) a (openPhotons_nonempty hf)]
    · rfl

end

end

end QED.FourLoop.GroupV.SoftLimit
