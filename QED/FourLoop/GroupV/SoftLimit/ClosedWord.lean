/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Strip
public import QED.FourLoop.GroupV.WordMomenta

/-!
# Closed words at zero external momentum

The integral of a closed word at zero external momentum as an integral over the momenta at the
scale `1`, and its convergence.

* `contractedWord` is the matrix of a closed word, summed over the indices of the photons, and
  `closedWordIntegral_eq_integral` writes `LineAlgebra.closedWordIntegral` in terms of it.
* A line with at least one open photon is continuous in the momenta and has a polynomial bound in
  the aspects (`hasPolynomialGrowth_line`), and so has a closed word. Hence it is integrable with
  the weights of the photons (`integrable_closedWord`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit.ClosedWord

noncomputable section

open LineAlgebra GammaRep

section Momentum

variable {D : ℕ} [NeZero D] {U : Finset Photon}

/-- The integrated real momenta of the photons of `U`. -/
abbrev RealMomenta (U : Finset Photon) (D : ℕ) := U → Fin D → ℝ

/-- The complex momenta of the photons of `U`. -/
abbrev ComplexMomenta (U : Finset Photon) (D : ℕ) := U → Momentum D

/-- The momenta of the photons at the scale `1`. -/
def unitMomenta (y : RealMomenta U D) : ComplexMomenta U D :=
    fun i => scaledMomentum 1 (y i)

/-- The product of the weights of the photons. -/
def gaussianWeight (t u : Times) (y : RealMomenta U D) : ℂ :=
  ∏ i : U, photonDensity ⟨u i, t i⟩ (y i)

/-- The product of the aspects of the photon momenta, at the scale `1`. -/
def aspectProduct (y : RealMomenta U D) : ℝ :=
  ∏ i : U, aspect (unitMomenta y i)

/-- The aspect of a photon with the scale `1` is at least one. -/
theorem one_le_aspect (x : Fin D → ℝ) :
    1 ≤ aspect (scaledMomentum 1 x) := by
  have hh := (height_add_scaledMomentum D 1 x zero_lt_one).2.1.1
  exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hh.le)

/-- A product of aspects is at least one. -/
private theorem one_le_aspectProduct (y : RealMomenta U D) :
    1 ≤ aspectProduct y :=
  Finset.one_le_prod₀ fun i _ => one_le_aspect (y i)

/-- The momentum of a photon depends continuously on the integrated momenta. -/
private theorem continuous_unitMomenta (i : U) :
    Continuous (fun y : RealMomenta U D => unitMomenta y i) := by
  apply continuous_pi
  intro k
  simp only [unitMomenta, scaledMomentum, Complex.ofReal_one, one_mul]
  have hc : Continuous (fun y : RealMomenta U D => ((y i k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_apply i))
  exact hc.fun_add continuous_const

/-- The photons of `U` that are in `s`. -/
def openPhotons (U : Finset Photon) (s : Finset Photon) : Finset U :=
  Finset.univ.filter (fun i => (i : Photon) ∈ s)

/-- The sum of the momenta of the photons in `s`, at the scales `u`. -/
def momentumSum (u : Times) (s : Finset U) : ComplexMomenta U D →ₗ[ℂ] Momentum D where
  toFun z := ∑ i ∈ s, (u i : ℂ) • z i
  map_add' z w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, smul_comm ((u _ : ℝ) : ℂ) a]

omit [NeZero D] in
/-- The formula for `momentumSum`. -/
theorem momentumSum_apply (u : Times) (s : Finset U) (z : ComplexMomenta U D) :
    momentumSum u s z = ∑ i ∈ s, (u i : ℂ) • z i := rfl

/-- `momentumSum` in terms of the scaled momenta of the photons. -/
private theorem momentumSum_unitMomenta (u : Times) (s : Finset U) (y : RealMomenta U D) :
    momentumSum u s (unitMomenta y) = ∑ i ∈ s, scaledMomentum (u i) (y i) := by
  simp only [momentumSum_apply, unitMomenta]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext k
  simp [scaledMomentum]

/-- Each line of a closed word has an open photon. -/
theorem openPhotons_nonempty {U : Finset Photon} {v : List (Point 4)}
    (hv : IsClosedWord U v)
    {e : ℕ} (he : e < lineCount v) :
    (openPhotons U (photonsOver v e)).Nonempty := by
  obtain ⟨i, hi⟩ := hv.2.2.2.2 e he
  exact ⟨⟨i, photonsOver_subset hv.1 e hi⟩, by simp [openPhotons, hi]⟩

/-- The momentum of a line in `closedWordIntegral` is a `momentumSum`. -/
theorem sum_scaledMomentum_eq (u : Times) (s : Finset Photon) (y : RealMomenta U D) :
    (∑ i ∈ s, if h : i ∈ U then scaledMomentum (u i) (y ⟨i,h⟩) else 0) =
      momentumSum u (openPhotons U s) (unitMomenta y) := by
  rw [momentumSum_unitMomenta]
  let f (i : Photon) : Momentum D := if h : i ∈ U then scaledMomentum (u i) (y ⟨i,h⟩) else 0
  change (∑ i ∈ s, f i) = _
  have h₁ : (∑ i ∈ s, f i) = ∑ i ∈ s ∩ U, f i := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hn
    have hni : i ∉ U := fun h => hn (Finset.mem_inter.mpr ⟨hi,h⟩)
    simp [f, hni]
  have h₂ : (∑ i ∈ s ∩ U, f i) = ∑ i ∈ U, if i ∈ s then f i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [and_comm]
  have hs := Finset.sum_subtype (F := (inferInstance : Fintype U)) U
    (fun _ => Iff.rfl) (fun i => if i ∈ s then f i else 0)
  rw [h₁, h₂, hs]
  simp [openPhotons, Finset.sum_filter, f]

/-- The momentum of a line depends continuously on the integrated momenta. -/
theorem continuous_momentumSum (u : Times) (s : Finset U) :
    Continuous (fun y : RealMomenta U D => momentumSum u s (unitMomenta y)) := by
  simp only [momentumSum_apply]
  apply continuous_finsetSum
  intro i _
  exact (continuous_const (y := (u i : ℂ))).smul (continuous_unitMomenta (D := D) i)

/-- The height of a sum of photon momenta is the sum of the heights, and its aspect is at most the
product of the aspects. -/
private theorem height_momentumSum (u : Times)
    (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) (s : Finset U) (y : RealMomenta U D) :
    let K := momentumSum u s (unitMomenta y)
    let H := ∑ i ∈ s, u i / 16
    height K = H ∧ (s.Nonempty → IsInStrip H K) ∧
      ‖K‖ / height K + 1 ≤ ∏ i ∈ s, aspect (unitMomenta y i) := by
  simp only [momentumSum_unitMomenta]
  induction s using Finset.induction_on with
  | empty =>
    simp [height, aspect]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    rcases ih with ⟨hht, hStrip, hAsp⟩
    let K : Momentum D := ∑ l ∈ s, scaledMomentum (u l) (y l)
    let H : ℝ := ∑ l ∈ s, u l / 16
    have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => div_nonneg (hu l).1.le (by norm_num)
    have hS : IsInStripOrZero H K := by
      by_cases hn : s.Nonempty
      · exact Or.inr (hStrip hn)
      · exact Or.inl (by simp [Finset.not_nonempty_iff_eq_empty.mp hn, K])
    obtain ⟨_, _, _, h₂⟩ := height_add_scaledMomentum D (u i) (y i) (hu i).1
    obtain ⟨_, _, hs, hh, ha⟩ := h₂ H K hH hS
    refine ⟨?_, ?_, ?_⟩
    · rw [add_comm, hh, hht, add_comm]
    · intro _
      simpa only [add_comm] using hs
    · rw [add_comm (scaledMomentum (u i) (y i)), add_comm (‖_‖ / _), ← aspect]
      calc
        aspect (K + scaledMomentum (u i) (y i)) ≤ aspect K * aspect (unitMomenta y i) := ha
        _ ≤ (∏ l ∈ s, aspect (unitMomenta y l)) * aspect (unitMomenta y i) :=
          mul_le_mul_of_nonneg_right (by simpa [aspect, add_comm] using hAsp)
            (zero_le_one.trans (one_le_aspect (y i)))
        _ = _ := mul_comm _ _

/-- The momentum of a line with at least one open photon is in the strip. -/
theorem isInStrip_momentumSum (u : Times)
    (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) {s : Finset U} (hs : s.Nonempty)
    (y : RealMomenta U D) : IsInStrip 1 (momentumSum u s (unitMomenta y)) := by
  have hcard : s.card ≤ 4 :=
    (Finset.card_le_univ s).trans (by
      simpa using (Fintype.card_le_of_injective (fun i : U => (i : Photon)) Subtype.val_injective))
  have hH : (∑ i ∈ s, u i / 16) ≤ 1 := calc
    _ ≤ ∑ _i ∈ s, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [(hu i).2]
    _ = (s.card : ℝ) / 16 := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ 1 := by
      have h : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
      linarith
  obtain ⟨hp, hh, him⟩ := (height_momentumSum u hu s y).2.1 hs
  exact ⟨hp, hh.trans hH, him⟩

/-- The momentum of the line behind the point `e` of a word. -/
def gapSum (u : Times) (v : List (Point 4)) (e : ℕ) (y : RealMomenta U D) : Momentum D :=
  momentumSum u (openPhotons U (photonsOver v e)) (unitMomenta y)

end Momentum

section Evaluation

variable {D : ℕ}

/-- An ordered product of coefficients, each followed by the matrix of the photon with the given
label, if there is a label. -/
def labelledProduct {α ι B : Type} [Monoid B]
    (l : List α) (c : α → B) (tag : α → Option ι)
    (g : ι → Fin D → B) (r : ι → Fin D) : B :=
  (l.map fun a => c a * (tag a).elim 1 (fun i => g i (r i))).prod

/-- The photon of `U` at a point of a word, if there is one. -/
def photonLabel (U : Finset Photon) : Point 4 → Option U
  | .photon i => if h : i ∈ U then some ⟨i,h⟩ else none
  | _ => none

/-- The factor of a point without the gamma matrix of a photon: `W` at the external vertex, and zero
for a photon that is not in `U`. -/
def pointFactor {B : Type} [Zero B] [One B] (U : Finset Photon) (W : B) : Point 4 → B
  | .photon i => if i ∈ U then 1 else 0
  | .external => W
  | _ => 1

/-- The line behind the point `k`, if there is one, times the matrix at the point without the
photon. -/
def lineMulPoint {B : Type} [Mul B] [Zero B] [One B] (U : Finset Photon)
    (v : List (Point 4))
    (L : ℕ → B) (W : B) (k : Fin v.length) : B :=
  (if k.val < lineCount v then L k.val else 1) * pointFactor U W (v.get k)

/-- The points of a word in the order of the matrix product. -/
def pointOrder (v : List (Point 4)) : List (Fin v.length) := (List.ofFn id).reverse

/-- The matrix of a closed word, summed over the indices of the photons. -/
def contractedWord {B : Type} [Semiring B] (U : Finset Photon) (v : List (Point 4))
    (L : ℕ → B) (W : B) (g : U → Fin D → B) : B :=
  ∑ r, labelledProduct (pointOrder v) (lineMulPoint U v L W)
    (photonLabel U ∘ v.get) g r

/-- `contractedWord` is the sum of the word matrices. -/
theorem contractedWord_eq_sum_wordMatrix {B : Type} [NormedRing B]
    [NormedAlgebra ℂ B] (U : Finset Photon) (v : List (Point 4))
    (L : ℕ → B) (W : B) (g : Fin D → B) :
    contractedWord U v L W (fun _ => g) =
      ∑ r : U → Fin D, wordMatrix v L (fun p => match p with
        | .photon i => if h : i ∈ U then g (r ⟨i,h⟩) else 0
        | .external => W
        | _ => 1) := by
  apply Finset.sum_congr rfl
  intro r _
  simp only [labelledProduct, pointOrder, wordMatrix, List.map_reverse, List.map_ofFn,
    Function.comp_id, lineMulPoint]
  congr 3
  funext k
  rw [mul_assoc]
  congr 1
  change pointFactor U W (v.get k) * (photonLabel U (v.get k)).elim 1 _ = _
  cases h : v.get k with
  | photon i => by_cases hi : i ∈ U <;> simp [pointFactor, photonLabel, hi]
  | external => simp [pointFactor, photonLabel]
  | unit => simp [pointFactor, photonLabel]
  | transfer => simp [pointFactor, photonLabel]

end Evaluation

section Growth

variable {D : ℕ} [NeZero D] {U : Finset Photon}

/-- A continuous function of the momenta with a polynomial bound in the aspects. -/
def HasPolynomialGrowth {B : Type} [NormedAddCommGroup B] (f : RealMomenta U D → B) :
    Prop :=
  Continuous f ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C * aspectProduct y ^ N

/-- A constant function has polynomial growth. -/
theorem hasPolynomialGrowth_const {B : Type} [NormedAddCommGroup B] (c : B) :
    HasPolynomialGrowth (fun _ : RealMomenta U D => c) :=
  ⟨continuous_const, ‖c‖, 0, norm_nonneg _, by simp⟩

/-- Polynomial growth is kept by sums. -/
theorem HasPolynomialGrowth.add {B : Type} [NormedAddCommGroup B]
    {f g : RealMomenta U D → B} (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth (fun y => f y + g y) := by
  obtain ⟨hfc, C, M, hC, hf⟩ := hf
  obtain ⟨hgc, C', N, hC', hg⟩ := hg
  refine ⟨hfc.fun_add hgc, C+C', M+N, add_nonneg hC hC', fun y => ?_⟩
  have hP := one_le_aspectProduct y
  calc
    ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * aspectProduct y ^ M + C' * aspectProduct y ^ N := add_le_add (hf y) (hg y)
    _ ≤ C * aspectProduct y ^ (M+N) + C' * aspectProduct y ^ (M+N) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by omega)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by omega)) hC')
    _ = _ := (add_mul _ _ _).symm

/-- Polynomial growth is kept by the change of the sign. -/
theorem HasPolynomialGrowth.neg {B : Type} [NormedAddCommGroup B]
    {f : RealMomenta U D → B} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun y => -f y) := by
  obtain ⟨hc, C, N, hC, hb⟩ := hf
  exact ⟨hc.fun_neg, C, N, hC, fun y => by simpa using hb y⟩

/-- Polynomial growth is kept by finite sums. -/
private theorem HasPolynomialGrowth.sum {ι B : Type} [NormedAddCommGroup B]
    (s : Finset ι) {f : ι → RealMomenta U D → B}
    (hf : ∀ i ∈ s, HasPolynomialGrowth (f i)) :
    HasPolynomialGrowth (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasPolynomialGrowth_const (D := D) (U := U) (0 : B)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using HasPolynomialGrowth.add
      (hf i (Finset.mem_insert_self _ _))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

/-- Polynomial growth is kept by continuous products of two factors. -/
private theorem HasPolynomialGrowth.binary {B C E : Type}
    [NormedAddCommGroup B] [NormedAddCommGroup C] [NormedAddCommGroup E]
    (op : B → C → E) (hc : Continuous (fun z : B × C => op z.1 z.2))
    (hn : ∀ x y, ‖op x y‖ ≤ ‖x‖ * ‖y‖)
    {f : RealMomenta U D → B} {g : RealMomenta U D → C}
    (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth (fun y => op (f y) (g y)) := by
  obtain ⟨hfc, c, m, hcp, hf⟩ := hf
  obtain ⟨hgc, c', n, hc'p, hg⟩ := hg
  refine ⟨hc.comp (hfc.prodMk hgc), c*c', m+n, mul_nonneg hcp hc'p, fun y => ?_⟩
  have hP : 0 ≤ aspectProduct y := zero_le_one.trans (one_le_aspectProduct y)
  calc
    ‖op (f y) (g y)‖ ≤ ‖f y‖ * ‖g y‖ := hn _ _
    _ ≤ (c * aspectProduct y ^ m) * (c' * aspectProduct y ^ n) :=
      mul_le_mul (hf y) (hg y) (norm_nonneg _) (mul_nonneg hcp (pow_nonneg hP _))
    _ = _ := by rw [pow_add]; ring

/-- Polynomial growth is kept by products. -/
theorem HasPolynomialGrowth.mul {B : Type} [NormedRing B]
    {f g : RealMomenta U D → B} (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth (fun y => f y * g y) :=
  HasPolynomialGrowth.binary (· * ·) continuous_mul norm_mul_le hf hg

/-- Polynomial growth is kept by products with scalar functions. -/
theorem HasPolynomialGrowth.smul {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f : RealMomenta U D → ℂ} {g : RealMomenta U D → B}
    (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth (fun y => f y • g y) :=
  HasPolynomialGrowth.binary (· • ·) continuous_smul norm_smul_le hf hg

/-- Polynomial growth is kept by continuous linear maps. -/
theorem HasPolynomialGrowth.clm {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] (L : B →L[ℂ] C)
    {f : RealMomenta U D → B} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun y => L (f y)) := by
  obtain ⟨hc, c, n, hcp, hb⟩ := hf
  refine ⟨L.continuous.comp hc, ‖L‖ * c, n, mul_nonneg (norm_nonneg _) hcp, fun y => ?_⟩
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))

/-- The product of the aspects of some photons is at most the product for all photons. -/
private theorem prod_aspect_le_aspectProduct (s : Finset U) (y : RealMomenta U D) :
    (∏ i ∈ s, aspect (unitMomenta y i)) ≤ aspectProduct y :=
  Finset.prod_mono_set_of_one_le₀ (fun i => one_le_aspect (y i)) (Finset.subset_univ s)

/-- The components of the photon momenta have polynomial growth. -/
theorem hasPolynomialGrowth_unitMomenta (i : U) (μ : Fin D) :
    HasPolynomialGrowth (fun y : RealMomenta U D => unitMomenta y i μ) := by
  refine ⟨(continuous_apply μ).comp (continuous_unitMomenta i), 1, 1, zero_le_one, fun y => ?_⟩
  simp only [one_mul, pow_one]
  have hc : ‖unitMomenta y i‖ ≤ aspect (unitMomenta y i) := by
    change ‖scaledMomentum 1 (y i)‖ ≤ aspect (scaledMomentum 1 (y i))
    rw [aspect, (height_add_scaledMomentum D 1 (y i) zero_lt_one).1]
    linarith [norm_nonneg (scaledMomentum (D := D) 1 (y i))]
  exact (norm_le_pi_norm _ μ).trans (hc.trans
    (by simpa using prod_aspect_le_aspectProduct {i} y))

/-- A line with at least one open photon has polynomial growth. -/
theorem hasPolynomialGrowth_line {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    (T : LineAlgebra D 𝔄) (h₂ : T.IsRegular)
    (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) {s : Finset U} (hs : s.Nonempty) :
    HasPolynomialGrowth
    (fun y : RealMomenta U D => T.line (momentumSum u s (unitMomenta y))) := by
  let H := ∑ i ∈ s, u i / 16
  have hH : 0 < H := Finset.sum_pos (fun i _ => div_pos (hu i).1 (by norm_num)) hs
  obtain ⟨C, hC, hbound⟩ := (line_bounds _ h₂).2.2
  have hk (y : RealMomenta U D) : IsInStrip 1 (momentumSum u s (unitMomenta y)) :=
    isInStrip_momentumSum u hu hs y
  refine ⟨(line_bounds _ h₂).1.comp_continuous (continuous_momentumSum u s) hk, C / H, 1,
    div_nonneg hC.le hH.le, fun y => ?_⟩
  let K := momentumSum u s (unitMomenta y)
  obtain ⟨hht, _, ha⟩ := height_momentumSum u hu s y
  have hasp : aspect K ≤ aspectProduct y :=
    (by simpa [K, aspect, add_comm] using ha :
      aspect K ≤ ∏ i ∈ s, aspect (unitMomenta y i)).trans (prod_aspect_le_aspectProduct s y)
  have h := (hbound K (hk y) 0).1
  calc
    ‖T.line K‖ ≤ C * aspect K / H := (le_div_iff₀ hH).2 (by simpa [K, H, hht] using h)
    _ ≤ C * aspectProduct y / H := by gcongr
    _ = _ := by rw [pow_one]; ring

/-- A closed word has polynomial growth if its lines have it. -/
theorem hasPolynomialGrowth_contractedWord {B : Type} [NormedRing B]
    (v : List (Point 4)) (L : ℕ → RealMomenta U D → B) (W : B) (g : U → Fin D → B)
    (hL : ∀ e < lineCount v, HasPolynomialGrowth (L e)) :
    HasPolynomialGrowth (fun y => contractedWord U v (fun e => L e y) W g) := by
  unfold contractedWord
  apply HasPolynomialGrowth.sum
  intro r _
  have hc (k : Fin v.length) : HasPolynomialGrowth
      (fun y => lineMulPoint U v (fun e => L e y) W k) := by
    unfold lineMulPoint
    apply HasPolynomialGrowth.mul _ (hasPolynomialGrowth_const _)
    by_cases hk : k.val < lineCount v
    · simpa [hk] using hL k.val hk
    · simpa [hk] using hasPolynomialGrowth_const (D := D) (U := U) (1 : B)
  unfold labelledProduct
  generalize pointOrder v = l
  induction l with
  | nil => simpa using hasPolynomialGrowth_const (D := D) (U := U) (1 : B)
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact HasPolynomialGrowth.mul (HasPolynomialGrowth.mul (hc k) (hasPolynomialGrowth_const _)) ih

/-- A function with polynomial growth is integrable with the weights of the photons. -/
theorem integrable_gaussianWeight_smul {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (t u : Times) (hok : ∀ i : Photon, (ScaledPhoton.mk (u i) (t i)).IsAdmissible)
    {f : RealMomenta U D → B} (hf : HasPolynomialGrowth f) :
    Integrable (fun y => gaussianWeight t u y • f y) := by
  obtain ⟨hcf, C, N, _, hbf⟩ := hf
  have hw : Continuous (gaussianWeight (D := D) (U := U) t u) :=
    continuous_finsetProd _ fun i _ =>
      (integrable_photonDensity_mul_aspect_pow D _ (hok i)).1.comp (continuous_apply i)
  have h_i (i : U) : Integrable (fun x : Fin D → ℝ =>
      ‖photonDensity ⟨u i, t i⟩ x‖ * aspect (scaledMomentum 1 x) ^ N) := by
    simpa only [(integrable_photonDensity_mul_aspect_pow D _ (hok i)).2.1, mul_assoc] using
      ((integrable_photonDensity_mul_aspect_pow D _ (hok i)).2.2 N).const_mul (u i ^ 2)
  refine ((Integrable.fintype_prod h_i).const_mul C).mono' (hw.smul hcf).aestronglyMeasurable ?_
  filter_upwards with y
  simp only [gaussianWeight, norm_smul, norm_prod, Finset.prod_mul_distrib, Finset.prod_pow]
  calc
    _ ≤ (∏ i : U, ‖photonDensity ⟨u i, t i⟩ (y i)‖) *
      (C * (∏ i : U, aspect (unitMomenta y i)) ^ N) :=
      mul_le_mul_of_nonneg_left (hbf y) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp only [unitMomenta]; ring

end Growth

section Integral

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] {U : Finset Photon}

/-- `closedWordIntegral` at zero external momentum as an integral of `contractedWord`. -/
theorem closedWordIntegral_eq_integral (T : LineAlgebra D 𝔄) (t u : Times)
    (v : List (Point 4)) (W : 𝔄) :
    closedWordIntegral T t u U 0 v W =
      ∫ y : RealMomenta U D, gaussianWeight t u y • contractedWord U v
        (fun e => T.line (gapSum u v e y)) W (fun _ => T.gamma) := by
  unfold closedWordIntegral
  congr 1
  funext y
  rw [contractedWord_eq_sum_wordMatrix]
  simp_rw [zero_add, sum_scaledMomentum_eq]
  rfl

/-- The matrix of a closed word is integrable with the weights of the photons. -/
theorem integrable_closedWord (T : LineAlgebra D 𝔄) (hT : T.IsRegular) (t u : Times)
    (hok : ∀ i : Photon, (ScaledPhoton.mk (u i) (t i)).IsAdmissible) {v : List (Point 4)}
    (hv : IsClosedWord U v) (W : 𝔄) :
    Integrable (fun y : RealMomenta U D => gaussianWeight t u y • contractedWord U v
      (fun e => T.line (gapSum u v e y)) W (fun _ => T.gamma)) :=
  integrable_gaussianWeight_smul t u hok (hasPolynomialGrowth_contractedWord v _ W _ fun _ he =>
    hasPolynomialGrowth_line T hT u (fun i => ⟨(hok i).1, (hok i).2.1⟩)
      (openPhotons_nonempty hv he))

end Integral

end

end QED.FourLoop.GroupV.SoftLimit.ClosedWord
