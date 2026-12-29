/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.LoopTrace
public import QED.FourLoop.GroupV.WordHost
public import QED.FourLoop.GroupV.WordPlacement

/-!
# One word on its host

A word lives on a host if each of its lines is an electron line of the host and the powers of the
host count the lines with the same momentum (`LivesOn`). Then the integral of the host with the
trace of the word as numerator, at fixed photon parameters, is the integral of the word
(`LivesOn.projected_loopTrace`). The lengths of lines with the same momentum enter only through
their sum (`integral_grouped_lengths`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.DimReg.ThreeLoop
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace (Letter Factor)
open QED.FourLoop.ProperTime (dimBand)
open scoped Classical ENNReal Nat

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The length measure on the positive numbers. -/
def positiveVolume : Measure ℝ := volume.restrict (Ioi 0)

/-- The density `x ^ k / k!`. -/
def lineDensity (k : ℕ) (x : ℝ) : ℝ := x ^ k / (k.factorial : ℝ)

/-- The distribution of a sum of `k + 1` positive lengths. -/
private def sumVolume (k : ℕ) : Measure ℝ :=
  positiveVolume.withDensity fun x => ENNReal.ofReal (lineDensity k x)

/-- The measure on the positive numbers is sigma-finite. -/
instance : SigmaFinite positiveVolume := by
  unfold positiveVolume
  infer_instance

private instance (k : ℕ) : SigmaFinite (sumVolume k) := by
  unfold sumVolume
  infer_instance

/-- The density for one more length is the integral of the previous density. -/
private theorem lintegral_lineDensity (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫⁻ x in Ioo 0 u, ENNReal.ofReal (lineDensity k x) =
      ENNReal.ofReal (lineDensity (k + 1) u) := by
  have hi : IntervalIntegrable (lineDensity k) volume 0 u := by
    apply Continuous.intervalIntegrable
    unfold lineDensity
    fun_prop
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hu.le).mp hi)]
  · congr 1
    rw [← intervalIntegral.integral_of_le hu.le]
    simp only [lineDensity, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [div_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (pow_nonneg hx.1.le _) (by positivity)

/-- Adding a positive Lebesgue variable integrates the previous sum density. -/
private theorem map_add_sumVolume (k : ℕ) :
    (positiveVolume.prod (sumVolume k)).map (fun p : ℝ × ℝ => p.2 + p.1) = sumVolume (k + 1) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let D := fun x => ENNReal.ofReal (lineDensity k x)
  have hD : Measurable D := by unfold D lineDensity; fun_prop
  have hnext : Measurable (fun x => ENNReal.ofReal (lineDensity (k + 1) x)) := by
    unfold lineDensity
    fun_prop
  rw [lintegral_map hF (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  change (∫⁻ x, (∫⁻ y, F (x + y) ∂positiveVolume) ∂positiveVolume.withDensity D) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD (by fun_prop), sumVolume,
    lintegral_withDensity_eq_lintegral_mul _ hnext hF]
  have htranslate (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      (∫⁻ y, F (x + y) ∂positiveVolume) =
        ∫⁻ u, (Ioi x).indicator F u ∂positiveVolume := by
    have hpre : (x + ·) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext y; simp
    have ht := (measurePreserving_add_left (volume : Measure ℝ) x).setLIntegral_comp_preimage
      (s := Ioi x) measurableSet_Ioi hF
    rw [hpre] at ht
    rw [lintegral_indicator measurableSet_Ioi]
    have hx' : 0 < x := hx
    simpa [positiveVolume, Measure.restrict_restrict measurableSet_Ioi, max_eq_left hx'.le] using ht
  calc
    _ = ∫⁻ x, D x * (∫⁻ u, (Ioi x).indicator F u ∂positiveVolume) ∂positiveVolume := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [Pi.mul_apply]
      rw [htranslate x hx]
    _ = ∫⁻ x, ∫⁻ u, (if x < u then D x * F u else 0) ∂positiveVolume ∂positiveVolume := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul _ (hF.indicator measurableSet_Ioi)]
      apply lintegral_congr
      intro u
      by_cases h : x < u <;> simp [h]
    _ = ∫⁻ u, ∫⁻ x, (if x < u then D x * F u else 0) ∂positiveVolume ∂positiveVolume := by
      apply lintegral_lintegral_swap
      exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((hD.comp measurable_fst).mul (hF.comp measurable_snd)) measurable_const).aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [Pi.mul_apply]
      have hcut : (fun x => if x < u then D x * F u else 0) =
          (Iio u).indicator (fun x => D x * F u) := by
        ext x; rfl
      rw [hcut, lintegral_indicator measurableSet_Iio, positiveVolume,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, lintegral_mul_const _ hD,
        lintegral_lineDensity k hu]

private theorem measurable_total {ι : Type*} [Fintype ι] :
    Measurable (fun x : ι → ℝ => ∑ i, x i) := by
  fun_prop

/-- The sum of `k + 1` positive length coordinates has density `u^k / k!`. -/
private theorem map_total_fin (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 1) => positiveVolume).map (fun x => ∑ i, x i) =
      sumVolume k := by
  induction k with
  | zero =>
    rw [sumVolume]
    simp only [lineDensity, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    have hm : (fun x : Fin (0 + 1) → ℝ => ∑ i, x i) =
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
      funext x
      rw [Fin.sum_univ_one]
      congr 1
    rw [hm, show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    exact (measurePreserving_funUnique positiveVolume (Fin 1)).map_eq
  | succ k ih =>
    let μ := Measure.pi fun _ : Fin (k + 1) => positiveVolume
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
    let p := fun x : ℝ × (Fin (k + 1) → ℝ) => (x.1, ∑ i, x.2 i)
    have he : MeasurePreserving e (Measure.pi fun _ => positiveVolume) (positiveVolume.prod μ) :=
      measurePreserving_piFinSuccAbove (fun _ => positiveVolume) 0
    have hpt : (positiveVolume.prod μ).map p = positiveVolume.prod (sumVolume k) := by
      have hm := Measure.map_prod_map positiveVolume μ measurable_id measurable_total
      rw [Measure.map_id, show μ.map _ = sumVolume k from ih] at hm
      exact hm.symm
    have hs : (fun x : Fin (k + 2) → ℝ => ∑ i, x i) =
        (fun z : ℝ × ℝ => z.2 + z.1) ∘ p ∘ e := by
      funext x
      rw [Fin.sum_univ_succ]
      change x 0 + (∑ i : Fin (k + 1), x i.succ) = (∑ i, Fin.tail x i) + x 0
      simp [Fin.tail, add_comm]
    rw [hs, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) e.measurable, he.map_eq, hpt, map_add_sumVolume]

/-- Reindexing the lengths leaves the sum and the product measure invariant. -/
private theorem map_total {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Measure.pi fun _ : ι => positiveVolume).map (fun x => ∑ i, x i) =
      sumVolume (Fintype.card ι - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  let e := Fintype.equivFinOfCardEq hk
  have he := measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => positiveVolume) e
  rw [hk, Nat.succ_sub_one, ← map_total_fin k, ← he.map_eq,
      Measure.map_map measurable_total he.measurable]
  congr 1
  funext x
  change (∑ i, x i) = ∑ j, MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x j
  rw [← e.sum_comp (fun j => MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x j)]
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- Tonelli for a product of nonnegative functions of separate length coordinates. -/
private theorem lintegral_fin_product (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => rw [Measure.pi_of_empty]; simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he := measurePreserving_piFinSuccAbove μ 0
    have htail : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i)) := by
      fun_prop
    let g := fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ i, f i.succ (p.2 i)
    have hsplit : (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) = g ∘ e := by
      funext x
      simp [e, g, Fin.prod_univ_succ, Fin.tail]
    rw [hsplit]
    change (∫⁻ x, g (e x) ∂Measure.pi μ) = _
    rw [← he.lintegral_map_equiv g e]
    simp only [Fin.succAbove_zero, g]
    rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
      ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

/-- The product of the pushed-forward measures has the product density. -/
private theorem pi_sumVolume (q : ℕ) (k : Fin q → ℕ) :
    (Measure.pi fun j => sumVolume (k j)) =
      (Measure.pi fun _ : Fin q => positiveVolume).withDensity
        (fun u => ∏ j, ENNReal.ofReal (lineDensity (k j) (u j))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [lintegral_fin_product q (fun i => positiveVolume.restrict (s i))
    (fun i x => ENNReal.ofReal (lineDensity (k i) x)) (fun i => by unfold lineDensity; fun_prop)]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Regrouping independent coordinates by a dependent index preserves the product measure. -/
theorem measurePreserving_lengthCurry {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ))
      (Measure.pi fun _ : Sigma κ => positiveVolume)
      (Measure.pi fun i : ι => Measure.pi fun _ : κ i => positiveVolume) := by
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : e.symm ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · exact fun h i j => h ⟨i, j⟩
    · exact fun h ⟨i, j⟩ => h i j
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun i => positiveVolume (s i))).symm

/-- The sums of the lengths over the classes of `c`. -/
def collapseLengths {ι : Type*} [Fintype ι] {q : ℕ}
    (c : ι → Fin q) (s : ι → ℝ) : Fin q → ℝ :=
  fun j => ∑ e with c e = j, s e

/-- The number of lines in a class. -/
def fibreSize {ι : Type*} [Fintype ι] {q : ℕ} (c : ι → Fin q) (j : Fin q) : ℕ :=
  (Finset.univ.filter fun e => c e = j).card

/-- The length grouping is a measurable map given by coordinate sums. -/
private theorem measurable_collapseLengths {N q : ℕ} (c : Fin N → Fin q) :
    Measurable (collapseLengths c) := by
  unfold collapseLengths
  fun_prop

/-- The grouped lengths are independent and each has its own sum density. -/
private theorem map_collapseLengths {N q : ℕ} (c : Fin N → Fin q) (hc : Function.Surjective c) :
    (Measure.pi fun _ : Fin N => positiveVolume).map (collapseLengths c) =
      Measure.pi (fun j => sumVolume (fibreSize c j - 1)) := by
  let I := fun j => {e : Fin N // c e = j}
  let e := MeasurableEquiv.piCongrLeft (fun _ : Sigma I => ℝ) (Equiv.sigmaFiberEquiv c).symm
  let p := MeasurableEquiv.piCurry (fun (j : Fin q) (_ : I j) => ℝ)
  let μ := fun j => Measure.pi fun _ : I j => positiveVolume
  have he : MeasurePreserving e (Measure.pi fun _ : Fin N => positiveVolume)
      (Measure.pi fun _ : Sigma I => positiveVolume) :=
    measurePreserving_piCongrLeft (fun _ : Sigma I => positiveVolume) (Equiv.sigmaFiberEquiv c).symm
  have hpt : MeasurePreserving (p ∘ e) (Measure.pi fun _ : Fin N =>
      positiveVolume) (Measure.pi μ) :=
    (measurePreserving_lengthCurry (κ := I)).comp he
  let total := fun j (x : I j → ℝ) => ∑ i, x i
  have htotal (j : Fin q) : (μ j).map (total j) = sumVolume (fibreSize c j - 1) := by
    obtain ⟨i, hi⟩ := hc j
    let : Nonempty (I j) := ⟨⟨i, hi⟩⟩
    simpa only [I, Fintype.card_subtype, fibreSize] using (map_total (ι := I j))
  let (j : Fin q) : SigmaFinite ((μ j).map (total j)) := by
    rw [htotal j]
    infer_instance
  have hcollapse : collapseLengths c = (fun (x : ∀ j, I j → ℝ) j => total j (x j)) ∘ (p ∘ e) := by
    funext x j
    simp only [collapseLengths, Function.comp_apply, total, p, MeasurableEquiv.coe_piCurry,
        Sigma.curry]
    rw [← Finset.sum_subtype_eq_sum_filter (p := fun i => c i = j) x]
    refine Finset.sum_congr (by simp) fun i _ => ?_
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        Equiv.sigmaFiberEquiv]
  have hmeas : Measurable (fun (x : ∀ j, I j → ℝ) j => total j (x j)) :=
    measurable_pi_iff.mpr fun j => measurable_total.comp (measurable_pi_apply j)
  rw [hcollapse, ← Measure.map_map hmeas hpt.measurable, hpt.map_eq,
    Measure.pi_map_pi (μ := μ) (f := total) (fun _ => measurable_total.aemeasurable)]
  exact congrArg Measure.pi (funext htotal)

/-- Orthant volume is the product of the positive half-line measures. -/
theorem restrict_orth (ι : Type*) [Fintype ι] :
    ((volume : Measure (ι → ℝ)).restrict (orth ι)) =
      Measure.pi fun _ : ι => positiveVolume := by
  rw [orth, volume_pi, Measure.restrict_pi_pi]
  rfl

/-- **Lines with the same momentum**: a function of the sums of the lengths over the classes of `c`
integrates to an integral over one parameter for each class, with the power of the parameter that
belongs to the number of lines in the class. -/
theorem integral_grouped_lengths {N q : ℕ} {c : Fin N → Fin q} (hc : Function.Surjective c)
    {f : (Fin q → ℝ) → ℂ} (hf : Measurable f) :
    ∫ s in orth (Fin N), f (fun j => ∑ e with c e = j, s e) =
      ∫ u in orth (Fin q), (∏ j, ((u j ^ ((Finset.univ.filter fun e => c e = j).card - 1) /
        (Nat.factorial ((Finset.univ.filter fun e => c e = j).card - 1)) : ℝ) : ℂ)) * f u := by
  let k := fun j => fibreSize c j - 1
  let D := fun u : Fin q → ℝ => ∏ j, ENNReal.ofReal (lineDensity (k j) (u j))
  have hD : Measurable D := by unfold D lineDensity; fun_prop
  have hfin : ∀ᵐ u ∂Measure.pi (fun _ : Fin q => positiveVolume), D u < ⊤ :=
    Filter.Eventually.of_forall fun u => ENNReal.prod_lt_top (fun j _ => ENNReal.ofReal_lt_top)
  change (∫ s in orth (Fin N), f (collapseLengths c s)) = _
  rw [restrict_orth,
      ← integral_map (measurable_collapseLengths c).aemeasurable hf.aestronglyMeasurable,
    map_collapseLengths c hc, pi_sumVolume, integral_withDensity_eq_integral_toReal_smul hD hfin f,
    ← restrict_orth]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
  intro u hu
  have hn (j : Fin q) : 0 ≤ lineDensity (k j) (u j) :=
    div_nonneg (pow_nonneg (le_of_lt (Set.mem_univ_pi.mp hu j)) _) (by positivity)
  change (D u).toReal • f u = _
  rw [Complex.real_smul]
  congr 1
  simp only [D, ENNReal.toReal_prod, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [ENNReal.toReal_ofReal (hn j)]; rfl

/-- The integral at fixed photon parameters is additive in the numerator. -/
theorem projected_add (h : Host) (d : ℝ) (t : Fin h.L → ℝ) (P Q : MvPolynomial (Fin h.K) ℝ) :
    h.projected d (P + Q) t = h.projected d P t + h.projected d Q t := by
  let w := fun α => ∫ u in orth (Fin h.q), h.fibre d α t u
  change Finsupp.sum (P + Q).coeff
      (fun α r => (r : ℂ) * w α) =
    Finsupp.sum P.coeff (fun α r => (r : ℂ) * w α) +
      Finsupp.sum Q.coeff (fun α r => (r : ℂ) * w α)
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

/-- A constant factor of the numerator is a factor of the integral. -/
theorem projected_C_mul (h : Host) (d : ℝ) (t : Fin h.L → ℝ) (r : ℝ)
    (P : MvPolynomial (Fin h.K) ℝ) :
    h.projected d (MvPolynomial.C r * P) t = r * h.projected d P t := by
  by_cases hr : r = 0
  · simp [hr, Host.projected]
  have hs : (MvPolynomial.C r * P).support = P.support := by
    ext α
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hr]
  simp only [Host.projected, hs, MvPolynomial.coeff_C_mul, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

/-- **The word `v` lives on the host `h`**: line `e` is the kept electron line `c e` of the host,
and the powers of the host
count the lines of the word. -/
structure LivesOn (h : Host) (v : List (Point h.L)) (c : Fin (lineCount v) → Fin h.q) : Prop where
  both : ∀ i, v.count (.photon i) = 2
  covered : ∀ e < lineCount v, (photonsOver v e).Nonempty
  onto : Function.Surjective c
  line : ∀ e, h.u (h.keep (Fin.natAdd h.L (c e))) = lineCoefficients v e
  power : ∀ j, h.ν (h.H (h.keep (Fin.natAdd h.L j))) = (Finset.univ.filter fun e => c e = j).card
  photon : ∀ i : Fin h.L, h.ν (h.H (h.keep (Fin.castAdd h.q i))) = 1

/-- The powers of the parameters that come from the numbers of lines in the classes. -/
def lengthFactor {ι : Type*} [Fintype ι] {q : ℕ} (c : ι → Fin q) (u : Fin q → ℝ) : ℂ :=
  ∏ j, (lineDensity (fibreSize c j - 1) (u j) : ℂ)

/-- The parameters of the host as a vector over all its forms. -/
def hostPoint (h : Host) (t : Fin h.L → ℝ) (u : Fin h.q → ℝ) : Fin h.K → ℝ :=
  mellinZeroExtend h.active (Fin.append t u)

/-- Surjectivity makes every host line multiplicity positive. -/
theorem fibreSize_pos {ι : Type*} [Fintype ι] {q : ℕ}
    {c : ι → Fin q} (hc : Function.Surjective c) (j : Fin q) : 0 < fibreSize c j := by
  obtain ⟨e, he⟩ := hc j
  exact Finset.card_pos.mpr ⟨e, by simp [he]⟩

/-- Equal shares within a fibre give positive lengths with the prescribed sums. -/
theorem collapseLengths_exists {ι : Type*} [Fintype ι] {q : ℕ}
    {c : ι → Fin q} (hc : Function.Surjective c) {u : Fin q → ℝ} (hu : u ∈ orth (Fin q)) :
    ∃ s ∈ orth ι, collapseLengths c s = u := by
  let s := fun e => u (c e) / (fibreSize c (c e) : ℝ)
  refine ⟨s, mem_orth.mpr fun e => ?_, ?_⟩
  · exact div_pos (mem_orth.mp hu (c e)) (by exact_mod_cast fibreSize_pos hc (c e))
  · funext j
    change ∑ e with c e = j, s e = u j
    calc
      _ = ∑ _e with c _e = j, u j / (fibreSize c j : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [s, (Finset.mem_filter.mp he).2]
      _ = _ := by
        have hj : (fibreSize c j : ℝ) ≠ 0 := by exact_mod_cast (fibreSize_pos hc j).ne'
        rw [Finset.sum_const, nsmul_eq_mul]
        change (fibreSize c j : ℝ) * (u j / (fibreSize c j : ℝ)) = u j
        field_simp

/-- Summing over host lengths regroups the corresponding line contributions. -/
theorem sum_collapseLengths {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {ι : Type*} [Fintype ι] {q : ℕ} (c : ι → Fin q) (s : ι → ℝ) (B : Fin q → M) :
    ∑ j, collapseLengths c s j • B j = ∑ e, s e • B (c e) := by
  calc
    _ = ∑ j, ∑ e with c e = j, s e • B (c e) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [collapseLengths, Finset.sum_smul]
      exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Every photon in a hosted word uses its assigned time. -/
private theorem LivesOn.photon_mem {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) →
    Fin h.q}
    (hv : LivesOn h v c) (i : Fin h.L) : Point.photon i ∈ v := by
  exact List.count_pos_iff.mp (by rw [hv.both i]; decide)

/-- A square of a coordinate vector is a diagonal matrix entry. -/
theorem vecMulVec_single_one {ι : Type*} [DecidableEq ι] (i : ι) :
    Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i 1) = Matrix.single i i 1 := by
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
  split_ifs <;> simp_all
  grind

/-- The host form at the grouped lengths is the form of the word. -/
private theorem hostPoint_form {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) → Fin h.q}
    (hv : LivesOn h v c) (t : Fin h.L → ℝ) (s : Fin (lineCount v) → ℝ) :
    h.E.Q (hostPoint h t (collapseLengths c s)) = momentumForm v t s := by
  rw [hostPoint, GaussForm.Q_extend, Fin.sum_univ_add, momentumForm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.append_left, Host.active, Function.Embedding.trans_apply, h.line, h.photon,
      photonTime, hv.photon_mem, ite_true, vecMulVec_single_one]
  · simp only [Fin.append_right, Host.active, Function.Embedding.trans_apply, h.line]
    rw [sum_collapseLengths]
    exact Finset.sum_congr rfl fun e _ => by rw [hv.line e]

/-- Only the massive host lines contribute to the mass in the exponent. -/
private theorem hostPoint_mass {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) → Fin h.q}
    (t : Fin h.L → ℝ) (s : Fin (lineCount v) → ℝ) :
    ∑ b, hostPoint h t (collapseLengths c s) b * h.E.m b = ∑ e, s e := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map h.active)) (fun b _ hb => by
    rw [hostPoint, mellinZeroExtend_off _ _ (by simpa using hb), zero_mul]), Finset.sum_map]
  simp only [hostPoint, mellinZeroExtend_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Host.active, Function.Embedding.trans_apply,
    h.mass, h.photon, h.electron,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm, zero_pow (by decide : 2 ≠ 0),
    one_pow, mul_one, mul_zero, Finset.sum_const_zero, zero_add]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) s

/-- Positivity at grouped lengths puts the host point in the smooth Gaussian domain. -/
private theorem hostPoint_mem_dom {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) →
    Fin h.q}
    (hv : LivesOn h v c) {t : Fin h.L → ℝ} {u : Fin h.q → ℝ}
    (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) : hostPoint h t u ∈ h.E.dom := by
  obtain ⟨s, hs, rfl⟩ := collapseLengths_exists hv.onto hu
  change 0 < (loopBlock (h.E.Q (hostPoint h t (collapseLengths c s)))).det
  rw [hostPoint_form hv, loopBlock_momentumForm]
  exact (gram_posDef v ht fun e => (mem_orth.mp hs e).le).det_pos

/-- Restrict smooth insertions to the determinant-positive domain and extend by zero. -/
def inserted (h : Host) (d : ℝ) (α : Fin h.K →₀ ℕ) : (Fin h.K → ℝ) → ℂ :=
  h.E.dom.indicator (insPow (fun b => α b) (fun y => (h.E.gauss d (-1) y : ℂ)))

/-- The zero extension of a smooth insertion is measurable. -/
theorem measurable_inserted (h : Host) (d : ℝ) (α : Fin h.K →₀ ℕ) :
    Measurable (inserted h d α) := by
  exact ((h.E.smooth_gauss d (-1)).insPow _).contDiffOn.continuousOn.measurable_piecewise
    continuousOn_const h.E.isOpen_dom.measurableSet

/-- The embedding of host lengths into quadratic-form parameters is measurable. -/
theorem measurable_hostPoint (h : Host) (t : Fin h.L → ℝ) :
    Measurable (hostPoint h t) := by
  apply (measurable_mellinZeroExtend h.active).comp
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simpa [Fin.append_right] using measurable_pi_apply (X := fun _ : Fin h.q => ℝ) j

/-- At positive integral multiplicity the gamma factor is the factorial factor. -/
theorem gammaFactor (k : ℕ) (hk : 0 < k) (u : ℝ) :
    (u : ℂ) ^ ((k : ℤ) - 1) * (Complex.Gamma (k : ℂ))⁻¹ = (lineDensity (k - 1) u : ℂ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [lineDensity, Nat.cast_succ, Complex.Gamma_nat_eq_factorial, div_eq_mul_inv]

/-- The host density's gamma factors are exactly the factors for collapsing lengths. -/
private theorem fibre_eq_density_mul {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) →
    Fin h.q}
    (hv : LivesOn h v c) (d : ℝ) (α : Fin h.K →₀ ℕ) {t : Fin h.L → ℝ} {u : Fin h.q → ℝ}
    (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) :
    h.fibre d α t u = lengthFactor c u * inserted h d α (hostPoint h t u) := by
  rw [Host.fibre, GaussForm.dens, inserted, Set.indicator_of_mem (hostPoint_mem_dom hv ht hu),
      hostPoint]
  congr 1
  simp only [Host.label, ← Int.cast_natCast (R := ℂ), ← Int.cast_add, Int.sub_add_cancel,
    lengthFactor]
  rw [Fin.prod_univ_add]
  simp only [Host.active, Function.Embedding.trans_apply, Fin.append_left, Fin.append_right,
    hv.photon, sub_self, zpow_zero, Int.cast_one, Complex.Gamma_one, inv_one, mul_one,
    Finset.prod_const_one, one_mul, hv.power, Int.cast_natCast]
  exact Finset.prod_congr rfl fun j _ => gammaFactor _ (fibreSize_pos hv.onto j) _

/-- **One word on its host**: with the trace of the word as numerator, the integral of the host at
fixed photon parameters is the integral of the word, up to the sign of its lines. -/
theorem LivesOn.projected_loopTrace {h : Host} {v : List (Point h.L)} {c : Fin (lineCount v) →
    Fin h.q}
    (hv : LivesOn h v c) {D : Fin (h.L + 1) → Fin (h.L + 1) → MvPolynomial (Fin h.K) ℝ}
    (hD : IsDotTable h.E D) {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hclosed :
        HasPairedIndices v F pr ki) {d : ℝ}
    (hd : d ∈ dimBand) {t : Fin h.L → ℝ} (ht : t ∈ orth (Fin h.L)) :
    h.projected d (loopTrace D d v F pr ki) t = (((-1) ^ lineCount v *
        wordIntegral v d t 1 F pr ki : ℝ) : ℂ) := by
  let P := loopTrace D d v F pr ki
  let f := fun u => ∑ α ∈ P.support, (P.coeff α : ℂ) * inserted h d α (hostPoint h t u)
  have hf : Measurable f := Finset.measurable_sum _ fun α _ =>
    measurable_const.mul ((measurable_inserted h d α).comp (measurable_hostPoint h t))
  have hpoint (s : Fin (lineCount v) → ℝ) (hs : s ∈ orth (Fin (lineCount v))) :
      f (collapseLengths c s) = (↑(gaussianWeight v d t 1 s * traceMoment v d F pr ki t 1 s) : ℂ) :=
          by
    have hpos := gram_posDef v ht fun e => (mem_orth.mp hs e).le
    have hQ := hostPoint_form hv t s
    have hdom : hostPoint h t (collapseLengths c s) ∈ h.E.dom := by
      change 0 < (loopBlock (h.E.Q (hostPoint h t (collapseLengths c s)))).det
      rw [hQ, loopBlock_momentumForm]
      exact hpos.det_pos
    have hi := sum_insPow_loopTrace h.E h.sym hD hclosed d hQ hpos
    have hw := gauss_eq_gaussianWeight h.E v d hQ (hostPoint_mass t s (c := c))
    simpa only [f, P, inserted, Set.indicator_of_mem hdom, hw] using hi
  calc
    h.projected d P t = ∫ u in orth (Fin h.q), lengthFactor c u * f u := by
      simp only [Host.projected, ← integral_const_mul]
      rw [← integral_finsetSum]
      · apply setIntegral_congr_fun
        · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
        · intro u hu
          simp only [f, Finset.mul_sum, fibre_eq_density_mul hv d _ ht hu]
          exact Finset.sum_congr rfl fun _ _ => by ring
      · intro α _
        exact (h.integrableOn_fibre hd α ht).const_mul _
    _ = ∫ s in orth (Fin (lineCount v)), f (collapseLengths c s) :=
      (integral_grouped_lengths hv.onto hf).symm
    _ = ∫ s in orth (Fin (lineCount v)), (↑(gaussianWeight v d t 1 s *
        traceMoment v d F pr ki t 1 s) : ℂ) :=
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) hpoint
    _ = (↑(∫ s in orth (Fin (lineCount v)), gaussianWeight v d t 1 s *
        traceMoment v d F pr ki t 1 s) : ℂ) :=
      integral_complex_ofReal
    _ = _ := by rw [wordIntegral, ← mul_assoc, ← mul_pow]; simp

end

end QED.FourLoop.GroupV.Word

end
