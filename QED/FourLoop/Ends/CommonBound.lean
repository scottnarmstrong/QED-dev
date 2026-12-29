/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Circuits
public import QED.FourLoop.Ends.PowerCheck
public import QED.FourLoop.LoopA.LabelIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# A common integrable bound of the integrands near the dimension four

* `exists_common_bound`: the integrand with factors for circuits has a common integrable bound for
  `d` near `4`, if all the choices of `PowerCheck` converge.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

variable {P : Prob} {k m : ℕ} {D : ℤ} {f : Fin m ↪ Fin (P.sec k).N}

/-- The determinant in the integrand of the selected lines. -/
private def detLine (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N)
    (x : Fin m → ℝ) : ℝ :=
  (loopBlock (lineQ (P.vecs k ∘ f) x)).det

/-- The coefficient of the exponential decay on the mass shell. -/
private def decay (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (x : Fin m → ℝ) : ℝ :=
  (∑ i, P.masses k 0 (f i) * x i) - schur (lineQ (P.vecs k ∘ f) x)

/-- The density with real powers and a scale in the exponential. -/
private def density (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N)
    (ν : Fin m → ℝ) (s d : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (ν i - 1)) * detLine P k f x ^ (-(d / 2)) *
    Real.exp (-(s * decay P k f x))

/-- Extension by zero leaves exactly the quadratic forms of the selected lines. -/
private theorem form_eq_lineQ (h : P.Shell k 0 D) (x : Fin m → ℝ) :
    ((P.sec k).form P.L 0).Q (mellinZeroExtend (f.trans (P.sec k).lines) x) =
      lineQ (P.vecs k ∘ f) x := by
  rw [Q_extend, lineQ]
  exact sum_congr rfl fun i _ => congrArg (x i • ·) (h.shell.form_eq (t := 0) (f i))

/-- The exponent and determinant of the project's density agree at scale one. -/
private theorem lineDens_eq_density (h : P.Shell k 0 D) (ν : Fin m → ℝ) (d : ℝ)
    (x : Fin m → ℝ) : lineDens P k f ν d x = density P k f ν 1 d x := by
  rw [lineDens, gauss, form_eq_lineQ h, sum_extend_mul, density, detLine, decay]
  simp only [Function.Embedding.trans_apply, one_mul, neg_div, mul_assoc]
  have hm : (∑ i, x i * ((P.sec k).form P.L 0).m ((P.sec k).lines (f i))) =
      ∑ i, P.masses k 0 (f i) * x i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [hm]
  ring_nf

/-- The Schur complement is homogeneous under positive scaling. -/
private theorem schur_smul {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    {s : ℝ} (hs : 0 < s) (hU : IsUnit (loopBlock Q).det) :
    schur (s • Q) = s * schur Q := by
  let : Invertible s := invertibleOfNonzero hs.ne'
  have hB : loopBlock (s • Q) = s • loopBlock Q := rfl
  have hv : (fun i : Fin L => (s • Q) i.castSucc (Fin.last L)) =
      s • (fun i : Fin L => Q i.castSucc (Fin.last L)) := rfl
  rw [schur, schur, hB, hv, Matrix.inv_smul _ _ hU, smul_mulVec, mulVec_smul,
    smul_smul, invOf_mul_self, one_smul, smul_dotProduct]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_sub]

/-- The orthant is invariant under multiplication by a positive scalar. -/
private theorem smul_mem_orth_iff {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    s • x ∈ orth (Fin m) ↔ x ∈ orth (Fin m) := by
  simp only [mem_orth, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]

/-- A positive dilation preserves integrability on the orthant. -/
private theorem integrableOn_dilate {F : (Fin m → ℝ) → ℝ} {s : ℝ} (hs : 0 < s)
    (hF : IntegrableOn F (orth (Fin m))) :
    IntegrableOn (fun x => F (s • x)) (orth (Fin m)) := by
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_orth
  apply (integrable_indicator_iff hO).mp
  refine ((hF.integrable_indicator hO).comp_smul hs.ne').congr ?_
  filter_upwards with x
  by_cases hx : x ∈ orth (Fin m)
  · simp [Set.indicator_of_mem, hx, (smul_mem_orth_iff hs x).2 hx]
  · have hsx : s • x ∉ orth (Fin m) := fun h => hx ((smul_mem_orth_iff hs x).1 h)
    simp [hx, hsx]

/-- The determinant is positive throughout the orthant when the loops have a base. -/
private theorem detLine_pos (h : P.Shell k 0 D)
    (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) : 0 < detLine P k f x := by
  simpa only [form_eq_lineQ h, detLine] using det_pos_zero h hb hx

/-- After dilation the powers of the scale factor are constants in the line parameters. -/
private theorem density_dilate (h : P.Shell k 0 D)
    (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    (ν : Fin m → ℝ) {s : ℝ} (hs : 0 < s) (d : ℝ)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    density P k f ν 1 d (s • x) =
      ((∏ i, s ^ (ν i - 1)) * (s ^ P.L : ℝ) ^ (-(d / 2))) * density P k f ν s d x := by
  have hq : lineQ (P.vecs k ∘ f) (s • x) =
      s • lineQ (P.vecs k ∘ f) x := by
    simp only [lineQ, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
  have hdet : detLine P k f (s • x) = s ^ P.L * detLine P k f x := by
    rw [detLine, hq, show ∀ Q : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ,
      loopBlock (s • Q) = s • loopBlock Q from fun _ => rfl, Matrix.det_smul]
    rw [Fintype.card_fin, detLine]
  have hm : decay P k f (s • x) = s * decay P k f x := by
    have hU : IsUnit (loopBlock (lineQ (P.vecs k ∘ f) x)).det :=
      isUnit_iff_ne_zero.2 (detLine_pos h hb hx).ne'
    rw [decay, decay, hq, schur_smul _ hs hU, mul_sub, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm s]
  unfold density
  rw [hdet, hm, one_mul,
    Real.mul_rpow (pow_nonneg hs.le _) (detLine_pos h hb hx).le]
  have hprod : (∏ i, (s • x) i ^ (ν i - 1)) =
      (∏ i, s ^ (ν i - 1)) * (∏ i, x i ^ (ν i - 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i _ => Real.mul_rpow hs.le (mem_orth.1 hx i).le
  rw [hprod]
  ring

/-- Integrability near dimension four holds for every positive exponential scale. -/
private theorem integrable_density (h : P.Shell k 0 D)
    (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    {ν : Fin m → ℝ} {s : ℝ} (hs : 0 < s) {d : ℝ}
    (hd : IntegrableOn (lineDens P k f ν d) (orth (Fin m))) :
    IntegrableOn (density P k f ν s d) (orth (Fin m)) := by
  let a := (∏ i, s ^ (ν i - 1)) * (s ^ P.L : ℝ) ^ (-(d / 2))
  have ha : 0 < a := mul_pos (prod_pos fun _ _ => Real.rpow_pos_of_pos hs _)
    (Real.rpow_pos_of_pos (pow_pos hs _) _)
  have hi := integrableOn_dilate hs hd
  refine IntegrableOn.congr_fun (hi.const_mul a⁻¹) (fun x hx => ?_) measurableSet_orth
  change a⁻¹ * lineDens P k f ν d (s • x) = density P k f ν s d x
  rw [lineDens_eq_density h, density_dilate h hb ν hs d hx]
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

variable {N L : ℕ} {c : Cert}

/-- The power attached to the circuit at index `j`. -/
private def circuitPower (c : Cert) (j : Fin c.cs.length) : ℝ :=
  ((c.cs.getD j (0, 0)).1 : ℝ) / c.den

/-- The product of constants used to bound the circuit sums. -/
private def circuitConst (m : ℕ) (c : Cert) : ℝ :=
  ∏ j : Fin c.cs.length, (m : ℝ) ^ circuitPower c j

/-- The mass factor raises one electron parameter, or contributes the constant one. -/
private def choiceValue (x : Fin m → ℝ) (e : Option (Fin m)) : ℝ :=
  e.elim 1 x

/-- The total coefficient of the mass sum, with a lower bound of one. -/
private def massConst (u : Fin m → Fin (L + 1) → ℝ) : ℝ :=
  max 1 (∑ i, u i (Fin.last L) ^ 2)

/-- A finite sum of inverses is bounded by the number of lines times a largest inverse. -/
private theorem invSum_le_max (f : Fin m ↪ Fin N) (mask : ℕ) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) (hne : ∃ i, mask.testBit (f i) = true) :
    ∃ i, mask.testBit (f i) = true ∧ invSum f mask x ≤ (m : ℝ) * (x i)⁻¹ := by
  classical
  let A : Finset (Fin m) := univ.filter fun i => mask.testBit (f i) = true
  have hA : A.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => (x j)⁻¹) hA
  refine ⟨i, (mem_filter.mp hi).2, ?_⟩
  unfold invSum
  calc
    _ ≤ ∑ _j : Fin m, (x i)⁻¹ := by
      apply sum_le_sum
      intro j _
      split_ifs with hj
      · exact hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
      · exact inv_nonneg.mpr (mem_orth.1 hx i).le
    _ = _ := by simp [nsmul_eq_mul]

/-- A circuit product can be written as a product over the finite list indices. -/
private theorem circ_eq_prod (f : Fin m ↪ Fin N) (c : Cert) (x : Fin m → ℝ) :
    circ f c.den c.cs x =
      ∏ j : Fin c.cs.length, invSum f (c.cs.getD j (0, 0)).2 x ^ circuitPower c j := by
  unfold circ circuitPower
  rw [← List.prod_ofFn, ← List.ofFn_getElem_eq_map]
  congr 1
  rw [List.ofFn_inj]
  funext j
  rw [List.getD_eq_getElem c.cs (0, 0) j.isLt]

/-- One valid choice of lines bounds the product of the circuit powers. -/
private theorem circ_le_choice (f : Fin m ↪ Fin N) (c : Cert) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) (hmasks : ∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true) :
    ∃ g : Fin c.cs.length → Fin m,
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) ∧
      circ f c.den c.cs x ≤
        circuitConst m c * ∏ j : Fin c.cs.length, x (g j) ^ (-circuitPower c j) := by
  classical
  have hne (j : Fin c.cs.length) : ∃ i, (c.cs.getD j (0, 0)).2.testBit (f i) = true := by
    rw [List.getD_eq_getElem c.cs (0, 0) j.isLt]
    exact hmasks _ (List.getElem_mem _)
  choose g hg hmax using fun j => invSum_le_max f _ hx (hne j)
  refine ⟨g, hg, ?_⟩
  rw [circ_eq_prod, circuitConst, ← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun _ _ => Real.rpow_nonneg (invSum_nonneg f _ (mem_orth.1 hx)) _
  · intro j _
    have hxj := (mem_orth.1 hx (g j)).le
    have hpow : 0 ≤ circuitPower c j := by unfold circuitPower; positivity
    rw [Real.rpow_neg hxj, ← Real.inv_rpow hxj, ← Real.mul_rpow (Nat.cast_nonneg m)
      (inv_nonneg.mpr hxj)]
    exact Real.rpow_le_rpow (invSum_nonneg f _ (mem_orth.1 hx)) (hmax j) hpow

/-- A valid electron choice or the constant one bounds the entire mass factor. -/
private theorem mass_le_choice (u : Fin m → Fin (L + 1) → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) {w : ℝ} (hw : 0 ≤ w) :
    ∃ e : Option (Fin m), (∀ i, e = some i → IsElectron u i) ∧
      1 + mass u x ^ w ≤ (2 * massConst u ^ w) * choiceValue x e ^ w := by
  classical
  let A : Finset (Option (Fin m)) := univ.filter fun e => ∀ i, e = some i → IsElectron u i
  have hnone : none ∈ A := mem_filter.mpr ⟨mem_univ _, by simp⟩
  obtain ⟨e, he, hmax⟩ := A.exists_max_image (choiceValue x) ⟨none, hnone⟩
  refine ⟨e, (mem_filter.mp he).2, ?_⟩
  have hval : 1 ≤ choiceValue x e := hmax none hnone
  have hC : 1 ≤ massConst u := le_max_left _ _
  have hm : mass u x ≤ massConst u * choiceValue x e := by
    unfold mass
    calc
      _ ≤ ∑ i, u i (Fin.last L) ^ 2 * choiceValue x e := by
        apply sum_le_sum
        intro i _
        by_cases hi : IsElectron u i
        · have hem : some i ∈ A := mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩
          exact mul_le_mul_of_nonneg_left (hmax (some i) hem) (sq_nonneg _)
        · have hz : u i (Fin.last L) = 0 := not_not.mp hi
          simp [hz]
      _ = (∑ i, u i (Fin.last L) ^ 2) * choiceValue x e := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hval)
  have hm0 : 0 ≤ mass u x := by
    unfold mass
    exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (mem_orth.1 hx i).le
  have hp := Real.rpow_le_rpow hm0 hm hw
  rw [Real.mul_rpow (zero_le_one.trans hC) (zero_le_one.trans hval)] at hp
  have hprod : 1 ≤ massConst u ^ w * choiceValue x e ^ w :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hC hw) (Real.one_le_rpow hval hw)
  linarith

/-- The mass choice gives an exponent on a single line, or exponent zero on every line. -/
private theorem choiceValue_rpow (x : Fin m → ℝ) (e : Option (Fin m)) (w : ℝ) :
    choiceValue x e ^ w = ∏ i, x i ^ (if e = some i then w else 0) := by
  cases e with
  | none => simp [choiceValue, Real.rpow_zero]
  | some i =>
    simp only [choiceValue, Option.elim_some, Option.some.injEq]
    rw [← Fintype.prod_ite_eq i (fun j => x j ^ w)]
    exact prod_congr rfl fun j _ => by split_ifs <;> simp [Real.rpow_zero]

/-- Collect the contributions of all the chosen circuits by line. -/
private theorem circuit_monomial (c : Cert) (g : Fin c.cs.length → Fin m)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    (∏ j, x (g j) ^ (-circuitPower c j)) =
      ∏ i, x i ^ (∑ j, if g j = i then -circuitPower c j else 0) := by
  calc
    _ = ∏ j, ∏ i, x i ^ (if g j = i then -circuitPower c j else 0) := by
      apply prod_congr rfl
      intro j _
      rw [← Fintype.prod_ite_eq (g j) (fun i => x i ^ (-circuitPower c j))]
      exact prod_congr rfl fun i _ => by split_ifs <;> simp [Real.rpow_zero]
    _ = ∏ i, ∏ j, x i ^ (if g j = i then -circuitPower c j else 0) := prod_comm
    _ = _ := prod_congr rfl fun i _ => (Real.rpow_sum_of_pos (mem_orth.1 hx i) _ _).symm

/-- The certificate combines the original powers with the mass raise and circuit reductions. -/
private theorem choice_monomial (c : Cert) (p : Fin m → ℕ) (hden : 0 < c.den)
    (hp : ∀ i, 1 ≤ p i) (hν : ∀ i : Fin m, (c.ls.map (·.nu)).getD i 0 = c.den * p i)
    (g : Fin c.cs.length → Fin m) (e : Option (Fin m)) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) :
    (∏ i, x i ^ (p i - 1)) * choiceValue x e ^ ((c.up : ℝ) / c.den) *
      (∏ j, x (g j) ^ (-circuitPower c j)) = ∏ i, x i ^ (c.pow m g e i - 1) := by
  rw [choiceValue_rpow, circuit_monomial c g hx, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_add (mem_orth.1 hx i),
    ← Real.rpow_add (mem_orth.1 hx i)]
  congr 1
  have hden' : (c.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hsum : (∑ j, if g j = i then -circuitPower c j else 0) =
      -(∑ j, if g j = i then circuitPower c j else 0) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [Cert.pow, hν i, Nat.cast_sub (hp i), Nat.cast_one, Nat.cast_mul, hsum]
  simp only [sub_div, add_div, sum_div, ite_div, zero_div, circuitPower,
    mul_div_cancel_left₀ _ hden']
  ring

/-- The common constant for the mass and circuit bounds. -/
private def boundConst (c : Cert) (u : Fin m → Fin (L + 1) → ℝ) : ℝ :=
  (2 * massConst u ^ ((c.up : ℝ) / c.den)) * circuitConst m c

/-- All valid tuples of circuit lines and the optional electron. -/
private def Choices (f : Fin m ↪ Fin N) (c : Cert) (u : Fin m → Fin (L + 1) → ℝ) :=
  {a : (Fin c.cs.length → Fin m) × Option (Fin m) //
    (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (a.1 j)) = true) ∧
      (∀ i, a.2 = some i → IsElectron u i)}

private instance (f : Fin m ↪ Fin N) (c : Cert) (u : Fin m → Fin (L + 1) → ℝ) :
    Fintype (Choices f c u) := by
  classical
  unfold Choices
  infer_instance

/-- Each point admits a valid choice whose density bounds the requested integrand. -/
private theorem integrand_le_choice (c : Cert) (p : Fin m → ℕ) (hden : 0 < c.den)
    (hp : ∀ i, 1 ≤ p i) (hν : ∀ i : Fin m, (c.ls.map (·.nu)).getD i 0 = c.den * p i)
    (hmasks : ∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true)
    (h : P.Shell k 0 D)
    (hbase : ∀ _ : Choices f c (P.vecs k ∘ f), ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    (s d : ℝ) {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    ∃ a : Choices f c (P.vecs k ∘ f),
      (∏ i, x i ^ (p i - 1)) * detLine P k f x ^ (-(d / 2)) *
        (1 + mass (P.vecs k ∘ f) x ^ ((c.up : ℝ) / c.den)) *
        circ f c.den c.cs x * Real.exp (-(s * decay P k f x)) ≤
      boundConst c (P.vecs k ∘ f) * density P k f (c.pow m a.val.1 a.val.2) s d x := by
  obtain ⟨g, hg, hcircs⟩ := circ_le_choice f c hx hmasks
  obtain ⟨e, he, hmass⟩ := mass_le_choice (P.vecs k ∘ f) hx
    (show 0 ≤ (c.up : ℝ) / c.den by positivity)
  let a : Choices f c (P.vecs k ∘ f) := ⟨(g, e), hg, he⟩
  refine ⟨a, ?_⟩
  have hdet := (detLine_pos h (hbase a) hx).le
  let w := (c.up : ℝ) / c.den
  let B := (∏ i, x i ^ (p i - 1)) * detLine P k f x ^ (-(d / 2)) *
    Real.exp (-(s * decay P k f x))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg
    (prod_nonneg fun i _ => pow_nonneg (mem_orth.1 hx i).le _)
    (Real.rpow_nonneg hdet _)) (Real.exp_nonneg _)
  have hc0 : 0 ≤ circ f c.den c.cs x := by
    rw [circ_eq_prod]
    exact prod_nonneg fun _ _ => Real.rpow_nonneg (invSum_nonneg f _ (mem_orth.1 hx)) _
  have hm0 : 0 ≤ (2 * massConst (P.vecs k ∘ f) ^ w) * choiceValue x e ^ w := by
    have hval : 0 ≤ choiceValue x e := by
      cases e with
      | none => exact zero_le_one
      | some i => exact (mem_orth.1 hx i).le
    have hC : 0 ≤ massConst (P.vecs k ∘ f) := zero_le_one.trans (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hC _))
      (Real.rpow_nonneg hval _)
  calc
    _ = B * ((1 + mass (P.vecs k ∘ f) x ^ w) * circ f c.den c.cs x) := by
      dsimp only [B, w]
      ring
    _ ≤ B * (((2 * massConst (P.vecs k ∘ f) ^ w) * choiceValue x e ^ w) *
        (circuitConst m c * ∏ j, x (g j) ^ (-circuitPower c j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hmass hcircs hc0 hm0) hB
    _ = _ := by
      dsimp only [a, B, density, boundConst, w]
      rw [← choice_monomial c p hden hp hν g e hx]
      ring

/-- A finite family of neighborhoods of four contains one common closed interval. -/
private theorem common_radius {A : Type*} [Fintype A] {R : A → ℝ → Prop}
    (h : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d - 4| ≤ δ → R a d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a d, |d - 4| ≤ δ → R a d := by
  classical
  choose r hr hR using h
  let S := insert (1 : ℝ) (univ.image r)
  have hS : S.Nonempty := ⟨1, mem_insert_self _ _⟩
  let δ := S.min' hS
  have hpos : ∀ t ∈ S, 0 < t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact zero_lt_one
    · obtain ⟨a, _, rfl⟩ := mem_image.mp ht
      exact hr a
  refine ⟨δ, hpos _ (min'_mem S hS), fun a d hd => hR a d (hd.trans ?_)⟩
  exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem r (mem_univ a)))

/-- The sum of the endpoint densities dominates a density of intermediate dimension. -/
private theorem density_le_endpoints {ν : Fin m → ℝ} {s lo d hi : ℝ} {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) (hU : 0 < detLine P k f x) (hlo : lo ≤ d) (hhi : d ≤ hi) :
    density P k f ν s d x ≤ density P k f ν s lo x + density P k f ν s hi x := by
  have hpow : detLine P k f x ^ (-(d / 2)) ≤
      detLine P k f x ^ (-(lo / 2)) + detLine P k f x ^ (-(hi / 2)) := by
    rw [add_comm]
    exact LineCont.WeightFamily.Params.rpow_le_add hU (by linarith) (by linarith)
  unfold density
  rw [← add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (prod_nonneg fun i _ =>
      Real.rpow_nonneg (mem_orth.1 hx i).le _)) (Real.exp_nonneg _)

/-- Every density in the bound is nonnegative on the orthant. -/
private theorem density_nonneg (ν : Fin m → ℝ) (s d : ℝ) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) (hU : 0 ≤ detLine P k f x) : 0 ≤ density P k f ν s d x :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _)
    (Real.rpow_nonneg hU _)) (Real.exp_nonneg _)

/-- If the integral converges for each choice of a line in each circuit and of an electron,
then the integrand with the factors for the circuits and the factor `1 + mass ^ (up / den)` has an
integrable bound that serves for all `d` near `4`. The exponent may have any factor `s > 0`. -/
theorem exists_common_bound :
  ∀ (P : Prob) (k m : ℕ) (D : ℤ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (c : Cert) (s : ℝ), 0 < s → P.Shell k 0 D →
    (∀ i : Fin (P.sec k).N, ((P.sec k).var i).b = 0) → 0 < c.den → (∀ i, 1 ≤ p i) →
    (∀ i : Fin m, (c.ls.map (·.nu)).getD i 0 = c.den * p i) →
    (∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true) →
    (∀ (g : Fin c.cs.length → Fin m) (e : Option (Fin m)),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, e = some i → IsElectron (P.vecs k ∘ f) i) → Conv0 P k f (c.pow m g e)) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : (Fin m → ℝ) → ℝ, IntegrableOn h (orth (Fin m)) ∧
      ∀ d : ℝ, |d - 4| ≤ δ → ∀ x ∈ orth (Fin m),
        (∏ i, x i ^ (p i - 1)) *
          (loopBlock (lineQ (P.vecs k ∘ f) x)).det ^ (-(d / 2)) *
          (1 + mass (P.vecs k ∘ f) x ^ ((c.up : ℝ) / c.den)) * circ f c.den c.cs x *
          Real.exp (-(s * ((∑ i, P.masses k 0 (f i) * x i) -
            schur (lineQ (P.vecs k ∘ f) x)))) ≤ h x
 := by
  classical
  intro P k m D f p c s hs hShell hb hden hp hν hmasks hConv
  let A := Choices f c (P.vecs k ∘ f)
  have hc (a : A) : Conv0 P k f (c.pow m a.val.1 a.val.2) :=
    hConv a.val.1 a.val.2 a.property.1 a.property.2
  have hnear (a : A) : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d - 4| ≤ δ →
      IntegrableOn (density P k f (c.pow m a.val.1 a.val.2) s d) (orth (Fin m)) := by
    obtain ⟨δ, hδ, h⟩ := (hc a).integrable_near hShell (fun i => Or.inr (hb i))
    exact ⟨δ, hδ, fun d hd => integrable_density hShell (hc a).base hs (h d hd)⟩
  obtain ⟨δ, hδ, h⟩ := common_radius hnear
  let H (a : A) (x : Fin m → ℝ) :=
    density P k f (c.pow m a.val.1 a.val.2) s (4 - δ) x +
      density P k f (c.pow m a.val.1 a.val.2) s (4 + δ) x
  let C := boundConst c (P.vecs k ∘ f)
  refine ⟨δ, hδ, fun x => C * ∑ a : A, H a x, ?_, ?_⟩
  · have hminus : |4 - δ - 4| ≤ δ := by
      rw [show 4 - δ - 4 = -δ by ring, abs_neg, abs_of_pos hδ]
    have hplus : |4 + δ - 4| ≤ δ := by
      rw [show 4 + δ - 4 = δ by ring, abs_of_pos hδ]
    exact (integrable_finsetSum univ fun a _ =>
      (h a (4 - δ) hminus).add (h a (4 + δ) hplus)).const_mul C
  · intro d hd x hx
    obtain ⟨a, ha⟩ :=
      integrand_le_choice c p hden hp hν hmasks hShell (fun a => (hc a).base) s d hx
    have hU := detLine_pos hShell (hc a).base hx
    have hC : 0 ≤ C := by
      unfold C boundConst circuitConst
      exact mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
        (prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hends : density P k f (c.pow m a.val.1 a.val.2) s d x ≤ H a x :=
      density_le_endpoints hx hU (by linarith [(abs_le.mp hd).1])
        (by linarith [(abs_le.mp hd).2])
    have hsum : H a x ≤ ∑ a' : A, H a' x :=
      single_le_sum (f := fun a' : A => H a' x) (fun a' _ => by
        unfold H
        exact add_nonneg (density_nonneg _ _ _ hx hU.le) (density_nonneg _ _ _ hx hU.le))
        (mem_univ a)
    exact ha.trans (mul_le_mul_of_nonneg_left (hends.trans hsum) hC)

/-- The numerator of a label, or none, with circuits `cv` and `cw` for its two forms. -/
def NumOk (P : Prob) (k : ℕ) {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (den : ℕ)
    (cv cw : List (ℕ × ℕ)) : Option (Fin ((P.sec k).N + (P.sec k).M)) → Prop
  | none => cv = [] ∧ cw = []
  | some b => ((P.sec k).var b).a = 0 ∧ ((P.sec k).var b).b = 0 ∧
      ((P.sec k).var b).u.getD P.L 0 = 0 ∧ ((P.sec k).var b).v.getD P.L 0 = 0 ∧
      2 * wt cv = den ∧ 2 * wt cw = den ∧
      (∀ e ∈ cv, ∃ a, IsCirc (P.vecs k ∘ f) f (toVec P.L ((P.sec k).var b).u) a e.2) ∧
      ∀ e ∈ cw, ∃ a, IsCirc (P.vecs k ∘ f) f (toVec P.L ((P.sec k).var b).v) a e.2

/-- Zero extension retains exactly the quadratic forms of the selected lines. -/
private theorem label_form {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (z : ℝ)
    (x : Fin m → ℝ) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true) :
    ((P.sec k).form P.L z).Q (ext P k f x) = lineQ (P.vecs k ∘ f) x := by
  rw [ext, Q_extend, lineQ]
  exact sum_congr rfl fun i _ => congrArg (x i • ·) (Sec.form_line (hl i))

/-- A selected line has its external square as its constant at every parameter. -/
private theorem line_constant {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    (z : ℝ) (i : Fin m) (hb : ((P.sec k).var (f i)).b = 0)
    (ha : ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    P.masses k z (f i) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
  have h : (((P.sec k).var (f i)).a : ℝ) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
    simpa only [Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ℝ)) ha
  rw [Prob.masses_eq, hb, Int.cast_zero, zero_mul, add_zero, h]

/-- The Gaussian exponent reduces to the mass and Schur complement of the selected lines. -/
private theorem label_gauss {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N)
    (d z : ℝ) (x : Fin m → ℝ) (hsq : P.sq z = -z)
    (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hb : ∀ i, ((P.sec k).var (f i)).b = 0)
    (ha : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    let Q := lineQ (P.vecs k ∘ f) x
    let S := mass (P.vecs k ∘ f) x - schur Q
    ((P.sec k).form P.L z).gauss d (P.sq z) (ext P k f x) =
      (loopBlock Q).det ^ (-(d / 2)) * Real.exp (-S - (1 - z) * schur Q) := by
  have hm : ∑ j, ext P k f x j * ((P.sec k).form P.L z).m j =
      mass (P.vecs k ∘ f) x := by
    rw [ext, sum_extend_mul, mass]
    refine sum_congr rfl fun i _ => ?_
    change x i * P.masses k z (f i) = _
    rw [line_constant z i (hb i) (ha i), mul_comm]
  dsimp only
  rw [gauss, label_form f z x hl, hm, hsq, neg_div]
  congr 2
  ring

/-- The positive loop determinant gives a positive definite loop block and both exponent signs. -/
private theorem line_geometry {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ} {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (hdet : 0 < (loopBlock (lineQ u x)).det) :
    let Q := lineQ u x
    (loopBlock Q).PosDef ∧ 0 ≤ schur Q ∧ 0 ≤ mass u x - schur Q := by
  let Q := lineQ u x
  change 0 < (loopBlock Q).det at hdet
  change (loopBlock Q).PosDef ∧ 0 ≤ schur Q ∧ 0 ≤ mass u x - schur Q
  have hQ : Q.PosSemidef := by
    apply posSemidef_sum
    intro i _
    exact (posSemidef_vecMulVec_self_star (u i)).smul (hx i).le
  have hp : (loopBlock Q).PosDef :=
    (hQ.submatrix Fin.castSucc).posDef_iff_det_ne_zero.mpr hdet.ne'
  have hR : 0 ≤ schur Q := by
    have hsym : Q.IsSymm := isSymm_sum_vecMulVec u x
    apply nonneg_of_mul_nonneg_right _ hdet
    rw [det_loopBlock_mul_schur hsym hdet.ne']
    exact hQ.det_nonneg
  have hlast : Q (Fin.last L) (Fin.last L) = mass u x := by
    simp only [Q, lineQ, mass, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, pow_two]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨hp, hR, ?_⟩
  rw [schur, hlast, sub_sub_cancel]
  exact hp.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- Each circuit factor is nonnegative on positive parameters. -/
private theorem circ_nonneg {m N : ℕ} (f : Fin m ↪ Fin N) (den : ℕ)
    (cs : List (ℕ × ℕ)) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    0 ≤ circ f den cs x := by
  apply List.prod_nonneg
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  apply Real.rpow_nonneg
  refine sum_nonneg fun i _ => ?_
  split
  · exact inv_nonneg.mpr (hx i).le
  · exact le_rfl

/-- The two Gaussian pairing bounds control the numerator uniformly in dimension and square. -/
private theorem linear_numerator_le {a b d z T K C S : ℝ}
    (ha : |a| ≤ K * C) (hb : |b| ≤ K * S * C)
    (hd : |d - 4| ≤ 1) (hz : 0 ≤ 1 - z) (hzT : 1 - z ≤ T) :
    |d / 2 * a + -z * b| ≤ ((3 + max T 0) * K) * (1 + S) * C := by
  let B := 3 + max T 0
  have hB : 3 ≤ B := le_add_of_nonneg_right (le_max_right T 0)
  have hd' : |d / 2| ≤ B := by
    have h := abs_le.mp hd
    exact le_trans (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩ : |d / 2| ≤ 3) hB
  have hz' : |-z| ≤ B := by
    have hT : T ≤ max T 0 := le_max_left _ _
    have hT₀ : 0 ≤ max T 0 := le_max_right _ _
    dsimp only [B]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ |d / 2| * |a| + |-z| * |b| := by
      simpa only [abs_mul] using abs_add_le (d / 2 * a) (-z * b)
    _ ≤ B * (K * C) + B * (K * S * C) :=
      add_le_add (mul_le_mul hd' ha (abs_nonneg _) (by positivity))
        (mul_le_mul hz' hb (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The insertion is bounded by a constant times the circuits and the linear mass factor. -/
private theorem label_num_bound {P : Prob} {k m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (den : ℕ) (cv cw : List (ℕ × ℕ))
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (T : ℝ) (hden : 0 < den)
    (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hnum : NumOk P k f den cv cw b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Fin m → ℝ), (∀ i, 0 < x i) →
      let Q := lineQ (P.vecs k ∘ f) x
      let S := mass (P.vecs k ∘ f) x - schur Q
      (loopBlock Q).PosDef → 0 ≤ S →
      ∀ d z : ℝ, |d - 4| ≤ 1 → 0 ≤ 1 - z → 1 - z ≤ T → P.sq z = -z →
        |numFac P k b d z (ext P k f x)| ≤
          K * (1 + S) * circ f den (cv ++ cw) x := by
  cases b with
  | none =>
    obtain ⟨rfl, rfl⟩ := hnum
    refine ⟨1, zero_le_one, fun x _ _ hS d z _ _ _ _ => ?_⟩
    simpa [numFac, circ] using hS
  | some j =>
    obtain ⟨hja, hjb, hju, hjv, hcv, hcw, hv, hw⟩ := hnum
    let v := toVec P.L ((P.sec k).var j).u
    let w := toVec P.L ((P.sec k).var j).v
    have hv₀ : v (Fin.last P.L) = 0 := by
      simpa only [v, toVec, Fin.val_last, Int.cast_eq_zero] using hju
    have hw₀ : w (Fin.last P.L) = 0 := by
      simpa only [w, toVec, Fin.val_last, Int.cast_eq_zero] using hjv
    obtain ⟨K, hK⟩ := abs_numerator_le P.L m (P.sec k).N (P.vecs k ∘ f) f den cv cw v w
      hden hcv hcw hv₀ hw₀ hv hw
    refine ⟨(3 + max T 0) * max K 0, by positivity, ?_⟩
    intro x hx Q S hp hS d z hd hz hzT hsq
    let C := circ f den (cv ++ cw) x
    have hC : 0 ≤ C := circ_nonneg f den (cv ++ cw) hx
    obtain ⟨ha, hb⟩ := hK x hx hp
    have ha' : |loopPair Q v w| ≤ max K 0 * C :=
      ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC)
    have hb' : |BB (P.vecs k ∘ f) x v w| ≤ max K 0 * S * C :=
      (hb hS).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) hC)
    rw [numFac, insFac, label_form f z x hl, Sec.form_m, hja, hjb, hsq]
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
    exact linear_numerator_le ha' hb' hd hz hzT

/-- Half the decay absorbs the linear factor from the numerator. -/
private theorem linear_exp_le {S R z : ℝ} (hR : 0 ≤ R) (hz : 0 ≤ 1 - z) :
    (1 + S) * Real.exp (-S - (1 - z) * R) ≤ 2 * Real.exp (-((1 / 2) * S)) := by
  have h := Real.add_one_le_exp (S / 2)
  have hlin : 1 + S ≤ 2 * Real.exp (S / 2) := by linarith
  calc
    _ ≤ (2 * Real.exp (S / 2)) * Real.exp (-S - (1 - z) * R) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = 2 * Real.exp (S / 2 + (-S - (1 - z) * R)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      have := mul_nonneg hz hR
      linarith

/-- The factorial weight is nonnegative and bounded by the same powers without the factorials. -/
private theorem factorial_weight {m : ℕ} (p : Fin m → ℕ) (x : Fin m → ℝ)
    (hx : ∀ i, 0 < x i) :
    0 ≤ (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) ∧
      (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) ≤ ∏ i, x i ^ (p i - 1) := by
  have hnonneg (i : Fin m) : 0 ≤ x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹ := by
    have := hx i
    positivity
  refine ⟨prod_nonneg fun i _ => hnonneg i, prod_le_prod₀ (fun i _ => hnonneg i) ?_⟩
  intro i _
  have hi : (1 : ℝ) ≤ (p i - 1).factorial := by exact_mod_cast Nat.factorial_pos (p i - 1)
  have hpow := pow_nonneg (hx i).le (p i - 1)
  exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hi) hpow).trans_eq (mul_one _)

/-- Pointwise comparison after removing the factorials and absorbing the extra mass dependence. -/
private theorem density_product_le {A W N G K C M S R z : ℝ}
    (hA : 0 ≤ A) (hAW : A ≤ W) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hR : 0 ≤ R) (hz : 0 ≤ 1 - z)
    (hN : |N| ≤ K * (1 + S) * C) :
    |A * (N * (G * Real.exp (-S - (1 - z) * R)))| ≤
      (2 * K) * (W * G * M * C * Real.exp (-((1 / 2) * S))) := by
  let E := Real.exp (-S - (1 - z) * R)
  let E' := Real.exp (-((1 / 2) * S))
  have hW : 0 ≤ W := hA.trans hAW
  have hE : 0 < E := Real.exp_pos _
  have hE' : 0 < E' := Real.exp_pos _
  change |A * (N * (G * E))| ≤ (2 * K) * (W * G * M * C * E')
  simp only [abs_mul, abs_of_nonneg hA, abs_of_nonneg hG, abs_of_pos hE]
  calc
    _ ≤ W * ((K * (1 + S) * C) * (G * E)) :=
      mul_le_mul hAW (mul_le_mul_of_nonneg_right hN (mul_nonneg hG hE.le))
        (mul_nonneg (abs_nonneg _) (mul_nonneg hG hE.le)) hW
    _ = (K * (W * G * C)) * ((1 + S) * E) := by ring
    _ ≤ (K * (W * G * C)) * (2 * E') :=
      mul_le_mul_of_nonneg_left (linear_exp_le hR hz) (by positivity)
    _ = (2 * K) * (W * G * 1 * C * E') := by ring
    _ ≤ _ := by gcongr

/-- The common bound. The hypotheses are for the family on
the mass shell, `⟨L, -1, 0, secs⟩`; the label is for `⟨L, 0, -1, secs⟩`. -/
theorem exists_label_bound :
    ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  ∀ (k m : ℕ) (D : ℤ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (c : Cert) (cv cw : List (ℕ × ℕ))
    (T : ℝ), P₀.Shell k 0 D →
    (∀ i : Fin (P.sec k).N, ((P.sec k).var i).b = 0) → 0 < c.den → (∀ i, 1 ≤ p i) →
    (∀ i : Fin m, (c.ls.map (·.nu)).getD i 0 = c.den * p i) → c.cs = cv ++ cw →
    (∀ i : Fin m, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD L 0 ^ 2) →
    NumOk P k f c.den cv cw b → (∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true) →
    (∀ (g : Fin c.cs.length → Fin m) (e : Option (Fin m)),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, e = some i → IsElectron (P.vecs k ∘ f) i) → Conv0 P₀ k f (c.pow m g e)) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : (Fin m → ℝ) → ℝ, IntegrableOn h (orth (Fin m)) ∧
      ∀ d : ℝ, |d - 4| ≤ δ → ∀ z : ℝ, 0 ≤ 1 - z → 1 - z ≤ T → ∀ x ∈ orth (Fin m),
        |labDens P k f p b d z x| ≤ h x
 := by
  have hD := @exists_common_bound
  intro L secs P₀ P k m D f p b c cv cw T hs hb hden hp hpow hcs ha hnum hm hconv
  have hl : ∀ i, ((P.sec k).var (f i)).isLine L = true := fun i => hs.shell.line (f i)
  have hchoice (j : Fin c.cs.length) :
      ∃ i, (c.cs.getD j (0, 0)).2.testBit (f i) = true := by
    rw [List.getD_eq_getElem c.cs (0, 0) j.isLt]
    exact hm _ (List.getElem_mem _)
  classical
  choose g hg using hchoice
  have hbase := (hconv g none hg (by simp)).base
  obtain ⟨δ, hδ, h, hh, hbound⟩ :=
    hD P₀ k m D f p c (1 / 2) (by norm_num) hs hb hden hp hpow hm hconv
  obtain ⟨K, hK, hKnum⟩ := label_num_bound f c.den cv cw b T hden hl hnum
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x => (2 * K) * h x, hh.const_mul _, ?_⟩
  intro d hd z hz hzT x hx
  have hsq : P.sq z = -z := by norm_num [P, Prob.sq]
  have hx' := mem_orth.mp hx
  have hdet : 0 < (loopBlock (lineQ (P.vecs k ∘ f) x)).det := by
    rw [← label_form f 0 x hl]
    exact det_pos_zero hs hbase hx
  obtain ⟨hpd, hR, hS⟩ := line_geometry hx' hdet
  have hN := hKnum x hx' hpd hS d z (hd.trans (min_le_right _ _)) hz hzT hsq
  let Q := lineQ (P.vecs k ∘ f) x
  let M := mass (P.vecs k ∘ f) x
  have hmass : ∑ i, P.masses k 0 (f i) * x i = M := by
    exact sum_congr rfl fun i _ => by rw [line_constant 0 i (hb (f i)) (ha i)]
  have hM : 1 ≤ 1 + mass (P.vecs k ∘ f) x ^ ((c.up : ℝ) / c.den) := by
    apply le_add_of_nonneg_right
    exact Real.rpow_nonneg
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx' i).le) _
  have hmajor := hbound d (hd.trans (min_le_left _ _)) x hx
  change (∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-(d / 2)) *
    (1 + M ^ ((c.up : ℝ) / c.den)) * circ f c.den c.cs x *
    Real.exp (-((1 / 2) * ((∑ i, P.masses k 0 (f i) * x i) - schur Q))) ≤ h x at hmajor
  rw [hmass] at hmajor
  obtain ⟨hA, hAW⟩ := factorial_weight p x hx'
  rw [labDens, label_gauss f d z x hsq hl (fun i => hb (f i)) ha]
  have hG := Real.rpow_nonneg hdet.le (-(d / 2))
  have hC := circ_nonneg f c.den c.cs hx'
  rw [← hcs] at hN
  exact (density_product_le hA hAW hG hK hC hM hR hz hN).trans
    (mul_le_mul_of_nonneg_left hmajor (by positivity))

end

end QED.FourLoop.Ends

end
