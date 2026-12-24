/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkOne
import QED.ChainProof.SetECtNumLinkProj
import Mathlib.Tactic.FinCases

/-!
# The three-loop diagrams in the routing of the trace, and their factor

The vertices of `seDiag f j` are in the incoming-to-outgoing order. The photon `c` leaves the
electron line at its first vertex with momentum `k_c`, and the electron slot `i` has the momentum
of the segment `seTraceSlot j i` of `seTraceMomentum`. `value_seDiag` writes the graded value as the
integral of `linkIntegrand` in this routing.

`link_seDiag`: for each of the fifty diagrams `seDiag f j`, the soft Pauli projection of the
integrand at `ε = 0`, with loop momenta `m ℓ`, is `linkThreeK Q ℓ` times the fraction
`seCovNumerator f j / seCovDenominator f j` of the trace side at the momenta `ℓ`. Here
`linkThreeK = -e⁷ / ((2 π)¹² m⁶)` times the three photon factors `linkPhot`. The sign is
`(1/i)³ (i e)⁷ (1/i)⁶`: three photon lines, seven vertices and six electron propagators.

`seCtTrace_three`: the trace of the six propagators in dual numbers, which comes from the diagrams,
is the fraction without its photon denominators.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink QED.ChainProof.SetEEnum

namespace QED.ChainProof.SetEThree

/-- The photon line at each vertex; the value at the external photon is not used. -/
def tagThree (f : Fin 10) (j : Fin 5) (t : Fin 7) : Fin 3 :=
  seTracePhotonOrder f (j.succ.predAbove t)

/-- The denominator index of the electron slot `i`. -/
def segThree (f : Fin 10) (j : Fin 5) (i : Fin 6) : Fin 9 := seTraceSegmentOrder f (seTraceSlot j i)

/-- The electron slot that ends at the vertex `t`. -/
def slotThree (t : Fin 7) : Fin 6 := ⟨t.1 - 1, by omega⟩

/-- The coefficients of the loop momenta. -/
def rowThree (f : Fin 10) (j : Fin 5) : Line (seDiag f j) → Fin 3 → ℤ
  | .inl l => fun s => seTraceMomentumCoeffs f (segThree f j (slotThree l.1.1)) s.castSucc
  | .inr g => fun s => if s = tagThree f j g.1.1 then 1 else 0

/-- The coefficients of `p` and `p'`. -/
def extThree (f : Fin 10) (j : Fin 5) : Line (seDiag f j) → Fin 2 → ℤ
  | .inl l => if j.val < (slotThree l.1.1).val then ![0, 1] else ![1, 0]
  | .inr _ => ![0, 0]

/-- The open-line data of `seDiag f j`. -/
def openThree (f : Fin 10) (j : Fin 5) : OpenData (seDiag f j) 3 where
  ord := 1
  line i := ⟨⟨i.succ, fun h => Wick.VertexKind.noConfusion h⟩, by revert f j i; decide +kernel⟩
  phot c := ⟨seSlot7 (sePos j (seChord f c).1), by revert f j c; decide +kernel⟩
  x0 := seSlot7 (seExt j)
  tag := tagThree f j
  hκ _ h := Wick.VertexKind.noConfusion h
  h0 h := Wick.VertexKind.noConfusion h
  hcyc := by revert f j; decide +kernel
  hline := by revert f j; decide +kernel
  hhead _ := rfl
  htail := by revert f j; decide +kernel
  hout := by revert f j; decide +kernel
  hin := by revert f j; decide +kernel
  hphot := by revert f j; decide +kernel
  hx0 := by revert f j; decide +kernel
  hslot := by revert f j; decide +kernel
  htail' := by revert f j; decide +kernel
  hhead' := by revert f j; decide +kernel
  hcov := by revert f j; decide +kernel

theorem inflow_rowThree : ∀ f j t r, inflowZ (seDiag f j) (fun g => rowThree f j g r) t = 0 := by
  decide +kernel

theorem inflow_extThree : ∀ f j t r,
    inflowZ (seDiag f j) (fun g => extThree f j g r) t + extZ (seDiag f j) t r = 0 := by
  decide +kernel

theorem loopCount_seDiag : ∀ f j, loopCount (seDiag f j) = 3 := by
  simp only [loopCount_eq_card]; decide +kernel

/-- The determinant of three rows. -/
def det3 (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 -
    a 2 * b 1 * c 0

/-- The statement on the determinant for two given lines. -/
def DetOk (f : Fin 10) (j : Fin 5) (g g' : Line (seDiag f j)) : Prop :=
  ∀ g'', ¬ (IsChord g'' ∧ g.label ≠ g''.label ∧ g'.label ≠ g''.label) ∨
    det3 (rowThree f j g) (rowThree f j g') (rowThree f j g'') = 1 ∨
    det3 (rowThree f j g) (rowThree f j g') (rowThree f j g'') = -1

instance (f : Fin 10) (j : Fin 5) (g g' : Line (seDiag f j)) : Decidable (DetOk f j g g') :=
  inferInstanceAs (Decidable (∀ _, _))

theorem det_rowThree_aux : ∀ f j, ∀ g : Line (seDiag f j), ¬ IsChord g ∨ ∀ g',
    ¬ (IsChord g' ∧ g.label ≠ g'.label) ∨ DetOk f j g g' := by
  decide +kernel

theorem det_rowThree (f : Fin 10) (j : Fin 5) (e : Fin 3 → Line (seDiag f j))
    (he : Function.Injective e) (hc : ∀ r, IsChord (e r)) :
    IsUnit (Matrix.of fun r s => rowThree f j (e r) s).det := by
  have hl : ∀ r r', r ≠ r' → (e r).label ≠ (e r').label := fun r r' h h' =>
    h (he (QED.TwoLoop.Chord.label_injective h'))
  rw [Matrix.det_fin_three, Int.isUnit_iff]
  exact (((det_rowThree_aux f j (e 0)).resolve_left (not_not.2 (hc 0)) (e 1)).resolve_left
    (not_not.2 ⟨hc 1, hl 0 1 (by decide)⟩) (e 2)).resolve_left
      (not_not.2 ⟨hc 2, hl 0 2 (by decide), hl 1 2 (by decide)⟩)

/-- **The value of `seDiag f j` in the routing of the trace.** -/
theorem value_seDiag (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (f : Fin 10) (j : Fin 5) (n : ℕ) (p' p : Fin 4 → ℝ)
    (μ a b : Fin 4) :
    SetCPauli.clsVal P Φ D (seDiag f j) (fun _ => n) p' p μ a b =
      QED.TwoLoop.jointEnergyFirstIntegral 3 fun ℓ =>
        linkIntegrand (SetCLink.ctParamsLevel P Φ D n) (seDiag f j) (rowThree f j) (extThree f j) ℓ
          p' p μ a b :=
  clsVal_eq_integral P Φ D _ (openThree f j).hcyc n (loopCount_seDiag f j) (inflow_rowThree f j)
    (inflow_extThree f j) (det_rowThree f j) p' p μ a b

theorem ext_openThree : ∀ f j i, extThree f j (.inl ((openThree f j).line i)) =
    if decide (j.val < i.val) then ![0, 1] else ![1, 0] := by decide +kernel

theorem row_openThree : ∀ f j i s, rowThree f j (.inl ((openThree f j).line i)) s =
    seTraceMomentumCoeffs f (segThree f j i) s.castSucc := by decide +kernel

theorem row_openThree' : ∀ f j c s, rowThree f j (.inr ((openThree f j).phot c)) s =
    if s = c then 1 else 0 := by decide +kernel

/-- Every electron slot carries the external momentum once, and has unit mass. -/
theorem coeffs_segThree : ∀ f j i, seTraceMomentumCoeffs f (segThree f j i) 3 = 1 ∧
    seTraceMassSq f (segThree f j i) = 1 := by decide

/-- The first three denominators are the photon denominators. -/
theorem coeffs_photon : ∀ f (c : Fin 3) (r : Fin 4),
    seTraceMomentumCoeffs f (c.castLE (by decide)) r = (if r = c.castSucc then 1 else 0) ∧
      seTraceMassSq f (c.castLE (by decide)) = 0 := by decide

/-! ### The trace of the line in dual numbers -/

section Ring

variable {A : Type*} [Ring A]

/-- The ordered product of seven vertices and six slots. -/
def line13 (G : Fin 7 → A) (P : Fin 6 → A) : A :=
  G 6 * P 5 * G 5 * P 4 * G 4 * P 3 * G 3 * P 2 * G 2 * P 1 * G 1 * P 0 * G 0

theorem line13_eq (G : Fin 7 → A) (P : Fin 6 → A) :
    G 6 * (List.ofFn fun i : Fin 6 => P i * G i.castSucc).reverse.prod = line13 G P := by
  simp only [line13, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

theorem line13_smul [Algebra ℂ A] (G : Fin 7 → A) (P : Fin 6 → A) (x : Fin 6 → ℂ) :
    line13 G (fun i => x i • P i) = (∏ i, x i) • line13 G P := by
  simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul, Fin.prod_univ_six]
  congr 1
  ring

theorem line13_dual_fst (G : Fin 7 → A) (P : Fin 6 → DualNumber A) :
    (line13 (fun i => (TrivSqZeroExt.inl (G i) : DualNumber A)) P).fst =
      line13 G fun i => (P i).fst := by
  simp only [line13, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]

theorem line13_dual_snd (G : Fin 7 → A) (P : Fin 6 → DualNumber A) :
    (line13 (fun i => (TrivSqZeroExt.inl (G i) : DualNumber A)) P).snd =
      ∑ i, line13 G fun l => if l = i then (P l).snd else (P l).fst := by
  simp only [line13, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
    Fin.sum_univ_six]
  simp only [add_mul, mul_assoc, mul_zero, zero_mul, add_zero, zero_add, Fin.isValue,
    ite_true, Fin.reduceEq, ite_false]
  abel

end Ring

theorem slot_vertex : ∀ (j : Fin 5) (i : Fin 7), i.val ≠ j.val + 1 →
    (if h : i.val < j.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩ : Fin 6) =
      j.succ.predAbove i := by decide

theorem seTraceOpenLine_eq (f : Fin 10) (j : Fin 5) (r : Fin 3 → Fin 4) (μ : Fin 4)
    (P : Fin 6 → SeSpinMatrix) :
    seTraceOpenLine f j r μ P = line13 (seCtVertex (seTracePhotonOrder f) j r μ) P := by
  rw [← line13_eq]
  unfold seTraceOpenLine
  have hG : (fun i : Fin 7 => if i.val = j.val + 1 then gamma μ else
      let v : Fin 6 := if h : i.val < j.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
      gamma (r (seTracePhotonOrder f v))) = seCtVertex (seTracePhotonOrder f) j r μ := by
    funext i
    by_cases h : i.val = j.val + 1
    · simp only [seCtVertex, h, ite_true]
    · simp only [seCtVertex, h, ite_false, ← slot_vertex j i h]
  exact congrArg (fun G : Fin 7 → SeSpinMatrix =>
    G 6 * (List.ofFn fun i : Fin 6 => P i * G i.castSucc).reverse.prod) hG

theorem seCtLine_three (f : Fin 10) (j : Fin 5) (S : Fin 6 → SeCtDual) (r : Fin 3 → Fin 4)
    (μ : Fin 4) : seCtLine (seTracePhotonOrder f) j 1 S r μ =
      line13 (fun i => TrivSqZeroExt.inl (seCtVertex (seTracePhotonOrder f) j r μ i)) S := by
  rw [← line13_eq]
  simp only [seCtLine, Pi.one_apply, one_smul]
  rfl

theorem seTracePhotonContract_eq (F : (Fin 3 → Fin 4) → SeSpinMatrix) :
    seTracePhotonContract F = ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) • F r := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ (Fin 3 → Fin 4) :=
    ⟨fun x => ![x.1, x.2.1, x.2.2], fun r => (r 0, r 1, r 2), fun _ => rfl,
      fun r => by funext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, seTracePhotonContract, Fin.prod_univ_three]
  rfl

/-- **The trace of the six propagators is `seCovNumerator` over its electron denominators.** -/
theorem seCtTrace_three (f : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ) (q : Fin 6 → Fin 4 → ℂ)
    (hq : ∀ i, q i = seTraceMomentum f k₁ k₂ k₃ (seTraceSegmentOrder f (seTraceSlot j i)))
    (hd : ∀ i, dotV (q i) (q i) + 1 = seTraceElectronDen f j k₁ k₂ k₃ i)
    (hD : ∀ i, seTraceElectronDen f j k₁ k₂ k₃ i ≠ 0) :
    seCtTrace (seTracePhotonOrder f) j 1 (fun i a => seCtProp (seCtCoeff j i) (q i) a) =
      seCovNumerator f j k₁ k₂ k₃ / (∏ i, seTraceElectronDen f j k₁ k₂ k₃ i) ^ 2 := by
  set D := seTraceElectronDen f j k₁ k₂ k₃ with hDdef
  set N := seTraceElectronNum f j k₁ k₂ k₃ with hNdef
  have hP : ∏ i, D i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hD i
  have h1 : ∀ i a, (seCtProp (seCtCoeff j i) (q i) a).fst = (D i)⁻¹ • N i := fun i a => by
    rw [← hd, hNdef]
    simp only [seTraceElectronNum, ← hq]
    rfl
  have h2 : ∀ i a, (seCtProp (seCtCoeff j i) (q i) a).snd =
      (seTraceDerivativeCoeff j i * (D i)⁻¹ ^ 2) • (N i * gamma a.succ * N i) := fun i a => by
    have hc : seTraceDerivativeCoeff j i = -seCtCoeff j i := by
      unfold seTraceDerivativeCoeff seCtCoeff
      split_ifs <;> ring
    change -(seCtCoeff j i • ((seCtProp (seCtCoeff j i) (q i) a).fst * gamma a.succ *
      (seCtProp (seCtCoeff j i) (q i) a).fst)) = _
    rw [h1, hc]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← neg_smul]
    congr 1
    ring
  have hV : ∀ μ, (seCtContract (seTracePhotonOrder f) j 1
      (fun i => seCtProp (seCtCoeff j i) (q i) 0) μ).fst = ((∏ i, D i) ^ 2)⁻¹ •
        ((∏ i, D i) • seTracePhotonContract fun r => seTraceOpenLine f j r μ N) := fun μ => by
    rw [smul_smul, seTracePhotonContract_eq, Finset.smul_sum]
    simp only [seCtContract, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [seCtLine_three, line13_dual_fst]
    simp only [h1]
    rw [line13_smul, seTraceOpenLine_eq, smul_comm, Finset.prod_inv_distrib]
    congr 1
    field_simp
  have hW : ∀ a μ, (seCtContract (seTracePhotonOrder f) j 1
      (fun i => seCtProp (seCtCoeff j i) (q i) a) μ).snd = ((∏ i, D i) ^ 2)⁻¹ •
        seTracePhotonContract fun r => ∑ i : Fin 6,
          (seTraceDerivativeCoeff j i * ∏ l ∈ Finset.univ.erase i, D l) •
            seTraceOpenLine f j r μ (fun l =>
              if l = i then N l * gamma a.succ * N l else N l) := fun a μ => by
    rw [seTracePhotonContract_eq, Finset.smul_sum]
    simp only [seCtContract, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [seCtLine_three, line13_dual_snd, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (fun l => if l = i then (seCtProp (seCtCoeff j l) (q l) a).snd
        else (seCtProp (seCtCoeff j l) (q l) a).fst) = fun l =>
        ((if l = i then seTraceDerivativeCoeff j i * (D i)⁻¹ else 1) * (D l)⁻¹) •
          (if l = i then N l * gamma a.succ * N l else N l) := by
      funext l
      by_cases h : l = i
      · subst h
        simp only [ite_true, h2]
        congr 1
        ring
      · simp only [h, ite_false, h1, one_mul]
    rw [h3, line13_smul, seTraceOpenLine_eq, smul_smul, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_inv_distrib,
      ← Finset.mul_prod_erase _ D (Finset.mem_univ i)]
    simp only [Finset.mem_univ, ite_true]
    congr 1
    have h4 : ∏ l ∈ Finset.univ.erase i, D l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hD l
    have h5 := hD i
    field_simp
  unfold seCtTrace
  simp only [hV, hW]
  rw [SetECtNumLink.seCovPauliValue_smul, div_eq_inv_mul]
  rfl

/-- The factor of the three-loop diagrams, for the photon momenta `m ℓ₀`, `m ℓ₁`, `m ℓ₂`. -/
noncomputable def linkThreeK (Q : Params) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  -(Q.e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 * (Q.m : ℂ) ^ 6)⁻¹ * ∏ c, linkPhot Q (ℓ c)

/-- The factors of the three-loop diagrams combine to `linkThreeK`. -/
theorem threeK_eq (Q : Params) (hm : Q.m ≠ 0) (ℓ : Fin 3 → Fin 4 → ℝ)
    (hk : ∀ c, dotV (cx (ℓ c)) (cx (ℓ c)) ≠ 0) :
    (((2 * Real.pi) ^ (4 * 3) : ℝ) : ℂ)⁻¹ *
        (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ c)) * ((I * Q.e) ^ 7 * propB Q ^ 6) =
      linkThreeK Q ℓ * (∏ c, dotV (cx (ℓ c)) (cx (ℓ c)))⁻¹ := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  have hI : (1 / I) ^ 9 * I ^ 7 = -1 := by
    rw [one_div, inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ I_ne_zero)]
    linear_combination (I ^ 7) * I_sq
  trans ((1 / I) ^ 9 * I ^ 7) * ((Q.e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 * (Q.m : ℂ) ^ 6)⁻¹ *
    ∏ c, photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ c))
  · simp only [propB, Fin.prod_univ_three, ofReal_pow, ofReal_mul, ofReal_ofNat, mul_inv]
    generalize I = y
    ring
  · rw [hI, linkThreeK]
    simp only [linkPhot, Fin.prod_univ_three]
    field_simp

/-- The momentum of the electron slot `i`, in units of the mass. -/
def elThree (f : Fin 10) (j : Fin 5) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 6) : Fin 4 → ℝ :=
  restU + ∑ s, rowThree f j (.inl ((openThree f j).line i)) s • ℓ s

/-- The slot momenta are those of the trace side. -/
theorem cx_elThree (f : Fin 10) (j : Fin 5) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 6) :
    cx (elThree f j ℓ i) = seTraceMomentum f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2))
      (seTraceSegmentOrder f (seTraceSlot j i)) := by
  have h3 := (coeffs_segThree f j i).1
  unfold segThree at h3
  unfold elThree seTraceMomentum
  rw [← cx_restU]
  funext μ
  simp only [row_openThree, segThree, Fin.sum_univ_three, Fin.sum_univ_four, h3, cx, Pi.add_apply,
    ← Int.cast_smul_eq_zsmul ℝ, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [one_mul]
  exact add_comm (restU μ : ℂ) _

theorem den_elThree (f : Fin 10) (j : Fin 5) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 6) :
    dotV (cx (elThree f j ℓ i)) (cx (elThree f j ℓ i)) + 1 =
      seTraceElectronDen f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) i := by
  have h := (coeffs_segThree f j i).2
  unfold segThree at h
  simp only [seTraceElectronDen, seTraceDen, h, ← cx_elThree, Int.cast_one]

theorem den_photon (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) (c : Fin 3) :
    seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) (c.castLE (by decide)) =
      dotV (cx (ℓ c)) (cx (ℓ c)) := by
  have h : seTraceMomentum f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) (c.castLE (by decide)) =
      cx (ℓ c) := by
    unfold seTraceMomentum
    simp only [(coeffs_photon f c _).1]
    fin_cases c <;> simp
  simp only [seTraceDen, h, (coeffs_photon f c 0).2, Int.cast_zero, add_zero]

/-- **The factor of the three-loop diagrams**, for all ten families and all five insertions. -/
theorem link_seDiag (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (f : Fin 10) (j : Fin 5)
    (ℓ : Fin 3 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (ℓ c)) (cx (ℓ c)) ≠ 0)
    (hD : ∀ i, seTraceElectronDen f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) i ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seDiag f j) (rowThree f j) (extThree f j) fun s => Q.m • ℓ s) =
      linkThreeK Q ℓ * (seCovNumerator f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) /
        seCovDenominator f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2))) := by
  have hcoef : ∀ i : Fin 6, ((OpenData.coef (decide (j.val < i.val)) : ℝ) : ℂ) =
      seCtCoeff j i := fun i => by
    rcases le_or_gt i.val j.val with h | h
    · simp [OpenData.coef, seCtCoeff, h, not_lt.2 h]
    · simp [OpenData.coef, seCtCoeff, h, not_le.2 h]
  have hlab : ∀ (r : Fin 3 → Fin 4) (μ : Fin 4) (i : Fin 7),
      gamma ((openThree f j).lab μ r i) = seCtVertex (seTracePhotonOrder f) j r μ i := by
    intro r μ i
    have hx : i = (openThree f j).x0.1 ↔ i.val = j.val + 1 := by
      change i = seExt j ↔ _
      simp [seExt, Fin.ext_iff]
    unfold OpenData.lab seCtVertex
    by_cases h : i.val = j.val + 1
    · rw [ite_eq_left (hx.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hx.1 h), ite_eq_right h]; rfl
  rw [(openThree f j).linkProj_eq_seCtTrace Q hm hε (rowThree f j) (extThree f j) ℓ
    (fun i => decide (j.val < i.val)) (elThree f j ℓ) ℓ (ext_openThree f j) (fun _ => rfl)
    (fun _ => rfl) (fun c => by simp [row_openThree'])
    (fun i => by rw [den_elThree]; exact hD i) (seTracePhotonOrder f) j 1
    (fun i a => seCtProp (seCtCoeff j i) (cx (elThree f j ℓ i)) a) ((I * Q.e) ^ 7 * propB Q ^ 6)
    fun a μ r => ?_, threeK_eq Q hm ℓ hk,
    seCtTrace_three f j _ _ _ _ (cx_elThree f j ℓ) (den_elThree f j ℓ) hD, mul_assoc]
  · congr 1
    unfold seCovDenominator
    dsimp only
    rw [show seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) 0 = _ from den_photon f ℓ 0,
      show seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) 1 = _ from den_photon f ℓ 1,
      show seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) 2 = _ from den_photon f ℓ 2,
      ← Fin.prod_univ_three fun c => dotV (cx (ℓ c)) (cx (ℓ c)), inv_mul_eq_div, div_div,
      mul_comm (_ ^ 2)]
  · have hG : ∀ (i : Fin 7) c q, vtxD Q (gauges 7 i) ((openThree f j).lab μ r i) c q a =
        (I * Q.e) • TrivSqZeroExt.inl (seCtVertex (seTracePhotonOrder f) j r μ i) :=
      fun i c q => by
        rw [vtxD_of_isWeight (Or.inl ⟨rfl, rfl⟩ : IsWeight Q (gauges 7 i) 1), one_smul, hlab]
    rw [seCtLine_three]
    unfold OpenData.dualLine
    simp only [hcoef]
    change dualProd 6 (fun i : Fin 7 => vtxD Q (gauges 7 i) ((openThree f j).lab μ r i) _ _ a)
      (fun i => propB Q • seCtProp (seCtCoeff j i) (cx (elThree f j ℓ i)) a) = _
    simp only [hG]
    change line13 (fun i : Fin 7 => (I * Q.e) • (TrivSqZeroExt.inl
      (seCtVertex (seTracePhotonOrder f) j r μ i) : SeCtDual))
      (fun i => propB Q • seCtProp (seCtCoeff j i) (cx (elThree f j ℓ i)) a) = _
    simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

end QED.ChainProof.SetEThree

end
