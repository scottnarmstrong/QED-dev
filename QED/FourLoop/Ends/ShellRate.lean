/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LabelLimit
public import QED.FourLoop.Ends.Laplace
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The rate of the limit of a label at the mass shell

The external square is `-(1 - t)`.

* `exists_shell_rate`: the limit for `d → 4` of a label that converges on the mass shell is
  analytic for `t > 0`, and it has a rate at `t = 0`, with all derivatives.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- `F t` is the limit of the label `κ` for `d → 4` and `z → 1 - t`. -/
def IsLim (P : Prob) (K κ : ℕ) (F : ℝ → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun q : ℝ × ℝ => P.packVal K q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] (1 - t))
    (𝓝 ((F t : ℝ) : ℂ))

/-- Decode the numerator index and its digits, and verify the two lists of circuits. -/
private theorem checked_num_shell {P : Prob} {k R κ : ℕ} {e : Lab}
    (hc : (e.cert (P.sec k) P.L κ).ok P.L R = true)
    (hn : numOk (P.sec k) P.L κ e = true)
    (hb0 : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) :
    ∃ b : Option (Fin ((P.sec k).N + (P.sec k).M)),
      NumOk P k (lineEmb (P.sec k) κ) e.den (masks e.cv) (masks e.cw) b ∧
      (∀ i, b = some i → (P.sec k).N ≤ (i : ℕ)) ∧
      ∀ i : Fin ((P.sec k).N + (P.sec k).M), (P.sec k).N ≤ (i : ℕ) →
        dgt κ i = if b = some i then 5 else 6 := by
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, Nat.beq_eq] at hn
    refine ⟨none, ?_, by simp, fun i hi => ?_⟩
    · simp [NumOk, masks, hn.1.1, hn.1.2]
    · have h := hn.2 (i - (P.sec k).N) (by have := i.isLt; omega)
      rwa [show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i from by omega] at h
  | some n =>
    simp only [numOk, he, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
      Bool.cond_eq_ite, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hn
    have hN : (P.sec k).N ≤ n := by tauto
    have hK : n < (P.sec k).N + (P.sec k).M := by tauto
    let b : Fin ((P.sec k).N + (P.sec k).M) := ⟨n, hK⟩
    have hcv : circOk (P.sec k) P.L e.den ((P.sec k).var n).u e.cv = true := by tauto
    have hcw : circOk (P.sec k) P.L e.den ((P.sec k).var n).v e.cw = true := by tauto
    have hv := checked_circuits (lineEmb (P.sec k) κ) hcv fun a ha =>
      (cert_circuit hc (List.mem_append_left _ ha)).1
    have hw := checked_circuits (lineEmb (P.sec k) κ) hcw fun a ha =>
      (cert_circuit hc (List.mem_append_right _ ha)).1
    refine ⟨some b, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have ha : ((P.sec k).var b).a = 0 := by change ((P.sec k).var n).a = 0; tauto
      have hu : ((P.sec k).var b).u.getD P.L 0 = 0 := by
        change ((P.sec k).var n).u.getD P.L 0 = 0
        tauto
      have hv' : ((P.sec k).var b).v.getD P.L 0 = 0 := by
        change ((P.sec k).var n).v.getD P.L 0 = 0
        tauto
      exact ⟨ha, hb0 b, hu, hv', hv.1, hw.1, hv.2, hw.2⟩
    · exact Option.some.inj hi ▸ (show (P.sec k).N ≤ (b : ℕ) from hN)
    · have hd : ∀ a < (P.sec k).M, dgt κ ((P.sec k).N + a) =
          (if (P.sec k).N + a = n then 5 else 6) := by
        tauto
      have h := hd (i - (P.sec k).N) (by have := i.isLt; omega)
      rw [show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i from by omega] at h
      simpa [b, Fin.ext_iff, eq_comm] using h

/-- Zero extension retains exactly the quadratic forms of the selected lines. -/
theorem label_form {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (z : ℝ)
    (x : Fin m → ℝ) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true) :
    ((P.sec k).form P.L z).Q (ext P k f x) = lineQ (P.vecs k ∘ f) x := by
  rw [ext, Q_extend, lineQ]
  exact sum_congr rfl fun i _ => congrArg (x i • ·) (Sec.form_line (hl i))

/-- A selected line has its external square as its constant at every parameter. -/
theorem line_constant {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    (z : ℝ) (i : Fin m) (hb : ((P.sec k).var (f i)).b = 0)
    (ha : ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    P.masses k z (f i) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
  have h : (((P.sec k).var (f i)).a : ℝ) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
    simpa only [Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ℝ)) ha
  rw [Prob.masses_eq, hb, Int.cast_zero, zero_mul, add_zero, h]

/-- The positive loop determinant gives a positive definite loop block and both exponent signs. -/
theorem line_geometry {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ} {x : Fin m → ℝ}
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

/-- The factorial weight is nonnegative and bounded by the same powers without the factorials. -/
theorem factorial_weight {m : ℕ} (p : Fin m → ℕ) (x : Fin m → ℝ)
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

/-- Pairing with the inverse loop block is measurable for measurable vectors. -/
theorem measurable_loopPairing {L : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {Q : X → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Continuous Q)
    {a c : X → (Fin L → ℝ)}
    (ha : ∀ i, Measurable fun x => a x i) (hc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x => a x ⬝ᵥ (loopBlock (Q x))⁻¹ *ᵥ c x := by
  have hb := hQ.matrix_submatrix Fin.castSucc Fin.castSucc
  have hi (i j : Fin L) : Measurable fun x => (loopBlock (Q x))⁻¹ i j := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hb.matrix_det.measurable.inv.mul (hb.matrix_adjugate.matrix_elem i j).measurable
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (ha i).mul (Finset.measurable_sum _ fun j _ => (hi i j).mul (hc j))

/-- The constant and linear coefficients of the numerator in the Laplace parameter. -/
private def numeratorCoeffs (P : Prob) (k : ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M)))
    (Q : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ) : ℝ × ℝ :=
  match b with
  | none => (1, 0)
  | some j =>
      let v := toVec P.L ((P.sec k).var j).u
      let w := toVec P.L ((P.sec k).var j).v
      let c := centerVal Q v * centerVal Q w
      (2 * loopPair Q v w - c, c)

/-- The quadratic form varies linearly and continuously with the line parameters. -/
private theorem continuous_lineQ {L m : ℕ} (u : Fin m → Fin (L + 1) → ℝ) :
    Continuous (lineQ u) := by
  unfold lineQ
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

/-- The Schur complement is measurable, including on singular loop blocks. -/
private theorem measurable_schur {L m : ℕ} (u : Fin m → Fin (L + 1) → ℝ) :
    Measurable (fun x => schur (lineQ u x)) := by
  have hQ := continuous_lineQ u
  have hcol (i : Fin L) : Measurable fun x => lineQ u x i.castSucc (Fin.last L) :=
    (hQ.matrix_elem _ _).measurable
  exact (hQ.matrix_elem _ _).measurable.sub (measurable_loopPairing hQ hcol hcol)

/-- Both affine numerator coefficients are measurable in the line parameters. -/
private theorem measurable_coeffs {P : Prob} {k m : ℕ}
    (u : Fin m → Fin (P.L + 1) → ℝ) (b : Option (Fin ((P.sec k).N + (P.sec k).M))) :
    Measurable (fun x => (numeratorCoeffs P k b (lineQ u x)).1) ∧
    Measurable (fun x => (numeratorCoeffs P k b (lineQ u x)).2) := by
  cases b with
  | none => exact ⟨measurable_const, measurable_const⟩
  | some j =>
    let v := toVec P.L ((P.sec k).var j).u
    let w := toVec P.L ((P.sec k).var j).v
    have hQ := continuous_lineQ u
    have hp : Measurable fun x => loopPair (lineQ u x) v w :=
      measurable_loopPairing hQ (fun _ => measurable_const) (fun _ => measurable_const)
    have hc (v : Fin (P.L + 1) → ℝ) : Measurable fun x => centerVal (lineQ u x) v :=
      measurable_const.sub (measurable_loopPairing hQ (fun _ => measurable_const)
        (fun _ => (hQ.matrix_elem _ _).measurable))
    have hprod := (hc v).mul (hc w)
    exact ⟨(measurable_const.mul hp).sub hprod, hprod⟩

/-- The factorial and determinant weight is measurable. -/
private theorem measurable_wgt {L m : ℕ} (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) :
    Measurable (wgt u p) := by
  unfold wgt
  have hdet : Measurable fun x => (loopBlock (lineQ u x)).det :=
    ((continuous_lineQ u).matrix_submatrix _ _).matrix_det.measurable
  exact (Finset.measurable_prod _ fun i _ =>
    ((measurable_pi_apply i).pow_const _).mul measurable_const).mul (hdet.pow_const _)

/-- At dimension four the label density is the Laplace kernel. -/
private theorem density_eq_kernel {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N)
    (p : Fin m → ℕ) (b : Option (Fin ((P.sec k).N + (P.sec k).M)))
    {den : ℕ} {cv cw : List (ℕ × ℕ)} (hnum : NumOk P k f den cv cw b)
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2)
    (t : ℝ) (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) :
    let u := P.vecs k ∘ f
    let Q := lineQ u x
    let a := numeratorCoeffs P k b Q
    labDens P k f p b 4 (1 - t) x =
      (wgt u p x * a.1 + t * (wgt u p x * a.2)) *
        Real.exp (-(mass u x - schur Q) - t * schur Q) := by
  have h := labDens_eq P k m f p t x hs₀ hs₁ hx hl hm
  cases b with
  | none => simpa only [numeratorCoeffs, mul_one, mul_zero, add_zero] using h.1
  | some j =>
    dsimp only [numeratorCoeffs]
    rw [h.2 j hnum.1 hnum.2.1]
    ring

/-- Both coefficients are bounded by the circuit product and the linear mass factor. -/
private theorem numerator_coeffs_le {P : Prob} {k m den : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (cv cw : List (ℕ × ℕ))
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (hden : 0 < den)
    (hnum : NumOk P k f den cv cw b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      let u := P.vecs k ∘ f
      let Q := lineQ u x
      let S := mass u x - schur Q
      let a := numeratorCoeffs P k b Q
      (loopBlock Q).PosDef → 0 ≤ S →
      |a.1| + |a.2| ≤ K * (1 + S) * circ f den (cv ++ cw) x := by
  cases b with
  | none =>
    obtain ⟨rfl, rfl⟩ := hnum
    refine ⟨1, zero_le_one, fun x _ _ hS => ?_⟩
    simpa [numeratorCoeffs, circ] using (le_add_of_nonneg_right hS : (1 : ℝ) ≤ 1 + _)
  | some j =>
    obtain ⟨_, _, hju, hjv, hcv, hcw, hv, hw⟩ := hnum
    let v := toVec P.L ((P.sec k).var j).u
    let w := toVec P.L ((P.sec k).var j).v
    have hv₀ : v (Fin.last P.L) = 0 := by
      simpa only [v, toVec, Fin.val_last, Int.cast_eq_zero] using hju
    have hw₀ : w (Fin.last P.L) = 0 := by
      simpa only [w, toVec, Fin.val_last, Int.cast_eq_zero] using hjv
    let u := P.vecs k ∘ f
    obtain ⟨K, hK⟩ := abs_numerator_le P.L m (P.sec k).N u f den cv cw v w
      hden hcv hcw hv₀ hw₀ hv hw
    refine ⟨2 * max K 0, by positivity, ?_⟩
    intro x hx
    let Q := lineQ u x
    let S := mass u x - schur Q
    let C := circ f den (cv ++ cw) x
    let B := BB u x v w
    change (loopBlock Q).PosDef → 0 ≤ S →
      |2 * loopPair Q v w - B| + |B| ≤ 2 * max K 0 * (1 + S) * C
    intro hpd hS
    have hC : 0 ≤ C := circ_nonneg f den (cv ++ cw) hx
    obtain ⟨ha, hb⟩ := hK x hx hpd
    have ha' : |loopPair Q v w| ≤ max K 0 * C :=
      ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC)
    have hb' : |B| ≤ max K 0 * S * C :=
      (hb hS).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) hC)
    have htri := abs_add_le (2 * loopPair Q v w) (-B)
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    calc
      _ ≤ (2 * |loopPair Q v w| + |B|) + |B| := add_le_add htri le_rfl
      _ ≤ (2 * (max K 0 * C) + max K 0 * S * C) + max K 0 * S * C :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha' (by norm_num)) hb') hb'
      _ = _ := by ring

/-- Half the exponential decay absorbs the linear mass factor. -/
private theorem linear_decay_le (S : ℝ) :
    (1 + S) * Real.exp (-S) ≤ 2 * Real.exp (-(1 / 2 * S)) := by
  have he := Real.add_one_le_exp (S / 2)
  have hlin : 1 + S ≤ 2 * Real.exp (S / 2) := by linarith
  calc
    _ ≤ (2 * Real.exp (S / 2)) * Real.exp (-S) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The full fractional moment is bounded by the density with half the decay. -/
private theorem moment_le {W V A B K C R M S a : ℝ}
    (hW : 0 ≤ W) (hWV : W ≤ V) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hRM : R ≤ M) (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hnum : |A| + |B| ≤ K * (1 + S) * C) :
    (|W * A| + |W * B|) * (1 + R ^ a) * Real.exp (-S) ≤
      (2 * K) * (V * (1 + M ^ a) * C * Real.exp (-(1 / 2 * S))) := by
  have hV := hW.trans hWV
  have hM := hR.trans hRM
  have hpow : 1 + R ^ a ≤ 1 + M ^ a := add_le_add le_rfl (Real.rpow_le_rpow hR hRM ha)
  rw [abs_mul, abs_mul, abs_of_nonneg hW, ← mul_add]
  calc
    _ ≤ V * (K * (1 + S) * C) * (1 + M ^ a) * Real.exp (-S) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hWV hnum (by positivity) hV) hpow
          (by positivity) (by positivity)) (Real.exp_pos _).le
    _ = (K * (V * (1 + M ^ a) * C)) * ((1 + S) * Real.exp (-S)) := by ring
    _ ≤ (K * (V * (1 + M ^ a) * C)) * (2 * Real.exp (-(1 / 2 * S))) :=
      mul_le_mul_of_nonneg_left (linear_decay_le S) (by positivity)
    _ = _ := by ring

/-- A fractional moment dominates the analytic envelope on each bounded positive interval. -/
private theorem analytic_lap_of_moment {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A B S R h : X → ℝ} {a : ℝ}
    (hA : Measurable A) (hB : Measurable B) (hS : Measurable S) (hR : Measurable R)
    (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x) (hh : Integrable h μ)
    (hdom : ∀ᵐ x ∂μ, (|A x| + |B x|) * (1 + R x ^ a) * Real.exp (-(S x)) ≤ h x) :
    AnalyticOnNhd ℝ (lap μ A B S R) (Set.Ioi 0) := by
  intro t ht
  let T := max 1 (t + 1)
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have htT : t < T := (lt_add_of_pos_right t zero_lt_one).trans_le (le_max_right _ _)
  have hb : ∀ r ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x ∂μ,
      (|A x| + r * |B x|) * Real.exp (-S x - r * R x / 2) ≤ r ^ (0 : ℝ) * (T * h x) := by
    intro r hr
    filter_upwards [hR₀, hdom] with x hx hxm
    have hr₀ : 0 ≤ r := hr.1.le
    have hcoeff : |A x| + r * |B x| ≤ T * (|A x| + |B x|) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hT)
        (mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg _))
    have hexp : Real.exp (-S x - r * R x / 2) ≤ Real.exp (-S x) :=
      Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (mul_nonneg hr₀ hx) (by norm_num)))
    have hm : |A x| + |B x| ≤ (|A x| + |B x|) * (1 + R x ^ a) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hx a))
    rw [Real.rpow_zero, one_mul]
    calc
      _ ≤ (T * (|A x| + |B x|)) * Real.exp (-S x) :=
        mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)
      _ ≤ T * ((|A x| + |B x|) * (1 + R x ^ a) * Real.exp (-S x)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le) hT₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hxm hT₀
  exact (lap_bound X _ μ A B S R (fun x => T * h x) (Set.Ioo 0 T) 0 hA hB hS hR
    isOpen_Ioo (fun _ hr => hr.1) hR₀ (hh.const_mul T) hb).1 t ⟨ht, htT⟩

/-- The shell and its selected basis provide the Gaussian geometry on the positive orthant. -/
private theorem label_geometry {P : Prob} {k m : ℕ} {D : ℤ} (f : Fin m ↪ Fin (P.sec k).N)
    (hs : P.Shell k 0 D) (hbase : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q)
    (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
    let u := P.vecs k ∘ f
    (loopBlock (lineQ u x)).PosDef ∧ 0 ≤ schur (lineQ u x) ∧
      0 ≤ mass u x - schur (lineQ u x) := by
  have hdet : 0 < (loopBlock (lineQ (P.vecs k ∘ f) x)).det := by
    rw [← label_form f 0 x (fun i => hs.shell.line (f i))]
    exact det_pos_zero hs hbase hx
  exact line_geometry (mem_orth.mp hx) hdet

/-- The relative powers at dimension four bound the weighted numerator's fractional moment. -/
private theorem label_moment_le {P : Prob} {k m den : ℕ}
    {f : Fin m ↪ Fin (P.sec k).N} {p : Fin m → ℕ}
    {b : Option (Fin ((P.sec k).N + (P.sec k).M))}
    {cs : List (ℕ × ℕ)} {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) :
    let u := P.vecs k ∘ f
    let Q := lineQ u x
    let S := mass u x - schur Q
    let R := schur Q
    let A := (numeratorCoeffs P k b Q).1
    let B := (numeratorCoeffs P k b Q).2
    (loopBlock Q).PosDef → 0 ≤ R → 0 ≤ S → |A| + |B| ≤ K * (1 + S) * circ f den cs x →
      (|wgt u p x * A| + |wgt u p x * B|) * (1 + R ^ a) * Real.exp (-S) ≤
        (2 * K) * ((∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-2 : ℝ) *
          (1 + mass u x ^ a) * circ f den cs x * Real.exp (-(1 / 2 * S))) := by
  intro u Q S R A B hpd hR hS hnum
  obtain ⟨hW, hWV⟩ := factorial_weight p x hx
  have hG := Real.rpow_nonneg hpd.det_pos.le (-2 : ℝ)
  exact moment_le (mul_nonneg hW hG) (mul_le_mul_of_nonneg_right hWV hG) hK
    (circ_nonneg f den cs hx) hR (sub_nonneg.mp hS) hS ha hnum

/-- The certified density has the Laplace moment needed for analyticity and the endpoint rates. -/
private theorem label_lap_properties :
  ∀ (L : ℕ) (secs : List Sec),
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  ∀ (k m : ℕ) (D : ℤ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (c : Cert) (cv cw : List (ℕ × ℕ)),
    P₀.Shell k 0 D → (∀ i : Fin (P.sec k).N, ((P.sec k).var i).b = 0) →
    0 < c.den → 0 < c.up → c.up ≤ c.den → (∀ i, 1 ≤ p i) →
    (∀ i : Fin m, (c.ls.map (·.nu)).getD i 0 = c.den * p i) → c.cs = cv ++ cw →
    (∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD L 0 ^ 2) →
    NumOk P k f c.den cv cw b → (∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true) →
    (∀ (g : Fin c.cs.length → Fin m) (e : Option (Fin m)),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, e = some i → IsElectron (P.vecs k ∘ f) i) → Conv0 P₀ k f (c.pow m g e)) →
    (∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) →
    let F := fun t => ∫ x in orth (Fin m), labDens P k f p b 4 (1 - t) x
    let a := (c.up : ℝ) / c.den
    AnalyticOnNhd ℝ F (Set.Ioi 0) ∧
      (∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t - F 0| ≤ C * t ^ a) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |theta^[n] F t| ≤ C * t ^ a := by
  intro L secs P₀ P k m D f p b c cv cw hs hb hden hup hu hp hpow hcs hma hnum hm hconv hbase F a
  let u := P.vecs k ∘ f
  let μ := (volume : Measure (Fin m → ℝ)).restrict (orth (Fin m))
  let N := fun x => numeratorCoeffs P k b (lineQ u x)
  let A := fun x => wgt u p x * (N x).1
  let B := fun x => wgt u p x * (N x).2
  let R := fun x => schur (lineQ u x)
  let S := fun x => mass u x - R x
  have hor : ∀ᵐ x ∂μ, x ∈ orth (Fin m) := ae_restrict_mem measurableSet_orth
  have hgeo := label_geometry (P := P₀) f hs hbase
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hup) (Nat.cast_pos.mpr hden)
  have ha₁ : a ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr hden)).mpr (by simpa using hu)
  have hmass (x : Fin m → ℝ) : ∑ i, P₀.masses k 0 (f i) * x i = mass u x :=
    sum_congr rfl fun i _ =>
      congrArg (fun y : ℝ => y * x i) (line_constant (P := P₀) 0 i (hb (f i)) (hma i))
  obtain ⟨δ, hδ, h, hh, hbound⟩ :=
    exists_common_bound P₀ k m D f p c (1 / 2) (by norm_num) hs hb hden hp hpow hm hconv
  obtain ⟨K, hK, hN⟩ := numerator_coeffs_le f cv cw b hden hnum
  have hdom : ∀ᵐ x ∂μ,
      (|A x| + |B x|) * (1 + R x ^ a) * Real.exp (-(S x)) ≤ (2 * K) * h x := by
    filter_upwards [hor] with x hx
    obtain ⟨hpd, hR, hS⟩ := hgeo x hx
    have hx' := mem_orth.mp hx
    have hmajor := hbound 4 (by simpa using hδ.le) x hx
    erw [hmass x, show -(4 / 2 : ℝ) = -2 by norm_num, hcs] at hmajor
    have hmoment := label_moment_le (P := P) (f := f) (p := p) (b := b)
      hK ha.le hx' hpd hR hS (hN x hx' hpd hS)
    exact hmoment.trans (mul_le_mul_of_nonneg_left hmajor (by positivity))
  have hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x := hor.mono fun x hx => (hgeo x hx).2.1
  have hR : Measurable R := measurable_schur u
  have hS : Measurable S := (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)).sub hR
  have hAB := measurable_coeffs u b
  have hA : Measurable A := (measurable_wgt u p).mul hAB.1
  have hB : Measurable B := (measurable_wgt u p).mul hAB.2
  have hF : F = lap μ A B S R := by
    funext t
    apply integral_congr_ae
    filter_upwards [hor] with x hx
    exact density_eq_kernel f p b hnum rfl rfl (fun i => hs.shell.line (f i))
      (fun i => ⟨hb (f i), hma i⟩) t x (mem_orth.mp hx)
  rw [hF]
  exact ⟨analytic_lap_of_moment hA hB hS hR hR₀ (hh.const_mul _) hdom,
    lap_rate _ _ μ A B S R _ a hA hB hS hR ha ha₁ hR₀ (hh.const_mul _) hdom⟩

/-- Local density bounds identify the packed-label limit with the dimension-four integral. -/
private theorem label_limit_of_bound {P : Prob} {k K κ m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M)))
    (hK : (P.sec k).N + (P.sec k).M = K) (hk : κ / 16 ^ K = k)
    (hfine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k)
    (hil : IsLab P k f p b (idx _ κ))
    (hbase : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q)
    (hbound : ∀ T : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ h : (Fin m → ℝ) → ℝ,
      IntegrableOn h (orth (Fin m)) ∧
      ∀ d : ℝ, |d - 4| ≤ δ → ∀ z : ℝ, 0 ≤ 1 - z → 1 - z ≤ T →
        ∀ x ∈ orth (Fin m), |labDens P k f p b d z x| ≤ h x) :
    ∀ t : ℝ, 0 ≤ t → IsLim P K κ (fun s => ∫ x in orth (Fin m),
      labDens P k f p b 4 (1 - s) x) t := by
  intro t ht
  have hz : 1 - t ∈ Set.Iic (1 : ℝ) := sub_le_self _ ht
  obtain ⟨δ, hδ, g, hg, hdom⟩ := hbound (2 - (1 - t))
  have hlim := tendsto_val P k m f p b (idx _ κ) (Set.Iic 1) (1 - t) g toFour hil hz
    (fun d z hi _ hz' => hfine d z hi hz') hbase hg (eventually_bounded hδ hdom)
    inferInstance nhdsWithin_le_nhds toFour_irr
  simpa only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from hK) hk] using hlim.2

/-- A label that converges on the mass shell: the limit is analytic for `t > 0`, and it has
the rate `t ^ a`, `a = up / den`, at `t = 0`, with all derivatives. -/
theorem exists_shell_rate :
  ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  ∀ (k K : ℕ) (D : ℤ) (R κ : ℕ) (e : Lab), P₀.Shell k 0 D →
    (∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) →
    (∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k) → (P.sec k).N + (P.sec k).M = K →
    κ / 16 ^ K = k → rankOk (P.sec k).N (P.bases k) R = true → labOk (P.sec k) L R κ e = true →
    0 < e.up → e.up ≤ e.den →
    ∃ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim P K κ F t) ∧ AnalyticOnNhd ℝ F (Set.Ioi 0) ∧
      (∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t - F 0| ≤ C * t ^ ((e.up : ℝ) / e.den)) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |theta^[n] F t| ≤ C * t ^ ((e.up : ℝ) / e.den) := by
  intro L secs P₀ P k K D R κ e hs hb0 hfine hK hk hr hl hup hu
  have hl' := hl
  simp only [labOk, Bool.and_eq_true] at hl'
  have hc := hl'.2
  have hn := hl'.1.2
  let f := lineEmb (P.sec k) κ
  let p := fun i => dgt κ (f i) - 6
  let c := e.cert (P.sec k) L κ
  obtain ⟨b, hnum, hb, hd⟩ := checked_num_shell (P := P) hc hn hb0
  have hil : IsLab P k f p b (idx _ κ) := integral_label (P := P) hl hb hd
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have hm : ∀ a ∈ c.cs, ∃ i, a.2.testBit (f i) = true :=
    fun _ ha => (cert_circuit hc ha).2
  have hconv := checked_conv (P := P₀) hr hl hc
  have hbase := base_of_choices (P := P₀) hm hconv
  have hpow (i : Fin (selected (P.sec k) κ).length) :
      (c.ls.map (·.nu)).getD i 0 = c.den * p i := by
    dsimp only [c]
    rw [cert_lines, List.map_ofFn, getD_ofFn]
    rfl
  have hbL (i : Fin (P.sec k).N) : ((P.sec k).var i).b = 0 := hb0 ((P.sec k).lines i)
  have hma (i : Fin (selected (P.sec k) κ).length) :
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD L 0 ^ 2 := (checked_line hl (f i)).2
  have hlim := label_limit_of_bound (P := P) f p b hK hk hfine hil hbase fun T =>
    exists_label_bound L secs k _ D f p b c (masks e.cv) (masks e.cw) T
      hs hbL hden hil.one_le hpow rfl hma hnum hm hconv
  have hlap := label_lap_properties L secs k _ D f p b c (masks e.cv) (masks e.cw)
    hs hbL hden hup hu hil.one_le hpow rfl hma hnum hm hconv hbase
  exact ⟨_, hlim, hlap⟩

end

end QED.FourLoop.Ends

end
