/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexLimit
public import QED.FourLoop.SetThree.LowValue
import QED.ChainProof.SetECtFacInst

/-!
# The graphs with one photon and counterterms: the values

* `labOne`, `densOne`: the labels of the traces with `0`, `1`, `2` mass insertions, and their
  densities at `d = 4`.
* `integrable_kernOne`: the labels with a photon function of the class are integrable over the
  shifted contour.
* `restValue_one`: the value at rest of a sum of graphs with one photon, for a photon function that
  is given by a weight.
* `innerFormula`: **`InnerFormula`**, the 5 graphs with one counterterm of level `1`.
* `doubleFormula`: **`DoubleFormula`**, the 12 graphs with two counterterms of level `0`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.IBPCert QED.ThreeLoopE
open QED.Algebra.DiracTrace (dotV)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetEThree
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-! ### Labels and densities -/

/-- The labels of the traces with `n` mass insertions on the vertex with one photon. -/
noncomputable def labOne : Fin 3 → LinComb :=
  ![f1aV0pTarget ++ ctF1aV0pRem, f1aV1pTarget, f1aV2pTarget]

/-- The densities of the traces with `n` mass insertions on the vertex with one photon. -/
noncomputable def densOne : Fin 3 → ℝ → ℂ := ![ctV0One 4, ctV1One 4, ctV2One 4]

private theorem linComb_append (J : List ℤ → ℂ) (d : ℂ) (S T : LinComb) :
    LinComb.eval J d (S ++ T) = LinComb.eval J d S + LinComb.eval J d T := by
  induction S with
  | nil => simp
  | cons t S ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

theorem target1_eq (n : Fin 3) (k : Fin 4 → ℂ) :
    seCtTarget1 n k = LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 (labOne n) := by
  generalize hJ : seCtEvalKira (seCtDen1 k) = J
  fin_cases n
  · refine Eq.trans ?_ (linComb_append _ _ _ _).symm
    simp only [seCtTarget1, hJ]
    refine congrArg _ ?_
    simp only [ctF1aV0Rem, ctF1aV0pRem, LinComb.eval_cons, LinComb.eval_nil, Poly.eval_cons,
      Poly.eval_nil, Matrix.cons_val_zero, Fin.zero_eta]
    push_cast
    ring
  · simp only [seCtTarget1, hJ]
    exact add_zero _
  · simp only [seCtTarget1, hJ]
    exact add_zero _

/-- The integral of the labels against the weight of the photon. -/
theorem labOne_weight {c : ℝ} {w : ℝ → ℝ} (hw : PhotonWeight c w) {β : Fin 1 → ℝ}
    (hβ : LowContour c β) (n : Fin 3)
    (hint : Integrable fun ℓ => oneKern (labOne n) (poleTwo c) (shiftPt I β ℓ)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * densOne n a) (Ioi 0) ∧
      ∫ ℓ, oneKern (labOne n) (photonOf w) (shiftPt I β ℓ) =
        (Real.pi : ℂ) ^ 2 * oneW w (densOne n) := by
  have hT : (ctPad1 (labOne n)).all (ctOk {0, 1, 2, 3} [1, 0, 0, ![2, 3, 4] n]) = true := by
    fin_cases n
    · exact ctOk_one (2, f1aV0pTarget ++ ctF1aV0pRem) (by simp)
    · exact ctOk_one (3, f1aV1pTarget) (by simp)
    · exact ctOk_one (4, f1aV2pTarget) (by simp)
  have hd : ThreeLoopE.ctOne (![2, 3, 4] n) (labOne n) 4 = densOne n := by
    clear * -
    fin_cases n <;> rfl
  rw [← hd]
  exact one_weight (by fin_cases n <;> simp) hT hw hβ hint

/-! ### The contour -/

theorem lowContour_of {L : ℕ} {lam c : ℝ} {β : Fin L → ℝ} (h : LowShift lam β)
    (hc : lam ^ 2 < c) : LowContour c β :=
  ⟨fun s => ⟨(h.1 s).1, (h.1 s).2.trans (Real.lt_sqrt_of_sq_lt hc)⟩, h.2⟩

/-- The real part of the square of a photon momentum on the shifted contour. -/
theorem contour_re {L : ℕ} {lam c : ℝ} {β : Fin L → ℝ} (h : LowShift lam β) (hc : lam ^ 2 < c)
    (ℓ : Fin L → Fin 4 → ℝ) (s : Fin L) :
    -c < (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s)).re := by
  have h1 : (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s)).re =
      (ℓ s 0) ^ 2 - β s ^ 2 + ∑ j : Fin 3, (ℓ s j.succ) ^ 2 := by
    rw [ProjLines.dotV_self]
    simp only [shiftPt, Fin.cons_zero, Fin.cons_succ, add_re, neg_re, re_sum]
    have e0 : ((I * (ℓ s 0 : ℂ) + (β s : ℂ)) ^ 2).re = β s ^ 2 - ℓ s 0 ^ 2 := by
      simp [pow_two]
    have e1 (j : Fin 3) : ((ℓ s j.succ : ℂ) ^ 2).re = ℓ s j.succ ^ 2 := by
      rw [← ofReal_pow, ofReal_re]
    rw [e0, Finset.sum_congr rfl fun j _ => e1 j]
    ring
  have h2 : β s ^ 2 < lam ^ 2 := pow_lt_pow_left₀ (h.1 s).2 (h.1 s).1.le two_ne_zero
  have h3 : 0 ≤ ∑ j : Fin 3, (ℓ s j.succ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [h1]
  linarith [sq_nonneg (ℓ s 0)]

/-! ### The value of a sum of graphs with one photon -/

section Value

variable {X : Params} {E : Ct} {ι : Type*} [Fintype ι] {f : ι → Word 1} {a : Fin 3 → ℂ}

/-- The projected integrands of the graphs `f` add up to the traces with the coefficients `a`. -/
def SumsOne (X : Params) (E : Ct) (f : ι → Word 1) (a : Fin 3 → ℂ) : Prop :=
  ∀ (Φ : ℝ → ℂ → ℂ) (k : Fin 1 → Fin 4 → ℂ), (∀ i, seCtDen1 (-k 0) i ≠ 0) →
    48 * ∑ r, projOne X E Φ k (f r) = oneC X Φ (-k 0) * ∑ n, a n * seCtTarget1 n (-k 0)

/-- The constant factor of the graphs with one photon, for a photon function with the factor `q`. -/
noncomputable def oneQ (X : Params) (q : ℂ) : ℂ := 1 / 48 * (Mixed.norm 1 * oneK X * q)

private theorem ae_sum (hs : SumsOne X E f a) {lam c : ℝ} {β : Fin 1 → ℝ} (hβ : LowShift lam β)
    (hc : lam ^ 2 < c) {Φ : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {q : ℂ}
    (hq : ∀ z : ℂ, -c < z.re → Φ 0 ((X.m : ℂ) ^ 2 * z) = q * g z) :
    ∀ᵐ ℓ, ∑ r, linkProj X.m ((f r).graph.ker X E (fun _ => .scalar Φ) 0
        fun s => (X.m : ℂ) • -shiftPt I β ℓ s) =
      oneQ X q * ∑ n, a n * oneKern (labOne n) g (shiftPt I β ℓ) := by
  have hc0 : 0 < c := (sq_nonneg _).trans_lt hc
  filter_upwards [ae_den_one hc0 (lowContour_of hβ hc)] with ℓ hℓ
  have h := hs Φ (fun s => -shiftPt I β ℓ s) (by simpa only [neg_neg] using hℓ)
  simp only [neg_neg, oneC, hq _ (contour_re hβ hc ℓ 0)] at h
  change ∑ r, projOne X E Φ (fun s => -shiftPt I β ℓ s) (f r) = _
  have e : ∑ n, a n * oneKern (labOne n) g (shiftPt I β ℓ) =
      (dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) * g (dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0))) *
        ∑ n, a n * seCtTarget1 n (shiftPt I β ℓ 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [oneKern, lineFun, target1_eq]
    ring
  rw [e, oneQ]
  linear_combination 1 / 48 * h

/-- A photon function with a pole of order two at `-m² c`. -/
private theorem pole_fun {m c G : ℝ} (hm : 0 < m) (hc : (G / m) ^ 2 < c) :
    ∃ Φ : ℝ → ℂ → ℂ, (PhotonFun.scalar Φ).Decays (G ^ 2) ∧
      ∀ z : ℂ, Φ 0 ((m : ℂ) ^ 2 * z) = ((m : ℂ) ^ 4)⁻¹ * poleTwo c z := by
  have hc0 : 0 < c := (sq_nonneg _).trans_lt hc
  refine ⟨_, PhotonFun.decays_scalar (fast_double (M := m * Real.sqrt c) ?_), fun z => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hc0.le]
    rw [div_pow, div_lt_iff₀ (pow_pos hm 2)] at hc
    linarith
  · have h : ((m * Real.sqrt c : ℝ) : ℂ) ^ 2 = (m : ℂ) ^ 2 * c := by
      rw [← ofReal_pow, mul_pow, Real.sq_sqrt hc0.le]
      push_cast
      ring
    simp only [h, ofReal_zero, zero_mul, sub_zero, poleTwo]
    rw [← mul_inv]
    congr 1
    ring

private theorem oneK_ne (hm : 0 < X.m) (he : X.e ≠ 0) : oneK X ≠ 0 := by
  have h1 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hI : I ≠ 0 := I_ne_zero
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hI h2))
    (pow_ne_zero _ (mul_ne_zero (div_ne_zero one_ne_zero hI) (inv_ne_zero h1)))

private theorem oneQ_ne (hm : 0 < X.m) (he : X.e ≠ 0) {q : ℂ} (hq : q ≠ 0) : oneQ X q ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : Mixed.norm 1 ≠ 0 := by
    unfold Mixed.norm
    push_cast
    exact inv_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hπ))
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h (oneK_ne hm he)) hq)

/-- The labels with a photon function of the class converge absolutely on the contour, if a sum of
graphs is a multiple of them. -/
private theorem kern_of (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) {β : Fin 1 → ℝ} (hβ : LowShift (G / X.m) β)
    (hf : ∀ r, (f r).graph.Fit) (n : Fin 3) {z : ℂ} (hz : z ≠ 0)
    (hs : SumsOne X E f (Pi.single n z)) {Φ : ℝ → ℂ → ℂ}
    (hΦ : (PhotonFun.scalar Φ).Decays (G ^ 2)) {g : ℂ → ℂ} {q : ℂ} (hq0 : q ≠ 0)
    (hq : ∀ z : ℂ, -c < z.re → Φ 0 ((X.m : ℂ) ^ 2 * z) = q * g z) :
    Integrable fun ℓ => oneKern (labOne n) g (shiftPt I β ℓ) := by
  have h3 := (restValue_sum hm hG f hf E (fun _ _ => .scalar Φ) (fun _ _ => hΦ) hβ 1).1
  have h4 := (integral_units hm β fun w =>
    ∑ r, linkProj X.m ((f r).graph.ker X E (fun _ => .scalar Φ) 0 w)).1 h3
  have h5 := h4.congr (ae_sum hs hβ hc hq)
  have hq' : oneQ X q * z ≠ 0 := mul_ne_zero (oneQ_ne hm he hq0) hz
  refine (h5.const_mul (oneQ X q * z)⁻¹).congr (.of_forall fun ℓ => ?_)
  simp only
  rw [Finset.sum_eq_single n (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp),
    Pi.single_eq_same, ← mul_assoc (oneQ X q), inv_mul_cancel_left₀ hq']

end Value

/-! ### The two kinds of graphs -/

section Kinds

variable {X : Params}

theorem fit_inner : ∀ r, (innerWord r).graph.Fit := by decide +kernel

theorem fit_double : ∀ r, (doubleWord r).graph.Fit := by decide +kernel

theorem sums_inner (hm : X.m ≠ 0) (E : Ct) : SumsOne X E innerWord
    ![3 * levV X E 1 - 2 * levK X E 1, levM X E 1 - levK X E 1, 0] := fun Φ k hD => by
  rw [linkProj_inner hm Φ k hD, Fin.sum_univ_three]
  simp

theorem sums_double (hm : X.m ≠ 0) {E : Ct} (hE : levV X E 0 = levK X E 0) :
    SumsOne X E doubleWord ![0, 0, (levM X E 0 - levK X E 0) ^ 2] := fun Φ k hD => by
  rw [linkProj_double hm Φ k hD hE, Fin.sum_univ_three]
  simp

/-- Counterterms that do not depend on the level. -/
private def flat (x y : ℝ) : Ct := ⟨fun _ _ => x, fun _ _ => x, fun _ _ => y, fun _ => 0⟩

/-- **Absolute convergence of the labels** with a photon function of the class, over the shifted
contour. -/
theorem integrable_kernOne (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) {β : Fin 1 → ℝ} (hβ : LowShift (G / X.m) β) {Φ : ℝ → ℂ → ℂ}
    (hΦ : (PhotonFun.scalar Φ).Decays (G ^ 2)) {g : ℂ → ℂ} {q : ℂ} (hq0 : q ≠ 0)
    (hq : ∀ z : ℂ, -c < z.re → Φ 0 ((X.m : ℂ) ^ 2 * z) = q * g z) (n : Fin 3) :
    Integrable fun ℓ => oneKern (labOne n) g (shiftPt I β ℓ) := by
  have he' (k : ℕ) : (X.e : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 he)
  have h0 : SumsOne X (flat 1 1) innerWord (Pi.single 0 ((X.e : ℂ) ^ 4)) := by
    convert sums_inner (X := X) hm.ne' (flat 1 1) using 1
    funext i
    fin_cases i <;> simp [levV, levK, levM, flat]
    ring
  have h1 : SumsOne X (flat 0 1) innerWord (Pi.single 1 ((X.e : ℂ) ^ 4)) := by
    convert sums_inner (X := X) hm.ne' (flat 0 1) using 1
    funext i
    fin_cases i <;> simp [levV, levK, levM, flat]
  have h2 : SumsOne X (flat 0 1) doubleWord (Pi.single 2 (((X.e : ℂ) ^ 2) ^ 2)) := by
    convert sums_double (X := X) hm.ne' (E := flat 0 1) (by simp [levV, levK, flat]) using 1
    funext i
    fin_cases i <;> simp [levK, levM, flat]
  fin_cases n
  · exact kern_of hm he hG hc hβ fit_inner 0 (he' 4) h0 hΦ hq0 hq
  · exact kern_of hm he hG hc hβ fit_inner 1 (he' 4) h1 hΦ hq0 hq
  · exact kern_of hm he hG hc hβ fit_double 2 (pow_ne_zero 2 (he' 2)) h2 hΦ hq0 hq

variable {E : Ct} {ι : Type*} [Fintype ι] {f : ι → Word 1} {a : Fin 3 → ℂ}

/-- **The value at rest of a sum of graphs with one photon.** The photon function is `q` times the
function with the weight `w`. -/
theorem restValue_one (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) {β : Fin 1 → ℝ} (hβ : LowShift (G / X.m) β)
    (hf : ∀ r, (f r).graph.Fit) (hs : SumsOne X E f a) {Φ : ℝ → ℂ → ℂ}
    (hΦ : (PhotonFun.scalar Φ).Decays (G ^ 2)) {w : ℝ → ℝ} (hw : PhotonWeight c w) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ∀ z : ℂ, -c < z.re → Φ 0 ((X.m : ℂ) ^ 2 * z) = q * photonOf w z) (z : ℂ)
    {Y : ℝ → VertexFun} (hY : ∀ ε p' p μ, Y ε p' p μ =
      z • ∑ r, (f r).graph.amp X E (fun _ => .scalar Φ) ε p' p μ) :
    HasRestValue X Y (I * (X.e : ℂ)⁻¹ * (z * (I * ((X.m : ℂ) ^ 4 * (oneQ X q *
      ((Real.pi : ℂ) ^ 2 * ∑ n, a n * oneW w (densOne n))))))) := by
  have h := (restValue_sum hm hG f hf E (fun _ _ => .scalar Φ) (fun _ _ => hΦ) hβ z).2 Y hY
  have h1 := (integral_units hm β fun w =>
    ∑ r, linkProj X.m ((f r).graph.ker X E (fun _ => .scalar Φ) 0 w)).2
  obtain ⟨Ψ, k1, k2⟩ := pole_fun hm hc
  have hk := integrable_kernOne hm he hG hc hβ k1
    (inv_ne_zero (pow_ne_zero 4 (ofReal_ne_zero.2 hm.ne'))) fun z _ => k2 z
  have hi := integrable_kernOne hm he hG hc hβ hΦ hq0 hq
  have h2 : ∫ ℓ, oneQ X q * ∑ n, a n * oneKern (labOne n) (photonOf w) (shiftPt I β ℓ) =
      oneQ X q * ((Real.pi : ℂ) ^ 2 * ∑ n, a n * oneW w (densOne n)) := by
    rw [integral_const_mul, integral_finsetSum _ fun n _ => (hi n).const_mul _]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, (labOne_weight hw (lowContour_of hβ hc) n (hk n)).2]
    ring
  rw [← h2, ← integral_congr_ae (ae_sum hs hβ hc hq)]
  rw [h1] at h
  simpa only [pow_one, mul_one] using h

/-! ### The formulas -/

/-- A sum over the graphs with the numbers `S`, in terms of their words. -/
theorem sum_table {κ M : Type*} [Fintype κ] [AddCommMonoid M] {c : ℕ} {idx : κ → Fin 121}
    {f : κ → Word c} {S : Finset (Fin 121)} (h : (∀ r, graphThree (idx r) = (f r).graph) ∧
      Function.Injective idx ∧ Finset.univ.image idx = S) (F : LineGraph → M) :
    ∑ i ∈ S, F (graphThree i) = ∑ r, F (f r).graph := by
  rw [← h.2.2, Finset.sum_image h.2.1.injOn]
  exact Finset.sum_congr rfl fun r _ => by rw [h.1 r]

variable {κ : Type*} [Fintype κ] {idx : κ → Fin 121} {f : κ → Word 1} {S : Finset (Fin 121)}

theorem plainRows_one (h : (∀ r, graphThree (idx r) = (f r).graph) ∧
      Function.Injective idx ∧ Finset.univ.image idx = S) (E : Ct) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (μ : Id) : plainRows S X E ε p' p μ =
      (1 / I) • ∑ r, (f r).graph.amp X E (fun _ => .scalar (lightFun X)) ε p' p μ := by
  ext s t
  rw [plainRows, Matrix.of_apply, sum_table h fun x => x.value { X with ε := ε } E
    (fun _ => light { X with ε := ε }) p' p (s, t, μ)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact ((f r).graph.amp_eq X E _ ε (fun _ q a b => light_tensor X ε q a b) p' p (s, t, μ)).symm

theorem markedRows_one (h : (∀ r, graphThree (idx r) = (f r).graph) ∧
      Function.Injective idx ∧ Finset.univ.image idx = S) (D E : Ct) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (μ : Id) : markedRows S X D E ε p' p μ =
      (1 / I) • ∑ r, (f r).graph.amp X E (fun _ => .scalar (metricFun X D)) ε p' p μ := by
  ext s t
  rw [markedRows, Matrix.of_apply, sum_table h fun x => ∑ k, x.value { X with ε := ε } E
    (x.onPhoton { X with ε := ε } k (metricPhoton { X with ε := ε } D)) p' p (s, t, μ)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (Fin.sum_univ_one _).trans ?_
  refine ((f r).graph.amp_eq X E _ ε (fun k q a b => ?_) p' p (s, t, μ)).symm
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (metric_tensor X D ε q a b)
  simp only [LineGraph.onPhoton, Function.update_self]

theorem levK_eq (X : Params) (E : Ct) (n : ℕ) : levK X E n = kineticPart X E n := rfl

theorem levM_eq (X : Params) (E : Ct) (n : ℕ) : levM X E n - levK X E n = massPart X E n := by
  simp only [levM, levK, massPart]
  push_cast
  ring

/-- The constant of the graphs with one photon. -/
private theorem one_const (hm : 0 < X.m) (he : X.e ≠ 0) (q s : ℂ) :
    I * (X.e : ℂ)⁻¹ * (1 / I * (I * ((X.m : ℂ) ^ 4 * (oneQ X (1 / I * (q / (X.m : ℂ) ^ 2)) *
      ((Real.pi : ℂ) ^ 2 * s))))) = I * q * loopUnit X / 48 * s := by
  have h1 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  unfold oneQ oneK Mixed.norm loopUnit
  push_cast
  field_simp
  ring_nf

/-- The two values, without and with the vacuum polarization in the photon. -/
private theorem two_values (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D)
    (hT : (∀ r, graphThree (idx r) = (f r).graph) ∧ Function.Injective idx ∧
      Finset.univ.image idx = S) (hf : ∀ r, (f r).graph.Fit) {a : Fin 3 → ℂ}
    (hs : SumsOne X E f a) :
    HasRestValue X (plainRows S X E)
        (I * 1 * loopUnit X / 48 * ∑ n, a n * oneW (plainWeight X) (densOne n)) ∧
      HasRestValue X (markedRows S X D E)
        (I * (4 * loopUnit X) * loopUnit X / 48 *
          ∑ n, a n * oneW (metricWeight X) (densOne n)) := by
  obtain ⟨c, hc, hc'⟩ := exists_rate_gt h
  have hG : 0 < X.mγ / 2 := half_pos h.hγ
  obtain ⟨β, hβ⟩ := LineGraph.exists_lowShift (n := 1) (div_pos hG h.hm)
  have hI : (1 : ℂ) / I ≠ 0 := div_ne_zero one_ne_zero I_ne_zero
  have h1 : (X.m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 h.hm.ne')
  have h2 : (loopUnit X : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact ofReal_ne_zero.2 (div_ne_zero (pow_ne_zero 2 he) (by positivity))
  constructor
  · rw [← one_const h.hm he]
    exact restValue_one h.hm he hG hc' hβ hf hs (decays_light h) (photonWeight_plain h hc)
      (mul_ne_zero hI (div_ne_zero one_ne_zero h1)) (fun z hz => lightFun_unit h hc hz) (1 / I)
        fun ε p' p μ => plainRows_one hT E ε p' p μ
  · rw [← one_const h.hm he]
    exact restValue_one h.hm he hG hc' hβ hf hs (decays_metric h D) (photonWeight_metric h hc)
      (mul_ne_zero hI (div_ne_zero (mul_ne_zero (by norm_num) h2) h1))
        (fun z hz => metricFun_unit h he hd hc hz) (1 / I)
          fun ε p' p μ => markedRows_one hT D E ε p' p μ

/-- **The 5 graphs with one counterterm of level `1`.** -/
theorem innerFormula (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {E : Ct}
    (hE : E.d₁ electron 1 = E.d₂ electron 1) : InnerFormula X D E := by
  have h1 : levV X E 1 = levK X E 1 := by rw [levV, levK, hE]
  have h2 := two_values h he hd inner_table fit_inner (sums_inner h.hm.ne' E)
  have e (w : ℝ → ℝ) : ∑ n, (![3 * levV X E 1 - 2 * levK X E 1, levM X E 1 - levK X E 1, 0] :
      Fin 3 → ℂ) n * oneW w (densOne n) = kineticPart X E 1 * oneW w (ctV0One 4) +
        massPart X E 1 * oneW w (ctV1One 4) := by
    rw [Fin.sum_univ_three, h1, ← levM_eq, ← levK_eq]
    simp only [densOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, e, mul_one] at h2
  exact h2

/-- **The 12 graphs with two counterterms of level `0`.** -/
theorem doubleFormula (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {E : Ct}
    (hE : E.d₁ electron 0 = E.d₂ electron 0) : DoubleFormula X D E := by
  have h1 : levV X E 0 = levK X E 0 := by rw [levV, levK, hE]
  have h2 := two_values h he hd double_table fit_double (sums_double h.hm.ne' h1)
  have e (w : ℝ → ℝ) : ∑ n, (![0, 0, (levM X E 0 - levK X E 0) ^ 2] : Fin 3 → ℂ) n *
      oneW w (densOne n) = (massPart X E 0 : ℂ) ^ 2 * oneW w (ctV2One 4) := by
    rw [Fin.sum_univ_three, ← levM_eq]
    simp only [densOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, e, mul_one] at h2
  exact h2

end Kinds

end QED.FourLoop.Rows

end
