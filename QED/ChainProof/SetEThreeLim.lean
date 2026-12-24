/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLink
public import QED.ChainProof.SetDWardParamPilot
public import QED.ChainProof.SetDWardParamSchur
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDWardParamGrowth
import QED.ChainProof.SetDWardParamPositiveProducts
import QED.ChainProof.SetDWardParamGap
import QED.ChainProof.SetDWardParamShiftBound
import QED.ChainProof.SetDWardParamOnShellAlgebra

/-!
# The hypotheses `hV` and `hDom` at spacelike pairs, for one three-loop diagram

The denominators of `seDiag f j` are six electron slots and three photons with masses `mγ` and `Λ`.
For f3h (`f = 7`), `j = 0` (ultraviolet margin `-1`), at every on-shell pair with `q² ≥ 0`:
`limV_f3h` bounds the Symanzik remainder below, and `limDom_f3h` is the integrability of the
majorant with the shifted numerator `limPoly`, which is not a product over lines.
-/

@[expose] public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetALinkV QED.ChainProof.SetDWard QED.ThreeLoopE.SetETrace
open QED.Integration.LoopParam QED.Integration.LoopWick QED.ThreeLoopD.SetDTrace
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.TwoLoop.JointIntegralInvariance QED.ChainProof.SetECtLine
open QED.TwoLoop.Bridge (electronNumerator)

namespace QED.ChainProof.SetEThree

/-- `P` has at most the power `d i` of the momentum of the line `i`. -/
def Grows {L n : ℕ} (a : Fin n → Fin L → ℝ) (p : Fin n → Fin 4 → ℝ) (d : Fin n → ℕ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : Prop :=
  P.totalDegree ≤ ∑ i, d i ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Fin L × Fin 4 → ℂ) (R : Fin n → ℝ),
    (∀ i, 1 ≤ R i) → (∀ i μ, ‖sdComplexLine a p z i μ‖ ≤ R i) →
      ‖eval z P‖ ≤ K * ∏ i, R i ^ d i

namespace Grows

variable {L n : ℕ} {a : Fin n → Fin L → ℝ} {p : Fin n → Fin 4 → ℝ} {d d' : Fin n → ℕ}
  {P Q : MvPolynomial (Fin L × Fin 4) ℂ}

theorem const (c : ℂ) : Grows a p 0 (C c) :=
  ⟨by simp, ‖c‖, norm_nonneg _, fun z R _ _ => by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (Fin L × Fin 4) ℂ}
    (h : ∀ i, Grows a p d (P i)) : Grows a p d (∑ i ∈ s, P i) := by
  choose h1 K hK h2 using h
  refine ⟨totalDegree_finsetSum_le fun i _ => h1 i, ∑ i ∈ s, K i,
    Finset.sum_nonneg fun i _ => hK i, fun z R hR hz => ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h2 i z R hR hz)

theorem mul (hP : Grows a p d P) (hQ : Grows a p d' Q) : Grows a p (d + d') (P * Q) := by
  obtain ⟨h1, K, hK, h2⟩ := hP
  obtain ⟨h1', K', hK', h2'⟩ := hQ
  refine ⟨(totalDegree_mul _ _).trans ?_, K * K', mul_nonneg hK hK', fun z R hR hz => ?_⟩
  · simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_le_add h1 h1'
  · have h := mul_le_mul (h2 z R hR hz) (h2' z R hR hz) (norm_nonneg _)
      (mul_nonneg hK (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hR i)) _))
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, norm_mul]
    linarith

/-- A polynomial of degree one in the momentum of the line `i`. -/
theorem line (i : Fin n) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ 1) :
    Grows a p (Pi.single i 1) (sdProductPoly a p (fun l => if l = i then q else 1) 1) := by
  have hd : ∀ l, (if l = i then q else 1).totalDegree ≤ (Pi.single i 1 : Fin n → ℕ) l := by
    intro l
    rcases eq_or_ne l i with rfl | h
    · simpa using hq
    · simp [h]
  exact ⟨sd_productPoly_degree_le a p _ 1 _ hd, _, by positivity, fun z R hR hz =>
    sd_productPoly_eval_bound a p _ 1 z _ hd 1 le_rfl R hR (by simpa only [one_mul] using hz)⟩

theorem matrix_mul {A B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin L × Fin 4) ℂ)}
    (hA : ∀ r s, Grows a p d (A r s)) (hB : ∀ r s, Grows a p d' (B r s)) (r s : Fin 4) :
    Grows a p (d + d') ((A * B) r s) :=
  sum _ fun k => (hA r k).mul (hB k s)

end Grows

/-- **The majorant `hDom` of the shifted numerator is integrable**, by power counting. -/
theorem integrable_majorant_of_grows {n m : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (b : Fin m → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin m)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i)) {p : Fin (n + 1) → Fin 4 → ℝ}
    {P : MvPolynomial (Fin 3 × Fin 4) ℂ} {d : Fin (n + 1) → ℕ}
    (hP : Grows (fun i s => (a i s : ℝ)) p d P) (hd : ∀ i, d i ≤ 2)
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam (fun i s => (a i s : ℝ)) p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  have hI : Integrable (majF (E := Fin 4 → ℝ) a fun i => 2 * 1 - d i) := by
    rw [funext (majF_merge a _ b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_pi, abs_pow, show |(T.det : ℝ)| = 1 by exact_mod_cast hT, one_pow]
  obtain ⟨-, K, hK, hB⟩ := hP
  obtain ⟨C, hC, hG⟩ := sd_exists_eucl_line_growth a p
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine sd_integrable_euclMajorant_of_positive_product _ p P hc
    (fun ℓ => K * ∏ i, (C * nu (linF (a i) ℓ)) ^ d i)
    (by unfold nu linF; fun_prop) (fun ℓ => by unfold nu; positivity)
    (fun x hx hU ℓ => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _))
      (hG x (simplexPoint_mem_stdSimplex hx).1 hU ℓ)) hspan ?_
  have h := sd_integrable_positive_lines a d (fun _ => 1)
    (fun i (ℓ : Fin 3 → Fin 4 → ℝ) => c + ∑ μ, linF (a i) ℓ μ ^ 2)
    (fun i => by unfold linF; fun_prop)
    (fun i ℓ => add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun _ => 2 * (1 + c⁻¹)) (fun i ℓ => sd_radial_square_le_euclidean _ hc) hd hI
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun ℓ => ?_)
  simp only [pow_one, linF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, mul_assoc]

/-- The electron slots and the three photons. -/
def limRow (f : Fin 10) (j : Fin 5) (i : Fin 9) (s : Fin 3) : ℤ :=
  if h : i.val < 6 then seTraceMomentumCoeffs f (segThree f j ⟨i, h⟩) s.castSucc
  else if i.val = 6 + s.val then 1 else 0

/-- The line of a denominator: every photon has the masses `mγ` and `Λ`. -/
def limCls (i : Fin 12) : Fin 9 := if h : i.val < 9 then ⟨i, h⟩ else ⟨i - 3, by omega⟩

/-- The coefficient of `(p' + p) / 2`. -/
def limU (i : Fin 9) : ℤ := if i.val < 6 then 1 else 0

/-- The coefficient of `(p' - p) / 2`. -/
def limW (j : Fin 5) (i : Fin 9) : ℤ := if i.val ≤ j.val then -1 else limU i

/-- The rows of the twelve denominators. -/
def limA (f : Fin 10) (j : Fin 5) (i : Fin 12) (s : Fin 3) : ℝ := limRow f j (limCls i) s

/-- The external momenta of the twelve denominators. -/
noncomputable def limP (j : Fin 5) (p' p : Fin 4 → ℝ) (i : Fin 12) : Fin 4 → ℝ :=
  if i.val ≤ j.val then p else if i.val < 6 then p' else 0

/-- The masses of the twelve denominators. -/
def limM (m mγ Λ : ℝ) (i : Fin 12) : ℝ := if i.val < 6 then m else if i.val < 9 then mγ else Λ

/-- The minor of the rows `i j k l` with the column `b`. -/
def limMinor (a : Fin 9 → Fin 3 → ℤ) (b : Fin 9 → ℤ) (i j k l : Fin 9) : ℤ :=
  b l * det3 (a i) (a j) (a k) - b k * det3 (a i) (a j) (a l) + b j * det3 (a i) (a k) (a l) -
    b i * det3 (a j) (a k) (a l)

theorem det_augment (f : Fin 10) (j : Fin 5) (b : Fin 9 → ℤ) (g : Fin 3 ⊕ Fin 1 → Fin 12) :
    ((sdAugmentRows (n := 11) (limA f j) fun i => (b (limCls i) : ℝ)).submatrix g id).det =
      limMinor (limRow f j) b (limCls (g (.inl 0))) (limCls (g (.inl 1))) (limCls (g (.inl 2)))
        (limCls (g (.inr 0))) := by
  have e : ⇑(finSumFinEquiv (m := 3) (n := 1)).symm = ![.inl 0, .inl 1, .inl 2, .inr 0] := by
    decide
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 3) (n := 1)).symm, e,
    Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, sdAugmentRows, limMinor, det3, limA,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 from rfl]
  ring

/-- An electron slot meets one, two or three photons; for all fifty diagrams. -/
theorem sum_limRow : ∀ f j (i : Fin 9), if i.val < 6 then -3 ≤ ∑ s, limRow f j i s ∧
    ∑ s, limRow f j i s ≤ -1 else ∑ s, limRow f j i s = 1 := by decide +kernel

/-- **`V ≥ β²`** at every on-shell pair with `q² ≥ 0`, from the inequality of the minors. -/
theorem limV_ge (f : Fin 10) (j : Fin 5)
    (hw : ∀ i k l r, limMinor (limRow f j) limU i k l r ^ 2 ≤
      limMinor (limRow f j) (limW j) i k l r ^ 2) {m mγ Λ β : ℝ} (hβ : 0 < β) (hm : 2 * β ≤ m)
    (hmγ : 2 * β ≤ mγ) (hΛ : mγ ≤ Λ) {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -m ^ 2)
    (hp : Minkowski.dot p p = -m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    {z : Fin 12 → ℝ} (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) (hU : symanzikU (limA f j) z ≠ 0) :
    β ^ 2 ≤ symanzikV (limA f j) (limP j p' p) (limM m mγ Λ) z := by
  let u : Fin 12 → ℝ := fun i => limU (limCls i)
  let w : Fin 12 → ℝ := fun i => limW j (limCls i)
  let k := (1 / 2 : ℝ) • (p' - p)
  have hoff : limP j p' p = fun i => u i • ((1 / 2 : ℝ) • (p' + p)) + w i • k := by
    funext i μ
    simp only [limP, u, w, k, limU, limW, limCls]
    split_ifs <;> (try dsimp only at *) <;> first | omega | (simp; try ring)
  have hR : remainder (limA f j) z u ≤ remainder (limA f j) z w :=
    sd_remainder_le_of_minor_sq _ _ _ z hz
      (lt_of_le_of_ne (sd_symanzikU_nonneg _ z hz) hU.symm) fun g =>
        (congrArg (· ^ 2) (det_augment f j limU g)).trans_le (le_trans
          (by exact_mod_cast hw _ _ _ _) (congrArg (· ^ 2) (det_augment f j (limW j) g)).ge)
  have h1 := sd_symanzikV_ge_trialEnergy (limA f j) (fun i => u i • ![m, 0, 0, 0] + u i • 0)
    (limM m mγ Λ) z hz hz1 hU fun _ => β
  rw [sd_symanzikV_split _ _ _ _ _ (by simp [Minkowski.dot_eq])] at h1
  have h2 : β ^ 2 ≤ _ := le_trans ?_ h1
  swap
  · rw [← one_mul (β ^ 2), ← hz1, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hz i)
    have hS : ∑ s, limA f j i s * β = ((∑ s, limRow f j (limCls i) s : ℤ) : ℝ) * β := by
      rw [Int.cast_sum, Finset.sum_mul]; rfl
    have h := sum_limRow f j (limCls i)
    have hc := (by decide : ∀ i : Fin 12, (limCls i).val < 6 ↔ i.val < 6) i
    rw [hS]
    generalize ∑ s, limRow f j (limCls i) s = S at h
    by_cases hi : i.val < 6 <;> simp only [u, limU, limM, hc, hi, ite_true, ite_false] at h ⊢
    · obtain ⟨h3, h4⟩ := h
      interval_cases S <;> simp <;> nlinarith
    · rw [h]
      split_ifs <;> simp <;> nlinarith
  have hk : 0 ≤ Minkowski.dot k k := by
    simp only [k, Minkowski.dot_eq, Pi.smul_apply, smul_eq_mul] at hq ⊢
    linarith
  have h3 : _ + Minkowski.dot k k = _ := sd_pair_average_sq_add_halfDiff_sq m p' p hp' hp
  rw [hoff, sd_symanzikV_split _ _ _ _ _ (K := k) (sd_pair_average_dot_halfDiff m p' p hp' hp),
    eq_sub_of_add_eq h3]
  rw [show Minkowski.dot ![m, 0, 0, 0] ![m, 0, 0, 0] = -m ^ 2 by simp [Minkowski.dot_eq, pow_two],
    show Minkowski.dot (0 : Fin 4 → ℝ) 0 = 0 by simp [Minkowski.dot_eq]] at h2
  nlinarith only [h2, mul_nonneg hk (sub_nonneg.2 hR)]

/-- The numerator of the electron slot `i`, a polynomial in the loop momenta. -/
noncomputable def limEl (f : Fin 10) (j : Fin 5) (m : ℝ) (p' p : Fin 4 → ℝ) (i : Fin 6) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4) ℂ) :=
  Matrix.of fun s t => sdProductPoly (limA f j) (limP j p' p)
    (fun l => if l = i.castLE (by decide) then sdElectronPoly m s t else 1) 1

/-- The numerator of `seDiag f j`: the vertex `μ`, with the photon indices contracted. -/
noncomputable def limPoly (f : Fin 10) (j : Fin 5) (m : ℝ) (p' p : Fin 4 → ℝ) (μ s t : Fin 4) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  ∑ r : Fin 3 → Fin 4, C (∏ c, sdTraceMetricSign (r c)) * line13
    (fun i => (seCtVertex (seTracePhotonOrder f) j r μ i).map C) (limEl f j m p' p) s t

theorem limPoly_eval (f : Fin 10) (j : Fin 5) (m : ℝ) (p' p : Fin 4 → ℝ) (μ s t : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) : loopParamEval (limPoly f j m p' p μ s t) ℓ =
      ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        line13 (seCtVertex (seTracePhotonOrder f) j r μ) (fun i => electronNumerator m
          (lineMomentum (limA f j) (limP j p' p) (i.castLE (by decide)) ℓ)) s t := by
  let e : MvPolynomial (Fin 3 × Fin 4) ℂ →+* ℂ := eval fun i => (ℓ i.1 i.2 : ℂ)
  have hG : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (M.map C).map e = M := fun M => by ext; simp [e]
  have hE : ∀ i, (limEl f j m p' p i).map e = electronNumerator m
      (lineMomentum (limA f j) (limP j p' p) (i.castLE (by decide)) ℓ) := fun i => by
    ext s t
    refine (sd_productPoly_eval_real (n := 11) _ _ _ 1 ℓ).trans ?_
    rw [one_mul, Finset.prod_eq_single (i.castLE (by decide)) (fun l _ hl => by simp [hl])
      (by simp), ite_eq_left rfl, sd_electronPoly_eval]
  change e _ = _
  simp only [limPoly, map_sum, map_mul]
  refine Finset.sum_congr rfl fun r _ => congrArg₂ _ (eval_C _) ?_
  change Matrix.map (line13 _ _) e s t = _
  simp only [line13, Matrix.map_mul, hG, hE]

/-- One power of the momentum of each electron slot. -/
def limDeg (i : Fin 12) : ℕ := if i.val < 6 then 1 else 0

theorem grows_limPoly (f : Fin 10) (j : Fin 5) (m : ℝ) (p' p : Fin 4 → ℝ) (μ s t : Fin 4) :
    Grows (limA f j) (limP j p' p) limDeg (limPoly f j m p' p μ s t) := by
  refine Grows.sum _ fun r => ?_
  let G := seCtVertex (seTracePhotonOrder f) j r μ
  have hG : ∀ i s t, Grows (limA f j) (limP j p' p) 0 ((G i).map C s t) := fun i s t => .const _
  have hE : ∀ i s t, Grows _ _ _ (limEl f j m p' p i s t) := fun i s t =>
    .line _ (sd_electronPoly_degree m s t)
  have h := (Grows.const (∏ c, sdTraceMetricSign (r c))).mul (.matrix_mul (.matrix_mul (.matrix_mul
    (.matrix_mul (.matrix_mul (.matrix_mul (.matrix_mul (.matrix_mul (.matrix_mul (.matrix_mul
      (.matrix_mul (.matrix_mul (hG 6) (hE 5)) (hG 5)) (hE 4)) (hG 4)) (hE 3)) (hG 3)) (hE 2))
        (hG 2)) (hE 1)) (hG 1)) (hE 0)) (hG 0) s t)
  refine Eq.mp (congrArg (Grows (limA f j) (limP j p' p) · _) ?_) h
  funext i
  fin_cases i <;> rfl

theorem limRow_f3h : limRow 7 0 = ![![-1, 0, 0], ![-1, 0, 0], ![-1, -1, 0], ![-1, 0, 0],
    ![-1, 0, -1], ![-1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by decide +kernel

/-- **`hV` for f3h, `j = 0`**, at every on-shell pair with `q² ≥ 0`. -/
theorem limV_f3h {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) : ∀ x ∈ simplexSet 11,
      symanzikU (limA 7 0) (simplexPoint x) ≠ 0 → (min m mγ / 2) ^ 2 ≤
        symanzikV (limA 7 0) (limP 0 p' p) (limM m mγ Λ) (simplexPoint x) := fun x hx hU =>
  limV_ge 7 0 (by rw [limRow_f3h]; decide +kernel) (by positivity)
    (by linarith [min_le_left m mγ]) (by linarith [min_le_right m mγ]) hΛ hp' hp hq
    (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU

/-- **`hDom` for f3h, `j = 0`**: the exponents are `8, 4, 4, 1, 1` on the rows of `k₁`, `k₂`,
`k₃`, `k₁ + k₂`, `k₁ + k₃`. -/
theorem limDom_f3h (m : ℝ) (p' p : Fin 4 → ℝ) (μ s t : Fin 4) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : (Fin 11 → ℝ) × (Fin 3 → Fin 4 → ℝ) => euclNumeratorMajorantLoopParam
      (limA 7 0) (limP 0 p' p) (limPoly 7 0 m p' p μ s t) c z.1 z.2)
      ((volume.restrict (simplexSet 11)).prod volume) := by
  refine integrable_majorant_of_grows (fun i => limRow 7 0 (limCls i))
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
    ![0, 0, 3, 0, 4, 0, 0, 1, 2, 0, 1, 2] (by rw [limRow_f3h]; decide +kernel)
    (grows_limPoly 7 0 m p' p μ s t) (by decide) (basisCrit_of_critB (by decide +kernel))
    (fun y hy => ?_) hc
  funext r
  have h := hy (r.natAdd 6 |>.castLE (by decide))
  fin_cases r <;> simpa [limRow_f3h, limCls, Fin.sum_univ_three] using h

end QED.ChainProof.SetEThree

end
