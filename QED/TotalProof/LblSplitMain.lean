/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStatements
import QED.TotalProof.LblAvgLimit
import QED.TotalProof.LblRedEval

/-!
# From the parts of the certificate to `CertForm`

`certAssembly`: the statement `CertAssembly`. The integrand of `startLoop` minus `16 Q₁² Q₂² Q₃²`
times the integrand of `masterSum` is a combination of `angleTerm`, `partA`, `partB`, `partO` with
four coefficients on the triangle (`splitDiff`). The partner with the lengths exchanged is taken at
the exchanged point; then the four sums of coefficients are the integrands of `CertZero`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### Integrability -/

/-- The closed triangle. -/
private def closedTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private theorem isCompact_closedTri : IsCompact closedTri := by
  have h : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset ?_ fun p hp =>
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem integrableOn_tri {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f closedTri) :
    IntegrableOn f tri :=
  (hf.integrableOn_compact isCompact_closedTri).mono_set
    fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

section Continuity

variable {s₁ s₂ s₃ : ℝ}

private theorem denA_pos_closed (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) {p : ℝ × ℝ}
    (hp : p ∈ closedTri) : 0 < denA s₃ s₁ s₂ p.1 p.2 := by
  have hz : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
  have a := mul_nonneg h3.le (mul_nonneg hp.1 hp.2.1)
  have b := mul_nonneg h1.le (mul_nonneg hp.1 hz)
  have c := mul_nonneg h2.le (mul_nonneg hp.2.1 hz)
  unfold denA
  linarith

private theorem continuous_denA : Continuous fun p : ℝ × ℝ => denA s₃ s₁ s₂ p.1 p.2 := by
  unfold denA; fun_prop

private theorem continuousOn_div_den (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) {c : ℝ}
    (hc : c ≠ 0) (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p => f p / (c * denA s₃ s₁ s₂ p.1 p.2 ^ k)) closedTri :=
  hf.continuousOn.div (continuous_const.mul (continuous_denA.pow k)).continuousOn
    fun _ hp => mul_ne_zero hc (pow_pos (denA_pos_closed h1 h2 h3 hp) k).ne'

private theorem continuousOn_loopStd (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) (i : Fin 12) :
    ContinuousOn (fun p : ℝ × ℝ => loopStd s₁ s₂ s₃ p.1 p.2 i) closedTri := by
  have hD : ContinuousOn (fun p : ℝ × ℝ => denA s₃ s₁ s₂ p.1 p.2) closedTri :=
    continuous_denA.continuousOn
  have h0 : ∀ p ∈ closedTri, denA s₃ s₁ s₂ p.1 p.2 ≠ 0 :=
    fun p hp => (denA_pos_closed h1 h2 h3 hp).ne'
  have h1' := h1.ne'
  have h2' := h2.ne'
  fin_cases i <;> simp only [loopStd, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
    Fin.mk_one] <;>
    fun_prop (disch := intro p hp; have := h0 p hp; simp [this, h1', h2'])

private theorem continuousOn_startCoef (h1 : 0 < s₁) (h2 : 0 < s₂) {g : ℝ}
    (h3 : 0 < s₁ + s₂ - 2 * g) (i j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => startCoef i j s₁ s₂ g p.1 p.2) closedTri := by
  have hP (q : QED.ChainProof.SetDModel.DomPoly) : Continuous fun p : ℝ × ℝ =>
      startEval (fun a b => if a = i ∧ b = j then (1 : ℝ) else 0) ![s₁, s₂, g, 1, p.1, p.2] q := by
    refine continuous_startEval (M := fun _ a b => if a = i ∧ b = j then (1 : ℝ) else 0)
      (v := fun p : ℝ × ℝ => ![s₁, s₂, g, 1, p.1, p.2]) (fun _ _ => continuous_const)
      (fun k => ?_) q
    fin_cases k <;> simp <;> fun_prop
  have hd (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) := by
    simpa only [one_mul] using continuousOn_div_den h1 h2 h3 one_ne_zero k hf
  unfold startCoef startSum
  exact ((hd 3 (hP _)).add (hd 2 (hP _))).add (by simpa only [pow_one] using hd 1 (hP startPoly₂))

private theorem continuousOn_stdSum (h1 : 0 < s₁) (h2 : 0 < s₂) {g : ℝ}
    (h3 : 0 < s₁ + s₂ - 2 * g) (c : ℝ → ℝ → ℝ → Fin 12 → ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => stdSum c s₁ s₂ g p.1 p.2) closedTri := by
  unfold stdSum
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (continuousOn_loopStd h1 h2 h3 i))

/-- One coefficient of the difference of the two integrands. -/
private noncomputable def splitDiff (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → Fin 12 → ℝ)
    (s₁ s₂ g : ℝ) (p : ℝ × ℝ) : ℝ := f s₁ s₂ g p.1 p.2 - stdSum c s₁ s₂ g p.1 p.2

private theorem integrable_splitDiff (h1 : 0 < s₁) (h2 : 0 < s₂) {g : ℝ}
    (h3 : 0 < s₁ + s₂ - 2 * g) :
    IntegrableOn (splitDiff (startCoef 0 0) certX s₁ s₂ g) tri ∧
      IntegrableOn (splitDiff startA certA s₁ s₂ g) tri ∧
      IntegrableOn (splitDiff startB certB s₁ s₂ g) tri ∧
      IntegrableOn (splitDiff startO certO s₁ s₂ g) tri := by
  have hs := continuousOn_startCoef h1 h2 h3
  have h01 := hs 0 1
  have h10 := hs 1 0
  have h02 := hs 0 2
  have h20 := hs 2 0
  have h11 := hs 1 1
  have hc := continuousOn_stdSum h1 h2 h3
  refine ⟨integrableOn_tri ((hs 0 0).sub (hc certX)), integrableOn_tri (.sub ?_ (hc certA)),
    integrableOn_tri (.sub ?_ (hc certB)), integrableOn_tri (.sub ?_ (hc certO))⟩
  · unfold startA; fun_prop
  · unfold startB; fun_prop
  · unfold startO; fun_prop

end Continuity

/-! ### The difference of the two sides for one ordering of the lengths -/

variable {Q₁ Q₂ t m : ℝ}

private theorem third_eq (Q₁ Q₂ t : ℝ) :
    Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) = thirdSq Q₁ Q₂ t := by unfold thirdSq; ring

/-- The difference of the two integrands. -/
private noncomputable def fourDiff (Q₁ Q₂ t m : ℝ) (p : ℝ × ℝ) : ℝ :=
  splitDiff (startCoef 0 0) certX (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) p * angleTerm Q₁ Q₂ t m +
    splitDiff startA certA (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) p * partA Q₁ Q₂ t m +
    splitDiff startB certB (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) p * partB Q₁ Q₂ t m +
    splitDiff startO certO (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) p * partO Q₁ Q₂ t m

private theorem loop_sub_master (hL : LoopStdForm) (hK : KernelSplit) (hA : StartSplit)
    (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) (ht' : t < 1) (hm : 0 < m) :
    startLoop Q₁ Q₂ t m - 16 * (Q₁ ^ 2 * Q₂ ^ 2 * thirdSq Q₁ Q₂ t) * masterSum Q₁ Q₂ t m =
      ∫ p in tri, fourDiff Q₁ Q₂ t m p := by
  have s1 : 0 < Q₁ ^ 2 := pow_pos h1 2
  have s2 : 0 < Q₂ ^ 2 := pow_pos h2 2
  have s3 := thirdSq_pos h1 h2 ht
  have s3' : 0 < Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) := by rwa [third_eq]
  have hc := continuousOn_startCoef s1 s2 s3'
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h02 := hc 0 2
  have h20 := hc 2 0
  have h11 := hc 1 1
  have hiA : IntegrableOn (fun p : ℝ × ℝ => startAvg Q₁ Q₂ t m p.1 p.2) tri := by
    refine integrableOn_tri ?_
    simp only [hA Q₁ Q₂ t m _ _ h1 h2 hm, startA, startB, startO]
    fun_prop
  have hiL (i : Fin 12) : IntegrableOn (fun p : ℝ × ℝ => kernel Q₁ Q₂ t m i *
      loopStd (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i) tri :=
    integrableOn_tri (continuousOn_const.mul (continuousOn_loopStd s1 s2 s3 i))
  have eM : masterSum Q₁ Q₂ t m = ∫ p in tri, ∑ i, kernel Q₁ Q₂ t m i *
      loopStd (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i := by
    rw [integral_finsetSum _ fun i _ => hiL i, masterSum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hL Q₁ Q₂ t h1 h2 ht ht' i]
  rw [startLoop, ← setIntegral_tri_interval hiA, eM, ← integral_const_mul,
    ← integral_sub hiA ((integrable_finsetSum _ fun i _ => hiL i).const_mul _)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have e (c : Fin 12 → ℝ) (X : ℝ) :
      ∑ i, c i * X * loopStd (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i =
        (∑ i, c i * loopStd (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i) * X := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hA Q₁ Q₂ t m _ _ h1 h2 hm, hK Q₁ Q₂ t m h1 h2 ht ht' hm, fourDiff, splitDiff, stdSum,
    third_eq, add_mul, Finset.sum_add_distrib, e]
  ring

/-! ### The exchange of the lengths -/

private theorem thirdSq_swap : thirdSq Q₂ Q₁ t = thirdSq Q₁ Q₂ t := by unfold thirdSq; ring

private theorem angleTerm_swap : angleTerm Q₂ Q₁ t m = angleTerm Q₁ Q₂ t m := by
  have h : angleZ Q₂ Q₁ m = angleZ Q₁ Q₂ m := by unfold angleZ; ring
  rw [angleTerm, angleTerm, h, mul_comm Q₂ Q₁]

private theorem partA_swap : partA Q₂ Q₁ t m = partB Q₁ Q₂ t m := by
  rw [partA, partB, angleTerm_swap]

private theorem partB_swap : partB Q₂ Q₁ t m = partA Q₁ Q₂ t m := by
  rw [partA, partB, angleTerm_swap]

private theorem partO_swap : partO Q₂ Q₁ t m = partO Q₁ Q₂ t m := by
  rw [partO, partO, angleTerm_swap, mul_comm (Q₂ ^ 2)]

/-- **The assembly**: the certificate from its parts. -/
theorem certAssembly : CertAssembly := by
  intro hL hK hA ⟨zX, zAB, zO⟩ Q₁ Q₂ t m h1 h2 ht ht' hm
  have s1 : 0 < Q₁ ^ 2 := pow_pos h1 2
  have s2 : 0 < Q₂ ^ 2 := pow_pos h2 2
  have s3 : 0 < Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) := by
    rw [third_eq]; exact thirdSq_pos h1 h2 ht
  have s3' : 0 < Q₂ ^ 2 + Q₁ ^ 2 - 2 * -(Q₁ * Q₂ * t) := by rwa [add_comm (Q₂ ^ 2)]
  have e1 := loop_sub_master hL hK hA h1 h2 ht ht' hm
  have e2 := loop_sub_master hL hK hA h2 h1 ht ht' hm
  rw [← setIntegral_tri_swap] at e2
  simp only [fourDiff, thirdSq_swap (Q₁ := Q₁) (Q₂ := Q₂), angleTerm_swap (Q₁ := Q₁) (Q₂ := Q₂),
    partA_swap (Q₁ := Q₁) (Q₂ := Q₂), partB_swap (Q₁ := Q₁) (Q₂ := Q₂),
    partO_swap (Q₁ := Q₁) (Q₂ := Q₂), mul_comm Q₂ Q₁, mul_comm (Q₂ ^ 2) (Q₁ ^ 2)] at e1 e2
  obtain ⟨iX, iA, iB, iO⟩ := integrable_splitDiff s1 s2 s3
  obtain ⟨jX, jA, jB, jO⟩ := integrable_splitDiff s2 s1 s3'
  replace jX := integrableOn_tri_swap jX
  replace jA := integrableOn_tri_swap jA
  replace jB := integrableOn_tri_swap jB
  replace jO := integrableOn_tri_swap jO
  have zX' := zX _ _ _ s1 s2 s3
  have zA' := zAB _ _ _ s1 s2 s3
  have zB' := zAB _ _ _ s2 s1 s3'
  have zO' := zO _ _ _ s1 s2 s3
  rw [← setIntegral_tri_swap] at zB'
  have four {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn f₁ tri) (h₂ : IntegrableOn f₂ tri)
      (h₃ : IntegrableOn f₃ tri) (h₄ : IntegrableOn f₄ tri) (a b c d : ℝ) :
      ∫ p in tri, (f₁ p * a + f₂ p * b + f₃ p * c + f₄ p * d) = (∫ p in tri, f₁ p) * a +
        (∫ p in tri, f₂ p) * b + (∫ p in tri, f₃ p) * c + (∫ p in tri, f₄ p) * d := by
    have k₁ := h₁.mul_const a
    have k₂ := h₂.mul_const b
    have k₃ := h₃.mul_const c
    have k₄ := h₄.mul_const d
    rw [integral_add (by exact (k₁.add k₂).add k₃) k₄, integral_add (by exact k₁.add k₂) k₃,
      integral_add k₁ k₂]
    simp only [integral_mul_const]
  rw [four iX iA iB iO] at e1
  rw [four jX jA jB jO] at e2
  have wX := (integral_add iX jX).symm.trans zX'
  have wA := (integral_add iA jB).symm.trans zA'
  have wB := (integral_add jA iB).symm.trans zB'
  have wO := (integral_add iO jO).symm.trans zO'
  linear_combination e1 + e2 + angleTerm Q₁ Q₂ t m * wX + partA Q₁ Q₂ t m * wA +
    partB Q₁ Q₂ t m * wB + partO Q₁ Q₂ t m * wO

end QED.TotalProof.Lbl

end
