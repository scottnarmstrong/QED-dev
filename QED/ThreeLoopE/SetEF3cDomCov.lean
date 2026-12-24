/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomSize
public import QED.ThreeLoopE.SetEF3cDomCls
public import QED.ThreeLoopE.SetEF3cDomChange
import QED.ThreeLoopE.SetEF3cDomCls0
import QED.ThreeLoopE.SetEF3cDomCls1
import QED.ThreeLoopE.SetEF3cDomCls2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numerator of f3c is bounded by the checked classes

`cNum_low_le`: at the corner `co` the numerator without its leading part is bounded by the class
`cCls co yl zl`. `cG_le`: the leading coefficient of the block `P` is bounded by `cLead co`.
`ovGain_le`: the gain from the shift of the last block is bounded by the factors `ovTail`.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial SetEOv

private theorem real_bounds {w v b c G c₁ c₂ g : ℝ} (w0 : 0 ≤ w) (v0 : 0 ≤ v) (b0 : 0 ≤ b)
    (c0 : 0 ≤ c) (G0 : 0 ≤ G) (b1 : |c₁| = b) (b2 : |c₂| = c) (hg : |g| ≤ G) :
    |w * (1 / 2) * (c₁ + c₂ * g)| ≤ w * b + w * c * G ∧ |w * (1 / 2) * g| ≤ w * G ∧
      w * (1 / 2) * (c₁ + c₂ * g) ^ 2 ≤ w * b ^ 2 + w * c ^ 2 * G ^ 2 ∧
      0 ≤ w * (1 / 2) * (c₁ + c₂ * g) ^ 2 ∧
      |w * (1 / 2) * ((c₁ + c₂ * g) * g)| ≤ w * b * G + w * c * G ^ 2 ∧
      w * (1 / 2) * g ^ 2 ≤ w * G ^ 2 ∧ 0 ≤ w * (1 / 2) * g ^ 2 ∧
      |v * (1 / 2) * c₂| ≤ v * c ∧ c₂ ^ 2 = c ^ 2 := by
  -- the combination of the two coefficients
  have m1 : |c₁ + c₂ * g| ≤ b + c * G := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, b1, b2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg c0)
  have m0 := abs_nonneg (c₁ + c₂ * g)
  have g2 : g ^ 2 ≤ G ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have q2 : c₂ ^ 2 = c ^ 2 := by rw [← b2, sq_abs]
  have mm : (c₁ + c₂ * g) ^ 2 ≤ 2 * (b ^ 2 + c ^ 2 * G ^ 2) := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ m0 m1 2
    nlinarith [sq_nonneg (b - c * G)]
  have mg : |(c₁ + c₂ * g) * g| ≤ b * G + c * G ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul m1 hg (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have w2 : 0 ≤ w * (1 / 2) := by positivity
  have t4 : |w * (1 / 2) * (c₁ + c₂ * g)| ≤ w * b + w * c * G := by
    rw [abs_mul, abs_of_nonneg w2]
    have := mul_le_mul_of_nonneg_left m1 w2
    have : 0 ≤ w * (b + c * G) := by positivity
    linarith
  have t5 : |w * (1 / 2) * g| ≤ w * G := by
    rw [abs_mul, abs_of_nonneg w2]
    have := mul_le_mul_of_nonneg_left hg w2
    have : 0 ≤ w * G := by positivity
    linarith
  have t6 : w * (1 / 2) * (c₁ + c₂ * g) ^ 2 ≤ w * b ^ 2 + w * c ^ 2 * G ^ 2 := by
    have := mul_le_mul_of_nonneg_left mm w2; linarith
  have t60 : 0 ≤ w * (1 / 2) * (c₁ + c₂ * g) ^ 2 := by positivity
  have t7 : |w * (1 / 2) * ((c₁ + c₂ * g) * g)| ≤ w * b * G + w * c * G ^ 2 := by
    rw [abs_mul, abs_of_nonneg w2]
    have := mul_le_mul_of_nonneg_left mg w2
    have : 0 ≤ w * (b * G + c * G ^ 2) := by positivity
    linarith
  have t8 : w * (1 / 2) * g ^ 2 ≤ w * G ^ 2 := by
    have := mul_le_mul_of_nonneg_left g2 w2
    have : 0 ≤ w * G ^ 2 := by positivity
    linarith
  have t80 : 0 ≤ w * (1 / 2) * g ^ 2 := by positivity
  have v7 : |v * (1 / 2) * c₂| ≤ v * c := by
    rw [abs_mul, abs_of_nonneg (by positivity), b2]
    have : 0 ≤ v * c := by positivity
    linarith
  exact ⟨t4, t5, t6, t60, t7, t8, t80, v7, q2⟩

section Pos

variable {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i)
include h

/-- The coupling is bounded by the letter. -/
private theorem bG_abs : |bG α| ≤ (bPt α).cpl := by
  have hV := bV_pos h; have hW := bW_pos h
  have h1 := h 1; have h4 := h 4; have h5 := h 5; have h6 := h 6
  have e : (bPt α).cpl = (α 4 * α 6 + α 1 * α 5) / (bV α * bW α) := by
    simp only [OvPt.cpl, bPt]; field_simp
  rw [e, bG, abs_div, abs_of_pos (mul_pos hV hW)]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (mul_pos hV hW).le <;>
    nlinarith [mul_pos h4 h6, mul_pos h1 h5]

private theorem frac_sum : α 1 / bV α + (α 4 / bV α + (α 5 / bV α + α 6 / bV α)) = 1 :=
  (bPt_ok h).sum

/-- The coefficients at a corner are the letters. -/
private theorem corner_coef (co : ℕ) :
    |(cMu co : ℝ) - bR α| = ((bPt α).let₃ co).2.1 ∧
      |(cNuC co : ℝ) - bQ α| = ((bPt α).let₃ co).2.2 := by
  have hV := bV_pos h
  have p := fun i => div_pos (h i) hV
  have p1 := p 1; have p4 := p 4; have p5 := p 5; have p6 := p 6
  have hs := frac_sum h
  have eR : bR α = α 4 / bV α + α 5 / bV α := by unfold bR; ring
  have eQ : bQ α = α 5 / bV α + α 6 / bV α := by unfold bQ; ring
  rw [eR, eQ]
  rcases co with _ | _ | _ | co <;> simp only [cMu, cNuC, OvPt.let₃, bPt] <;> push_cast <;>
    constructor <;> first
      | (rw [abs_of_nonneg (by linarith)]; linarith)
      | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- The means are bounded by the letters. -/
private theorem mean_le (co : ℕ) {k : ℕ} (hk : k ≤ 2) (μ ν : ℤ) :
    |cCov μ ν α k| ≤ cSize co (bPt α) k := by
  have ok := bPt_ok h
  have hV := bV_pos h
  have p := fun i => div_pos (h i) hV
  have p1 := p 1; have p4 := p 4; have p5 := p 5; have p6 := p 6
  have z0 : 0 < bZ α := ok.z₀
  have y0 : 0 < bY α := ok.y₀
  have hg := bG_abs h
  have s2 : |bY α + bG α * bZ α| ≤ bY α + (bPt α).cpl * bZ α := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos y0, abs_mul, abs_of_pos z0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hg z0.le)
  interval_cases k
  · simp only [cCov, cSize, cS_zero h, abs_of_pos z0]; exact le_rfl
  · have eR : bR α = α 4 / bV α + α 5 / bV α := by unfold bR; ring
    have eQ : bQ α = α 5 / bV α + α 6 / bV α := by unfold bQ; ring
    have e1 : (α 4 + α 5 + α 6) / bV α = α 4 / bV α + (α 5 / bV α + α 6 / bV α) := by ring
    simp only [cCov, cSize]
    rw [cS_one h, cS_two h, cS_zero h, e1]
    have r0 : 0 < bR α := by rw [eR]; positivity
    have q0 : 0 < bQ α := by rw [eQ]; positivity
    have k1 := abs_sub (α 4 / bV α + (α 5 / bV α + α 6 / bV α) - bR α * bZ α)
      (bQ α * (bY α + bG α * bZ α))
    have k2 := abs_sub (α 4 / bV α + (α 5 / bV α + α 6 / bV α)) (bR α * bZ α)
    rw [abs_mul (bQ α), abs_of_pos q0] at k1
    rw [abs_of_pos (mul_pos r0 z0), abs_of_pos (add_pos p4 (add_pos p5 p6))] at k2
    have k3 := mul_le_mul_of_nonneg_left s2 q0.le
    refine (k1.trans (add_le_add k2 k3)).trans (le_of_eq ?_)
    rw [eR, eQ]; simp only [bPt]; ring
  · simp only [cCov, cSize]; rw [cS_two h]; exact s2

/-- The covariances at a corner are bounded by the letters. -/
private theorem cov_le {co k : ℕ} (h3 : 3 ≤ k) :
    |cCov (cMu co) (cNuC co) α k| ≤ cSize co (bPt α) k ∧
      (∀ s, |cCov₀ (cNuC co) s α k| ≤ cSize co (bPt α) k) ∧
      (∀ s, |cCov₀ (cNuC co) s α k| ≤ cSize₀ co (bPt α) k) ∧
      ∀ s, |cCov (cMu co) (cNuC co) α k - cCov₀ (cNuC co) s α k| ≤ cSizeT co (bPt α) k := by
  obtain ⟨e3, e4, e5, e6, e7, e8⟩ := cCov_eq h (cMu co) (cNuC co) rfl rfl
  obtain ⟨b1, b2⟩ := corner_coef h co
  have hg := bG_abs h
  have hV := bV_pos h; have hW := bW_pos h; have hT := bT_pos h
  set c₁ : ℝ := (cMu co : ℝ) - bR α with hc₁
  set c₂ : ℝ := (cNuC co : ℝ) - bQ α with hc₂
  set b := ((bPt α).let₃ co).2.1 with hb
  set c := ((bPt α).let₃ co).2.2 with hc
  set G := (bPt α).cpl with hG
  have G0 : 0 ≤ G := (abs_nonneg _).trans hg
  have b0 : 0 ≤ b := by rw [← b1]; exact abs_nonneg _
  have c0 : 0 ≤ c := by rw [← b2]; exact abs_nonneg _
  have iV : (bPt α).V⁻¹ = 1 / bV α := (one_div _).symm
  have iW : (bPt α).W⁻¹ = 1 / bW α := (one_div _).symm
  have iT : (bPt α).T⁻¹ = 1 / bT α := (one_div _).symm
  set u := 1 / bV α with hu
  set v := 1 / bW α with hv
  set w := 1 / bT α with hw
  have u0 : 0 < u := one_div_pos.2 hV
  have v0 : 0 < v := one_div_pos.2 hW
  have w0 : 0 < w := one_div_pos.2 hT
  have mm := real_bounds w0.le v0.le b0 c0 G0 b1 b2 hg
  obtain ⟨t4, t5, t6, t60, t7, t8, t80, v7, q2⟩ := mm
  have f3 : 1 / (2 * bT α) = w * (1 / 2) := by rw [hw]; field_simp
  have f4 : (c₁ + c₂ * bG α) / (2 * bT α) = w * (1 / 2) * (c₁ + c₂ * bG α) := by
    rw [hw]; field_simp
  have f5 : bG α / (2 * bT α) = w * (1 / 2) * bG α := by rw [hw]; field_simp
  have f6 : (c₁ + c₂ * bG α) ^ 2 / (2 * bT α) = w * (1 / 2) * (c₁ + c₂ * bG α) ^ 2 := by
    rw [hw]; field_simp
  have f7 : (c₁ + c₂ * bG α) * bG α / (2 * bT α) = w * (1 / 2) * ((c₁ + c₂ * bG α) * bG α) := by
    rw [hw]; field_simp
  have f8 : bG α ^ 2 / (2 * bT α) = w * (1 / 2) * bG α ^ 2 := by rw [hw]; field_simp
  have f9 : 1 / (2 * bV α) = u * (1 / 2) := by rw [hu]; field_simp
  have f10 : c₂ ^ 2 / (2 * bW α) = v * (1 / 2) * c ^ 2 := by rw [hv, q2]; field_simp
  have f11 : c₂ / (2 * bW α) = v * (1 / 2) * c₂ := by rw [hv]; field_simp
  have f12 : 1 / (2 * bW α) = v * (1 / 2) := by rw [hv]; field_simp
  have w2 : 0 ≤ w * (1 / 2) := by positivity
  have v6 : 0 ≤ v * c ^ 2 := by positivity
  have x1 : 0 ≤ w * b ^ 2 := by positivity
  have x2 : 0 ≤ w * c ^ 2 * G ^ 2 := by positivity
  have x3 : 0 ≤ w * b * G + w * c * G ^ 2 := by positivity
  have x4 : 0 ≤ w * G ^ 2 := by positivity
  have x5 : 0 ≤ w * b + w * c * G := by positivity
  have x6 : 0 ≤ w * G := by positivity
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e3, f3, cSize, cSizeT, cSize₀, cCov₀, iT, sub_zero, abs_zero, le_refl,
      implies_true, true_and]
    rw [abs_of_nonneg w2]
    exact ⟨by linarith, fun _ => w0.le, fun _ => by linarith⟩
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e4, f4, cSize, cSizeT, cSize₀, cCov₀, iT, sub_zero, abs_zero, le_refl]
    exact ⟨t4, fun _ => x5, fun _ => trivial, fun _ => t4⟩
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e5, f5, cSize, cSizeT, cSize₀, cCov₀, iT, sub_zero, abs_zero, le_refl]
    exact ⟨t5, fun _ => x6, fun _ => trivial, fun _ => t5⟩
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e6, cSize, cSizeT, cSize₀, cCov₀, iT, iV, iW, ← hc₂, f6, f9, f10]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), add_sub_cancel_left,
      abs_of_nonneg t60]
    exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith, fun _ => t6⟩
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e7, cSize, cSizeT, cSize₀, cCov₀, iT, iW, ← hc₂, f7, f11, add_sub_cancel_left]
    exact ⟨(abs_add_le _ _).trans (by linarith), fun _ => by linarith, fun _ => v7, fun _ => t7⟩
  · simp only [zero_add, Nat.reduceAdd]
    simp only [e8, cSize, cSizeT, cSize₀, cCov₀, iT, iW, f8, f12, add_sub_cancel_left]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg t80]
    exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith, fun _ => t8⟩
  · simp [cCov, cCov₀, cSize, cSizeT, cSize₀]

end Pos

/-! ### The numerator -/

private theorem cls_ok0 : ∀ yl zl : Bool, ovClsOk 4 4 4 zl (yl && zl) (cCls 0 yl zl) = true
  | false, false => cCls000_ok
  | true, false => cCls000_ok
  | false, true => cCls010_ok
  | true, true => cCls011_ok

private theorem cls_ok1 : ∀ yl zl : Bool, ovClsOk 3 4 4 zl false (cCls 1 yl zl) = true
  | false, false => cCls100_ok
  | true, false => cCls100_ok
  | false, true => cCls110_ok
  | true, true => cCls110_ok

private theorem cls_ok2 : ∀ yl zl : Bool, ovClsOk 3 4 3 zl false (cCls 2 yl zl) = true
  | false, false => cCls200_ok
  | true, false => cCls200_ok
  | false, true => cCls210_ok
  | true, true => cCls210_ok

private theorem cls_ok3 : ∀ yl zl : Bool, ovClsOk 4 4 3 zl false (cCls 3 yl zl) = true
  | false, false => cCls300_ok
  | true, false => cCls300_ok
  | false, true => cCls310_ok
  | true, true => cCls310_ok

/-- The limits of the diagonal powers at a corner. -/
private theorem limits {co : ℕ} (hco : co ≤ 3) :
    ∃ l₃ l₆ l₈ : ℕ, (if cMu co = 0 then 4 else 3) ≤ l₃ ∧ 4 ≤ l₆ ∧
      (if cNuC co = 0 then 4 else 3) ≤ l₈ ∧ ovLeadOk l₆ l₈ (cLead co) = true ∧
      ∀ yl zl : Bool, ∃ soft : Bool, (soft = true → co = 0) ∧
        ovClsOk l₃ l₆ l₈ zl soft (cCls co yl zl) = true := by
  interval_cases co
  · exact ⟨4, 4, 4, by decide, le_rfl, by decide, cLead0_ok,
      fun yl zl => ⟨yl && zl, fun _ => rfl, cls_ok0 yl zl⟩⟩
  · exact ⟨3, 4, 4, by decide, le_rfl, by decide, cLead1_ok,
      fun yl zl => ⟨false, by simp, cls_ok1 yl zl⟩⟩
  · exact ⟨3, 4, 3, by decide, le_rfl, by decide, cLead2_ok,
      fun yl zl => ⟨false, by simp, cls_ok2 yl zl⟩⟩
  · exact ⟨4, 4, 3, by decide, le_rfl, by decide, cLead3_ok,
      fun yl zl => ⟨false, by simp, cls_ok3 yl zl⟩⟩

theorem cCls_nn {co : ℕ} (hco : co ≤ 3) (yl zl : Bool) : ovClsNN (cCls co yl zl) = true := by
  interval_cases co <;> cases zl <;> cases yl
  exacts [cCls000_nn, cCls000_nn, cCls010_nn, cCls011_nn, cCls100_nn, cCls100_nn, cCls110_nn,
    cCls110_nn, cCls200_nn, cCls200_nn, cCls210_nn, cCls210_nn, cCls300_nn, cCls300_nn, cCls310_nn,
    cCls310_nn]

theorem cLead_nn {co : ℕ} (hco : co ≤ 3) : ovClsNN (cLead co) = true := by
  interval_cases co
  exacts [cLead0_nn, cLead1_nn, cLead2_nn, cLead3_nn]

/-- The leading part with the fraction `z` of the last block. -/
@[expose] noncomputable def cLeadZ (d : ℂ) (α : Fin 8 → ℝ) (z : ℝ) : ℂ :=
  16 * (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4) * ((z : ℂ) * ((d - 2) * z - 2)) *
    cG d (cP22 α) (cP23 α) (cP33 α)

variable {N : MvPolynomial (Fin 10) ℤ} {S : Set ((Fin 8 → ℝ) × ℂ)}

private theorem corner_diag (H : CNumFacts N) (co : ℕ) : CDiag (cMu co) (cNuC co) N :=
  H.diag _ (by rcases co with _ | _ | _ | co <;> simp [cMu]) _
    (by rcases co with _ | _ | _ | co <;> simp [cNuC])

/-- **The numerator without its leading part is bounded by the class.** -/
theorem cNum_low_le (H : CNumFacts N) {co : ℕ} (hco : co ≤ 3) (yl zl : Bool)
    (hS : ∀ i ∈ S, ∀ j, 0 < i.1 j)
    (hd : ∀ i ∈ S, ‖i.2‖ ≤ 5) :
    OvLe S (fun i => (bPt i.1).log₉ co)
      (fun i => ‖aeval (cPt i.2 i.1) N - cLeadZ i.2 i.1 (bZ i.1)‖) (cCls co yl zl) := by
  obtain ⟨l₃, l₆, l₈, h₃, h₆, h₈, -, hc⟩ := limits hco
  obtain ⟨soft, hs, ok⟩ := hc yl zl
  have HS := cSize_sizes (S := S) (pt := fun i => bPt i.1) (fun i hi => bPt_ok (hS i hi)) co zl
    soft hs
  refine (H.corner_bound (corner_diag H co) h₃ h₆ h₈ ok HS (d := fun i => i.2)
    (c := fun k i => cCov (cMu co) (cNuC co) i.1 k)
    (c' := fun k i => cCov₀ (cNuC co) (cCov (cMu co) (cNuC co) i.1) i.1 k)
    (r := fun k i => cSizeT co (bPt i.1) k) hd ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
  · intro k i hi
    rcases le_or_gt k 2 with hk | hk
    · exact mean_le (hS i hi) co hk _ _
    · exact (cov_le (hS i hi) hk).1
  · intro k i hi
    rcases le_or_gt k 2 with hk | hk
    · have := mean_le (hS i hi) co hk (cMu co) (cNuC co)
      interval_cases k <;> exact this
    · exact (cov_le (hS i hi) hk).2.1 _
  · intro k i hi
    rcases le_or_gt k 2 with hk | hk
    · interval_cases k <;> simp [cCov₀, cSizeT]
    · exact (cov_le (hS i hi) hk).2.2.2 _
  · exact fun k h6 h8 => ⟨1, zero_le_one, fun i hi =>
      (cSizeT_eq (bPt_ok (hS i hi)) co h6 h8).le.trans (one_mul _).ge⟩
  · intro k hk i _; interval_cases k <;> rfl
  · intro k h3 h5 i _; interval_cases k <;> rfl
  · intro i hi
    refine le_of_eq ?_
    have e0 : cCov (cMu co) (cNuC co) i.1 0 = bZ i.1 := cS_zero (hS i hi)
    rw [aeval_corner N (cMu co) (cNuC co), aeval_lead₀ (hS i hi), e0, cLeadZ]

/-- **The leading coefficient is bounded by the leading monomials**, at a point with the inner
blocks of f3c. -/
theorem cG_le (H : CNumFacts N) {co : ℕ} (hco : co ≤ 3) (hS : ∀ i ∈ S, ∀ j, 0 < i.1 j)
    (hd : ∀ i ∈ S, ‖i.2 - 4‖ ≤ 1 / 48) {pt : (Fin 8 → ℝ) → OvPt} (ok' : ∀ i ∈ S, (pt i.1).Ok)
    (hpt : ∀ i ∈ S, ∀ k, cSize₀ co (pt i.1) k = cSize₀ co (bPt i.1) k) :
    OvLe S (fun i => (pt i.1).log₉ co)
      (fun i => ‖cG i.2 (cP22 i.1) (cP23 i.1) (cP33 i.1)‖) (cLead co) := by
  obtain ⟨l₃, l₆, l₈, h₃, h₆, h₈, ok, -⟩ := limits hco
  refine (H.lead_bound (corner_diag H co) h₆ h₈ ok (S := S) (fun i hi => (ok' i hi).log₉_neg co)
    (v := fun k i => cSize₀ co (pt i.1) k) (d := fun i => i.2)
    (c := fun k i => cCov₀ (cNuC co) (fun j => if j = 0 then -1 else 0) i.1 k)
    (fun k i hi => (cSize_nonneg (ok' i hi) co k).2) ?_ ?_ ?_ ?_ ?_).mono ?_
  · exact fun k h6 h8 => ⟨1, zero_le_one, fun i hi =>
      (cSize₀_eq (ok' i hi) co h6 h8).le.trans (one_mul _).ge⟩
  · intro i hi
    calc ‖i.2‖ = ‖(i.2 - 4) + 4‖ := by congr 1; ring
      _ ≤ ‖i.2 - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 := by rw [Complex.norm_ofNat]; linarith [hd i hi]
  · exact fun k h6 i hi => ((cov_le (hS i hi) (by omega)).2.2.1 _).trans (hpt i hi k).ge
  · intro k hk i _; interval_cases k <;> simp [cCov₀]
  · intro k h3 h5 i _; interval_cases k <;> rfl
  · intro i hi
    rw [aeval_lead₀ (hS i hi)]
    have b := hd i hi
    have lb : ∀ (a : ℝ), 2 ≤ |4 + a| → ‖i.2 + (a : ℂ)‖ ≥ 1 := fun a ha => by
      have e : ((4 + a : ℝ) : ℂ) = (i.2 + a) - (i.2 - 4) := by push_cast; ring
      have h1 := norm_sub_le (i.2 + (a : ℂ)) (i.2 - 4)
      rw [← e, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    have b0 := lb 0 (by norm_num); have b1 := lb (-1) (by norm_num)
    have b2 := lb (-2) (by norm_num); have b3 := lb 2 (by norm_num); have b4 := lb 4 (by norm_num)
    push_cast at b0 b1 b2 b3 b4
    rw [add_zero] at b0
    rw [← sub_eq_add_neg] at b1 b2
    have e : (16 * (i.2 - 1) * (i.2 - 2) ^ 2 * (i.2 + 2) * (i.2 + 4) *
        ((((fun j : ℕ => if j = 0 then (-1 : ℝ) else 0) 0 : ℝ) : ℂ) * ((i.2 - 2) *
          (((fun j : ℕ => if j = 0 then (-1 : ℝ) else 0) 0 : ℝ) : ℂ) - 2))) =
        16 * ((i.2 - 1) * ((i.2 - 2) ^ 2 * ((i.2 + 2) * ((i.2 + 4) * i.2)))) := by
      simp; ring
    rw [e, norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have m : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun hx hy => by nlinarith
    exact m (by norm_num) (m b1 (m (one_le_pow₀ b2) (m b3 (m b4 b0))))

end QED.ThreeLoopE.SetEF3c

/-! ### The gain from the shift -/

namespace QED.ThreeLoopE.SetEOv

/-- **The gain is bounded by the factors of the checked tables.** -/
theorem ovGain_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : OvPt, p.Ok → ∀ δ : ℝ, 0 < δ →
    δ ≤ 2 * (p.V * p.x₅ * p.x₆ + p.V * p.x₁ * p.x₄ + p.V * p.x₁ * p.x₅ + p.V * p.x₄ * p.x₆) →
      ovGain δ p.T p.z ≤ C * ovSum ovTail p.log := by
  refine ⟨32, by norm_num, fun p h δ δ0 hδ => ?_⟩
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have hT := h.T; have hz := h.z₀
  have lg : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Real.log (p.V * a * b) = Real.log p.V + Real.log a + Real.log b := fun ha hb => by
    rw [Real.log_mul (by positivity) hb.ne', Real.log_mul hV.ne' ha.ne']
  -- the largest term
  have big : ∃ q ∈ ovShiftV, ∃ x : ℝ, 0 < x ∧ δ ≤ 8 * x ∧ Real.log x = 12 * ovDot q p.log := by
    have mem : ∀ q x, q ∈ ovShiftV → 0 < x → δ ≤ 8 * x → Real.log x = 12 * ovDot q p.log →
        ∃ q ∈ ovShiftV, ∃ x : ℝ, 0 < x ∧ δ ≤ 8 * x ∧ Real.log x = 12 * ovDot q p.log :=
      fun q x hq hx hd hl => ⟨q, hq, x, hx, hd, hl⟩
    by_contra hcon
    have c1 := fun hd => hcon (mem [1, 0, 0, 1, 1] (p.V * p.x₅ * p.x₆) (by simp [ovShiftV])
      (by positivity) hd (by rw [lg h5 h6]; simp only [ovDot, OvPt.log]; push_cast; ring))
    have c2 := fun hd => hcon (mem [1, 1, 1] (p.V * p.x₁ * p.x₄) (by simp [ovShiftV])
      (by positivity) hd (by rw [lg h1 h4]; simp only [ovDot, OvPt.log]; push_cast; ring))
    have c3 := fun hd => hcon (mem [1, 1, 0, 1] (p.V * p.x₁ * p.x₅) (by simp [ovShiftV])
      (by positivity) hd (by rw [lg h1 h5]; simp only [ovDot, OvPt.log]; push_cast; ring))
    have c4 := fun hd => hcon (mem [1, 0, 1, 0, 1] (p.V * p.x₄ * p.x₆) (by simp [ovShiftV])
      (by positivity) hd (by rw [lg h4 h6]; simp only [ovDot, OvPt.log]; push_cast; ring))
    linarith [not_le.1 c1, not_le.1 c2, not_le.1 c3, not_le.1 c4]
  obtain ⟨q, hq, x, x0, hx, hl⟩ := big
  have s1 : ovMon (ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 9]) p.log ≤
      ovSum ovTail p.log := ovMon_le_sum (List.mem_append_left _ (List.mem_map_of_mem
        (f := fun q => ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 9]) hq)) _
  have s2 : ovMon (ovAdd (ovSmul 12 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -12]) p.log ≤
      ovSum ovTail p.log := ovMon_le_sum (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun q => ovAdd (ovSmul 12 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -12])
          hq))) _
  have s3 : ovMon (ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15]) p.log ≤
      ovSum ovTail p.log := ovMon_le_sum (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem
          (f := fun q => ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15]) hq)))) _
  have s4 : ovMon (ovAdd (ovSmul 6 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 12]) p.log ≤
      ovSum ovTail p.log := ovMon_le_sum (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem
          (f := fun q => ovAdd (ovSmul 6 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 12]) hq)))) _
  have hlx : ovDot q p.log = Real.log x / 12 := by linarith
  have q8 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
      (Real.rpow_one 8).le
  have q64 : (64 : ℝ) ^ (1 / 4 : ℝ) ≤ 8 := by
    calc (64 : ℝ) ^ (1 / 4 : ℝ) ≤ 64 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 8 := by rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                  norm_num
  have ez : ∀ r : ℝ, p.z ^ r = Real.exp (Real.log p.z * r) := fun r => Real.rpow_def_of_pos hz r
  have t1 : p.z ^ (3 / 4 : ℝ) * (δ / p.T) ^ (1 / 4 : ℝ) ≤ 8 * ovSum ovTail p.log := by
    have a : (δ / p.T) ^ (1 / 4 : ℝ) ≤ 8 * (x / p.T) ^ (1 / 4 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hx hT.le)
        (by norm_num)).trans ?_
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right q8 (by positivity)
    have b : p.z ^ (3 / 4 : ℝ) * (x / p.T) ^ (1 / 4 : ℝ) =
        ovMon (ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 9]) p.log := by
      rw [ez, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ovMon, ovDot_add, ovDot_smul,
        hlx, Real.log_div x0.ne' hT.ne']
      congr 1; simp only [ovDot, OvPt.log]; push_cast; ring
    have := mul_le_mul_of_nonneg_left a (Real.rpow_nonneg hz.le (3 / 4))
    linarith
  have t2 : δ / p.T ≤ 8 * ovSum ovTail p.log := by
    have b : x / p.T = ovMon (ovAdd (ovSmul 12 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -12]) p.log := by
      rw [← Real.exp_log (div_pos x0 hT), ovMon, ovDot_add, ovDot_smul, hlx,
        Real.log_div x0.ne' hT.ne']
      congr 1; simp only [ovDot, OvPt.log]; push_cast; ring
    have := div_le_div_of_nonneg_right hx hT.le
    rw [mul_div_assoc] at this
    linarith
  have t3 : p.z * (δ * p.z) ^ (1 / 4 : ℝ) ≤ 8 * ovSum ovTail p.log := by
    have a : (δ * p.z) ^ (1 / 4 : ℝ) ≤ 8 * (x * p.z) ^ (1 / 4 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hx hz.le)
        (by norm_num)).trans ?_
      rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right q8 (by positivity)
    have b : p.z * (x * p.z) ^ (1 / 4 : ℝ) =
        ovMon (ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15]) p.log := by
      nth_rewrite 1 [← Real.exp_log hz]
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ovMon, ovDot_add, ovDot_smul,
        hlx, Real.log_mul x0.ne' hz.ne']
      congr 1; simp only [ovDot, OvPt.log]; push_cast; ring
    have := mul_le_mul_of_nonneg_left a hz.le
    linarith
  have t4 : p.z * (δ ^ 2 / p.T) ^ (1 / 4 : ℝ) ≤ 8 * ovSum ovTail p.log := by
    have a : (δ ^ 2 / p.T) ^ (1 / 4 : ℝ) ≤ 8 * (x ^ 2 / p.T) ^ (1 / 4 : ℝ) := by
      have : δ ^ 2 ≤ 64 * x ^ 2 := by nlinarith
      refine (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right this hT.le)
        (by norm_num)).trans ?_
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right q64 (by positivity)
    have b : p.z * (x ^ 2 / p.T) ^ (1 / 4 : ℝ) =
        ovMon (ovAdd (ovSmul 6 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 12]) p.log := by
      nth_rewrite 1 [← Real.exp_log hz]
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ovMon, ovDot_add, ovDot_smul,
        hlx, Real.log_div (by positivity) hT.ne', Real.log_pow]
      congr 1; simp only [ovDot, OvPt.log]; push_cast; ring
    have := mul_le_mul_of_nonneg_left a hz.le
    linarith
  unfold ovGain
  linarith

end QED.ThreeLoopE.SetEOv
