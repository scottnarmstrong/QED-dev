/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCov
public import QED.ThreeLoopE.SetEF3cDomRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sectors and charts for f3c

`CPoint pt` collects what is needed of the two points `bPt` and `bPt₀`. `cChart_dom` treats one
chart: it splits the chart into the sector `W ≤ 2 (α₀ + α₃)` with the shifted majorant and the four
sectors of a dominant core pair with the direct majorant. `cCharts` is the cover by the sixteen
charts.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

/-- A point with the inner blocks of f3c and with a last block which is not smaller than the pair
`(α₀, α₃)`. -/
structure CPoint (pt : (Fin 8 → ℝ) → OvPt) : Prop where
  shape : OvShape pt
  ok : ∀ α, (∀ i, 0 < α i) → (pt α).Ok
  core : ∀ α, pt α = { bPt α with T := (pt α).T, z := (pt α).z }
  T : ∀ α, (∀ i, 0 < α i) → α 0 + α 3 ≤ (pt α).T
  z : ∀ α, (∀ i, 0 < α i) → α 3 ≤ (pt α).T * (pt α).z

theorem bPt_point : CPoint bPt where
  shape := bPt_shape
  ok := fun _ h => bPt_ok h
  core := fun _ => rfl
  T := fun α h => by
    have := bS0_pos h; have := bS3_pos h
    change α 0 + α 3 ≤ bT α
    unfold bT; linarith
  z := fun α h => by
    have := bS3_pos h
    change α 3 ≤ bT α * bZ α
    rw [bT_z h]; linarith

theorem bPt₀_point : CPoint bPt₀ where
  shape := bPt₀_shape
  ok := fun _ h => bPt₀_ok h
  core := fun _ => rfl
  T := fun _ _ => le_rfl
  z := fun α h => by
    have h0 := h 0; have h3 := h 3
    change α 3 ≤ (α 0 + α 3) * (α 3 / (α 0 + α 3))
    rw [mul_div_cancel₀ _ (by positivity)]

/-- The parameters and dimensions for which the estimates are uniform. -/
@[expose] def cBase : Set ((Fin 8 → ℝ) × ℂ) := {i | (∀ j, 0 < i.1 j) ∧ ‖i.2 - 4‖ ≤ 1 / 48}

theorem cBase_eps {i : (Fin 8 → ℝ) × ℂ} (hi : i ∈ cBase) : |ovEps i.2| ≤ 1 / 96 := by
  have h := (Complex.abs_re_le_norm (i.2 - 4)).trans hi.2
  simp only [Complex.sub_re, Complex.re_ofNat] at h
  have e : ovEps i.2 = -(1 / 2) * (i.2.re - 4) := by unfold ovEps; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num)]
  linarith

/-- The density with a point, a class `f` and a factor `q`. -/
@[expose] noncomputable def cDens (pt : (Fin 8 → ℝ) → OvPt) (f q : (Fin 8 → ℝ) × ℂ → ℝ)
    (i : (Fin 8 → ℝ) × ℂ) : ℝ :=
  i.1 3 * (i.1 4 * i.1 5 * i.1 6) * i.1 7 *
    ((pt i.1).V * (pt i.1).W * (pt i.1).T) ^ (-i.2.re / 2) * (pt i.1).exp * (f i * q i)

section

variable {pt : (Fin 8 → ℝ) → OvPt} (P : CPoint pt)
include P

private theorem point_eq (α : Fin 8 → ℝ) : (pt α).V = bV α ∧ (pt α).x₁ = α 1 / bV α ∧
    (pt α).x₄ = α 4 / bV α ∧ (pt α).x₅ = α 5 / bV α ∧ (pt α).x₆ = α 6 / bV α ∧
      (pt α).W = bW α ∧ (pt α).y = bY α := by
  rw [P.core α]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The numerators and the power of `U` are bounded by the basic monomial. -/
private theorem pref_le {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) (d : ℂ) :
    α 3 * (α 4 * α 5 * α 6) * ((pt α).V * (pt α).W * (pt α).T) ^ (-d.re / 2) ≤
      ovMon ovBase (pt α).log * ovDimFac d (pt α).V (pt α).W (pt α).T := by
  have ok := P.ok α h
  have hz := P.z α h
  obtain ⟨eV, -, e4, e5, e6, -, -⟩ := point_eq P α
  have hV := ok.V; have hW := ok.W; have hT := ok.T; have z0 := ok.z₀
  have x4 := ok.x₄; have x5 := ok.x₅; have x6 := ok.x₆
  have bV0 := (bV_pos h).ne'
  have a4 : α 4 = (pt α).V * (pt α).x₄ := by rw [eV, e4]; field_simp
  have a5 : α 5 = (pt α).V * (pt α).x₅ := by rw [eV, e5]; field_simp
  have a6 : α 6 = (pt α).V * (pt α).x₆ := by rw [eV, e6]; field_simp
  rw [a4, a5, a6]
  generalize pt α = p at *
  have e : (p.V * p.W * p.T) ^ (-d.re / 2) =
      ((p.V * p.W * p.T) ^ 2)⁻¹ * ovDimFac d p.V p.W p.T := by
    have : -d.re / 2 = -(2 : ℝ) + ovEps d := by unfold ovEps; ring
    rw [this, Real.rpow_add (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_two, ovDimFac, ovTilt, Real.mul_rpow (by positivity) hT.le,
      Real.mul_rpow hV.le hW.le]
  have m : ovMon ovBase p.log = p.V * p.x₄ * p.x₅ * p.x₆ * (p.W ^ 2)⁻¹ * p.T⁻¹ * p.z := by
    have : ovDot ovBase p.log = Real.log p.V + Real.log p.x₄ + Real.log p.x₅ + Real.log p.x₆ +
        -((2 : ℕ) * Real.log p.W) + -Real.log p.T + Real.log p.z := by
      simp only [ovBase, ovDot, OvPt.log]; push_cast; ring
    rw [ovMon, this]
    simp only [Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hV, Real.exp_log hW,
      Real.exp_log hT, Real.exp_log x4, Real.exp_log x5, Real.exp_log x6, Real.exp_log z0]
  have dp : 0 ≤ ovDimFac d p.V p.W p.T := by unfold ovDimFac ovTilt; positivity
  rw [e, m]
  calc _ ≤ p.T * p.z * (p.V * p.x₄ * (p.V * p.x₅) * (p.V * p.x₆)) *
        (((p.V * p.W * p.T) ^ 2)⁻¹ * ovDimFac d p.V p.W p.T) := by gcongr
    _ = _ := by field_simp

/-- The factor of the line `7` in the shifted form. -/
private theorem wy_le {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    α 7 * ovMon ovBase (pt α).log ≤ ovMon (ovAdd ovBase ovWy) (pt α).log := by
  have ok := P.ok α h
  obtain ⟨-, -, -, -, -, eW, ey⟩ := point_eq P α
  have m : ovMon ovWy (pt α).log = bW α * bY α := by
    have : ovDot ovWy (pt α).log = Real.log (pt α).W + Real.log (pt α).y := by
      simp only [ovWy, ovDot, OvPt.log]; push_cast; ring
    rw [ovMon, this, Real.exp_add, Real.exp_log ok.W, Real.exp_log ok.y₀, eW, ey]
  have e : bW α * bY α = bC7 α := by
    have := (bW_pos h).ne'; unfold bY; field_simp
  have b : α 7 ≤ bC7 α := by
    have := bV_pos h; have h1 := h 1; have h5 := h 5; have h6 := h 6
    unfold bC7; exact le_add_of_nonneg_right (by positivity)
  rw [ovMon_add, m, e, mul_comm]
  exact mul_le_mul_of_nonneg_left b (ovMon_pos _ _).le

/-- The block `W` and the pairs of the core. -/
private theorem w_eq {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    (pt α).W = α 2 + α 7 + ((pt α).pair 0 + (pt α).pair 1 + (pt α).pair 2 + (pt α).pair 3) := by
  obtain ⟨eV, e1, e4, e5, e6, eW, -⟩ := point_eq P α
  have hV := (bV_pos h).ne'
  simp only [OvPt.pair, eV, e1, e4, e5, e6, eW]
  unfold bW bC2 bC7
  field_simp
  ring

omit P in
private theorem dens_nonneg {S : Set ((Fin 8 → ℝ) × ℂ)} {f q : (Fin 8 → ℝ) × ℂ → ℝ}
    (f0 : ∀ i ∈ S, 0 ≤ f i) (q0 : ∀ i ∈ S, 0 ≤ q i) :
    ∀ i ∈ S, 0 ≤ (pt i.1).exp * (f i * q i) := fun i hi =>
  mul_nonneg (by unfold OvPt.exp; positivity) (mul_nonneg (f0 i hi) (q0 i hi))

/-- **One chart, shifted form.** -/
theorem cShift_dom {S : Set ((Fin 8 → ℝ) × ℂ)} (hS : S ⊆ cBase) {c : OvChart}
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) {X R Q : List (List ℤ)} {TS : List (List ℕ)}
    (chkS : ovChkS (ovGates c X) TS (ovProbs c.co (ovAdd ovBase ovWy) R Q) = true)
    (nn : ovClsNN R = true) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    {f q : (Fin 8 → ℝ) × ℂ → ℝ} (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R)
    (f0 : ∀ i ∈ S, 0 ≤ f i) (hq : OvLe S (fun i => (pt i.1).log) q Q) (q0 : ∀ i ∈ S, 0 ≤ q i) :
    OvDom S (cDens pt f q) := by
  have ok : ∀ i ∈ S, (pt i.1).Ok := fun i hi => P.ok _ (hS hi).1
  refine (ov_region_shift P.shape chkS nn ok (fun i hi => cBase_eps (hS hi)) hc hX hf hq
    q0).mono fun i hi => ?_
  have pos := (hS hi).1
  have h1 := pref_le P pos i.2
  have h2 := wy_le P pos
  have d0 : 0 ≤ ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
    have := (ok i hi).V; have := (ok i hi).W; have := (ok i hi).T
    unfold ovDimFac ovTilt; positivity
  have h3 := mul_le_mul_of_nonneg_left h1 (pos 7).le
  have h4 := mul_le_mul_of_nonneg_right h2 d0
  have h5 := mul_le_mul_of_nonneg_right (h3.trans ((mul_assoc _ _ _).ge.trans h4))
    (dens_nonneg (pt := pt) f0 q0 i hi)
  unfold cDens
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring

/-- **One chart.** -/
theorem cChart_dom {S : Set ((Fin 8 → ℝ) × ℂ)} (hS : S ⊆ cBase)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ i.1 0 + i.1 3) {co : ℕ} {yl zl : Bool}
    (hc : ∀ i ∈ S, (⟨co, yl, zl⟩ : OvChart).Mem (pt i.1)) {X R Q : List (List ℤ)}
    {TS : List (List ℕ)} {TD : ℕ → List (List ℕ × ℕ × ℕ)}
    (chkS : ovChkS (ovGates ⟨co, yl, zl⟩ (X ++ [ovGateTW])) TS
      (ovProbs co (ovAdd ovBase ovWy) R Q) = true)
    (chkD : ∀ s ∈ [0, 1, 2, 3], ovChkD s (Nat.blt s 2 || !yl) (ovGates ⟨co, yl, zl⟩ X) (TD s)
      (ovProbs co ovBase R Q) = true) (nn : ovClsNN R = true)
    (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log) {f q : (Fin 8 → ℝ) × ℂ → ℝ}
    (hf : OvLe S (fun i => (pt i.1).log₉ co) f R) (f0 : ∀ i ∈ S, 0 ≤ f i)
    (hq : OvLe S (fun i => (pt i.1).log) q Q) (q0 : ∀ i ∈ S, 0 ≤ q i) :
    OvDom S (cDens pt f q) := by
  have ok : ∀ i ∈ S, (pt i.1).Ok := fun i hi => P.ok _ (hS hi).1
  have eps : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96 := fun i hi => cBase_eps (hS hi)
  have restr : ∀ {S' : Set ((Fin 8 → ℝ) × ℂ)}, S' ⊆ S → ∀ {L : (Fin 8 → ℝ) × ℂ → List ℝ}
      {g : (Fin 8 → ℝ) × ℂ → ℝ} {R' : List (List ℤ)}, OvLe S L g R' → OvLe S' L g R' :=
    fun hS' _ _ _ hg => by
      obtain ⟨C, hC, b⟩ := hg
      exact ⟨C, hC, fun i hi => b i (hS' hi)⟩
  have dp := dens_nonneg (pt := pt) f0 q0
  -- the shifted form
  set S₀ := {i ∈ S | (pt i.1).W ≤ 2 * (i.1 0 + i.1 3)} with hS₀
  have D₀ : OvDom S₀ (cDens pt f q) := by
    have sub : S₀ ⊆ S := fun i hi => hi.1
    refine cShift_dom P (fun i hi => hS hi.1) (fun i hi => hc i hi.1) chkS nn (fun i hi g hg => ?_)
      (restr sub hf) (fun i hi => f0 i hi.1) (restr sub hq) fun i hi => q0 i hi.1
    rcases List.mem_append.1 hg with hg | hg
    · exact hX i hi.1 g hg
    · rw [List.mem_singleton.1 hg]
      exact ovGateTW_ge (ok i hi.1) (hi.2.trans (by linarith [P.T _ (hS hi.1).1]))
  -- the direct forms
  have Ds : ∀ s ∈ [0, 1, 2, 3], OvDom {i ∈ S | (pt i.1).W ≤ 8 * (pt i.1).pair s}
      (cDens pt f q) := fun s hs => by
    set S₁ := {i ∈ S | (pt i.1).W ≤ 8 * (pt i.1).pair s} with hS₁
    have sub : S₁ ⊆ S := fun i hi => hi.1
    have pr : ∀ i ∈ S₁, (pt i.1).pair s ≤ (pt i.1).W := fun i hi => by
      have h2 := (hS hi.1).1 2; have h7 := (hS hi.1).1 7
      have p := fun k => ov_pair_pos (ok i hi.1) k
      have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
      rw [w_eq P (hS hi.1).1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> linarith
    refine (ov_region_direct P.shape (chkD s hs) nn (fun i hi => ok i hi.1)
      (fun i hi => eps i hi.1) (fun i hi => hc i hi.1) (fun i hi => hX i hi.1) (fun hy i hi => ?_)
      (fun i hi => (hS hi.1).1 7) (fun i hi => ⟨pr i hi, hi.2⟩) (fun i hi => ⟨?_, ?_⟩)
      (restr sub hf) (restr sub hq) fun i hi => q0 i hi.1).mono fun i hi => ?_
    · have o := ok i hi.1
      rcases Bool.or_eq_true_iff.1 hy with h | h
      · have hs2 : s < 2 := by simpa [Nat.blt_eq] using h
        have hw := hi.2
        have k : (pt i.1).pair s ≤ (pt i.1).W * (pt i.1).y := by
          interval_cases s
          · exact o.w₁₅
          · exact o.w₁₆
        by_contra hcon
        have := mul_lt_mul_of_pos_left (not_le.1 hcon) o.W
        linarith
      · have hyl : yl = false := by simpa using h
        have := (hc i hi.1).2.1
        simp only [hyl] at this
        have : 1 / 2 ≤ (pt i.1).y := by simpa using this
        linarith
    · have p := fun k => ov_pair_pos (ok i hi.1) k
      have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
      have := w_eq P (hS hi.1).1
      linarith [hi.2]
    · exact (hB i hi.1).trans (P.T _ (hS hi.1).1)
    · have pos := (hS hi.1).1
      have h3 := mul_le_mul_of_nonneg_left (pref_le P pos i.2) (pos 7).le
      have h5 := mul_le_mul_of_nonneg_right h3 (dp i hi.1)
      unfold cDens
      refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring
  refine ((D₀.union (Ds 0 (by simp))).union ((Ds 1 (by simp)).union ((Ds 2 (by simp)).union
    (Ds 3 (by simp))))).subset fun i hi => ?_
  by_contra hcon
  simp only [Set.mem_union, hS₀, Set.mem_ofPred_eq, hi, true_and, not_or, not_le] at hcon
  obtain ⟨⟨c, c0⟩, c1, c2, c3⟩ := hcon
  have := w_eq P (hS hi).1
  linarith [hB i hi]

omit P in
/-- **The sixteen charts.** -/
theorem cCharts {S : Set ((Fin 8 → ℝ) × ℂ)} (ok : ∀ i ∈ S, (pt i.1).Ok)
    {F : (Fin 8 → ℝ) × ℂ → ℝ}
    (h : ∀ co ≤ 3, ∀ yl zl : Bool, OvDom {i ∈ S | (⟨co, yl, zl⟩ : OvChart).Mem (pt i.1)} F) :
    OvDom S F := by
  classical
  refine OvDom.cover ((Finset.range 4) ×ˢ (Finset.univ : Finset (Bool × Bool)))
    (P := fun k => {i ∈ S | (⟨k.1, k.2.1, k.2.2⟩ : OvChart).Mem (pt i.1)})
    (fun k hk => h _ (by have := Finset.mem_range.1 (Finset.mem_product.1 hk).1; omega) _ _)
    fun i hi => ?_
  have o := ok i hi
  have hs := o.sum
  have hco : ∃ co < 4, 1 / 4 ≤ (pt i.1).frac co := by
    by_contra hcon
    have q := fun co hco => not_le.1 fun h' => hcon ⟨co, hco, h'⟩
    have q0 := q 0 (by norm_num); have q1 := q 1 (by norm_num); have q2 := q 2 (by norm_num)
    have q3 := q 3 (by norm_num)
    simp only [OvPt.frac] at q0 q1 q2 q3
    linarith
  obtain ⟨co, hco, h1⟩ := hco
  have half : ∀ x : ℝ, ∃ b : Bool, if b then x ≤ 1 / 2 else 1 / 2 ≤ x := fun x => by
    rcases le_total x (1 / 2) with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  obtain ⟨yl, h2⟩ := half (pt i.1).y
  obtain ⟨zl, h3⟩ := half (pt i.1).z
  exact ⟨(co, yl, zl), by simpa using hco, hi, h1, h2, h3⟩

end

end QED.ThreeLoopE.SetEF3c
