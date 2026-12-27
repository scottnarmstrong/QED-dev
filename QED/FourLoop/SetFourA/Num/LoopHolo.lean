/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundHolo
public import QED.FourLoop.SetFourA.Num.LoopDomain
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphy of the twelve loop functions

`LoopRegular s₁ s₂ s₃` says that the loop denominators do not vanish for the squares `s₁`, `s₂`,
`s₃`. This is an open condition (`LoopRegular.eventually`), and it follows from every lower bound
`LoopSides` with nonnegative weights. The loop functions are jointly differentiable in the three
squares at all such points (`differentiableAt_loopFunC`). In the four complex domains they are
therefore jointly differentiable in the scale, the ratio and the angular variable
(`LoopDomain.differentiableAt`), and analytic along every analytic curve
(`LoopDomain.analyticAt`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl (feynTri)

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Regular points -/

/-- The loop denominators do not vanish. -/
def LoopRegular (s₁ s₂ s₃ : ℂ) : Prop :=
  ∀ a b c : ℝ, a ∈ Icc (0 : ℝ) (1 / 4) → b ∈ Icc (0 : ℝ) (1 / 4) → c ∈ Icc (0 : ℝ) (1 / 4) →
    1 + s₁ * a + s₂ * b + s₃ * c ≠ 0

variable {s₁ s₂ s₃ : ℂ}

theorem LoopRegular.swap (h : LoopRegular s₁ s₂ s₃) : LoopRegular s₁ s₃ s₂ := by
  intro a b c ha hb hc
  convert h a c b ha hc hb using 1
  ring

theorem LoopRegular.rotate (h : LoopRegular s₁ s₂ s₃) : LoopRegular s₃ s₁ s₂ := by
  intro a b c ha hb hc
  convert h b c a hb hc ha using 1
  ring

theorem LoopSides.regular {κ u₁ u₂ u₃ : ℝ} (h : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃) (hκ : 0 < κ)
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃) : LoopRegular s₁ s₂ s₃ := by
  intro a b c ha hb hc
  have := ha.1; have := hb.1; have := hc.1
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (h.lower a b c ha hb hc))

/-- Regularity is an open condition. -/
theorem LoopRegular.eventually (h : LoopRegular s₁ s₂ s₃) :
    ∀ᶠ s : ℂ × ℂ × ℂ in 𝓝 (s₁, s₂, s₃), LoopRegular s.1 s.2.1 s.2.2 := by
  have k := eventually_forall_mem_compact (X := ℂ × ℂ × ℂ) (Y := ℝ × ℝ × ℝ)
    (K := Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (1 / 4))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (D := fun s a ↦ 1 + s.1 * a.1 + s.2.1 * a.2.1 + s.2.2 * a.2.2) (S := {0}ᶜ)
    isOpen_compl_singleton (x₀ := (s₁, s₂, s₃)) (by fun_prop)
    (fun a ha ↦ h _ _ _ ha.1 ha.2.1 ha.2.2)
  filter_upwards [k] with s hs a b c ha hb hc
  exact hs (a, b, c) ⟨ha, hb, hc⟩

/-! ### The closed triangle -/

/-- The closed triangle of the parameters. -/
def closedTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem isCompact_closedTri : IsCompact closedTri := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨h₁, h₂, h₃⟩
    simp only at h₁ h₂ h₃
    exact ⟨⟨h₁, h₂⟩, ⟨by change x ≤ 1; linarith, by change y ≤ 1; linarith⟩⟩

theorem feynTri_subset_closedTri : feynTri ⊆ closedTri := by
  rintro p ⟨h₁, h₂, h₃⟩
  exact ⟨h₁.le, h₂.le, h₃.le⟩

theorem LoopRegular.denAC_ne (h : LoopRegular s₁ s₂ s₃) {p : ℝ × ℝ} (hp : p ∈ closedTri) :
    denAC s₁ s₂ s₃ p.1 p.2 ≠ 0 := by
  obtain ⟨hx, hy, hs⟩ := hp
  have hz : 0 ≤ 1 - p.1 - p.2 := by linarith
  have := h (p.1 * p.2) (p.1 * (1 - p.1 - p.2)) (p.2 * (1 - p.1 - p.2))
    ⟨by positivity, by nlinarith [sq_nonneg (p.1 - p.2)]⟩
    ⟨by positivity, by nlinarith [sq_nonneg (p.1 - (1 - p.1 - p.2))]⟩
    ⟨by positivity, by nlinarith [sq_nonneg (p.2 - (1 - p.1 - p.2))]⟩
  rw [denAC]
  push_cast at this
  exact this

theorem LoopRegular.denBC_ne (h : LoopRegular s₁ s₂ s₃) {p : ℝ × ℝ} (hp : p ∈ closedTri) :
    denBC s₁ s₂ p.1 p.2 ≠ 0 := by
  obtain ⟨hx, hy, hs⟩ := hp
  have hx' : 0 ≤ 1 - p.1 := by linarith
  have hy' : 0 ≤ 1 - p.2 := by linarith
  have := h (p.1 * (1 - p.1)) (p.2 * (1 - p.2)) 0
    ⟨by positivity, by nlinarith [sq_nonneg (p.1 - (1 - p.1))]⟩
    ⟨by positivity, by nlinarith [sq_nonneg (p.2 - (1 - p.2))]⟩ ⟨le_rfl, by norm_num⟩
  rw [denBC]
  push_cast at this
  simpa using this

/-! ### Regularity of the integrands -/

section Compose

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b c x y : E → ℂ} {e : E}

theorem differentiableAt_loopIntC (ha : DifferentiableAt ℂ a e) (hb : DifferentiableAt ℂ b e)
    (hc : DifferentiableAt ℂ c e) {p : ℝ × ℝ} (hp : p ∈ closedTri)
    (h : LoopRegular (a e) (b e) (c e)) (i : Fin 12) :
    DifferentiableAt ℂ (fun t ↦ loopIntC (a t) (b t) (c t) p.1 p.2 i) e := by
  have A₁ := h.denAC_ne hp
  have A₂ := h.swap.denAC_ne hp
  have A₃ := h.rotate.denAC_ne hp
  have A₄ := h.rotate.swap.denAC_ne hp
  have A₅ := h.rotate.rotate.denAC_ne hp
  have A₆ := h.rotate.rotate.swap.denAC_ne hp
  have B₁ := h.denBC_ne hp
  have B₂ := h.swap.denBC_ne hp
  have B₃ := h.rotate.denBC_ne hp
  have B₄ := h.rotate.swap.denBC_ne hp
  have B₅ := h.rotate.rotate.denBC_ne hp
  have B₆ := h.rotate.rotate.swap.denBC_ne hp
  have dA : ∀ {f g k : E → ℂ}, DifferentiableAt ℂ f e → DifferentiableAt ℂ g e →
      DifferentiableAt ℂ k e → DifferentiableAt ℂ (fun t ↦ denAC (f t) (g t) (k t) p.1 p.2) e := by
    intro f g k hf hg hk
    unfold denAC
    fun_prop
  have dB : ∀ {f g : E → ℂ}, DifferentiableAt ℂ f e → DifferentiableAt ℂ g e →
      DifferentiableAt ℂ (fun t ↦ denBC (f t) (g t) p.1 p.2) e := by
    intro f g hf hg
    unfold denBC
    fun_prop
  have a₁ := dA ha hb hc
  have a₂ := dA ha hc hb
  have a₃ := dA hc ha hb
  have a₄ := dA hc hb ha
  have a₅ := dA hb hc ha
  have a₆ := dA hb ha hc
  have b₁ := dB ha hb
  have b₂ := dB ha hc
  have b₃ := dB hc ha
  have b₄ := dB hc hb
  have b₅ := dB hb hc
  have b₆ := dB hb ha
  fin_cases i <;>
    simp only [loopIntC, loopPC, loopQC, loopRC, loopSC, loopTC, loopUC, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop (disch := simp [*])

end Compose

theorem continuousAt_loopIntC {T : Type*} [TopologicalSpace T] {a b c x y : T → ℂ} {e : T}
    (ha : ContinuousAt a e) (hb : ContinuousAt b e) (hc : ContinuousAt c e)
    (hx : ContinuousAt x e) (hy : ContinuousAt y e) {p : ℝ × ℝ} (hp : p ∈ closedTri)
    (ex : x e = p.1) (ey : y e = p.2) (h : LoopRegular (a e) (b e) (c e)) (i : Fin 12) :
    ContinuousAt (fun t ↦ loopIntC (a t) (b t) (c t) (x t) (y t) i) e := by
  have A₁ := h.denAC_ne hp
  have A₂ := h.swap.denAC_ne hp
  have A₃ := h.rotate.denAC_ne hp
  have A₄ := h.rotate.swap.denAC_ne hp
  have A₅ := h.rotate.rotate.denAC_ne hp
  have A₆ := h.rotate.rotate.swap.denAC_ne hp
  have B₁ := h.denBC_ne hp
  have B₂ := h.swap.denBC_ne hp
  have B₃ := h.rotate.denBC_ne hp
  have B₄ := h.rotate.swap.denBC_ne hp
  have B₅ := h.rotate.rotate.denBC_ne hp
  have B₆ := h.rotate.rotate.swap.denBC_ne hp
  rw [← ex, ← ey] at A₁ A₂ A₃ A₄ A₅ A₆ B₁ B₂ B₃ B₄ B₅ B₆
  clear ex ey
  have dA : ∀ {f g k : T → ℂ}, ContinuousAt f e → ContinuousAt g e → ContinuousAt k e →
      ContinuousAt (fun t ↦ denAC (f t) (g t) (k t) (x t) (y t)) e := by
    intro f g k hf hg hk
    unfold denAC
    fun_prop
  have dB : ∀ {f g : T → ℂ}, ContinuousAt f e → ContinuousAt g e →
      ContinuousAt (fun t ↦ denBC (f t) (g t) (x t) (y t)) e := by
    intro f g hf hg
    unfold denBC
    fun_prop
  have a₁ := dA ha hb hc
  have a₂ := dA ha hc hb
  have a₃ := dA hc ha hb
  have a₄ := dA hc hb ha
  have a₅ := dA hb hc ha
  have a₆ := dA hb ha hc
  have b₁ := dB ha hb
  have b₂ := dB ha hc
  have b₃ := dB hc ha
  have b₄ := dB hc hb
  have b₅ := dB hb hc
  have b₆ := dB hb ha
  fin_cases i <;>
    simp only [loopIntC, loopPC, loopQC, loopRC, loopSC, loopTC, loopUC, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop (disch := simp [*])

/-! ### The loop functions -/

/-- **Joint differentiability of the loop functions** in the three squares. -/
theorem differentiableAt_loopFunC (h : LoopRegular s₁ s₂ s₃) (i : Fin 12) :
    DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ loopFunC s.1 s.2.1 s.2.2 i) (s₁, s₂, s₃) := by
  unfold loopFunC
  refine differentiableAt_integral_compact isCompact_closedTri feynTri_subset_closedTri
    QED.TotalProof.Lbl.measurableSet_feynTri QED.TotalProof.Lbl.volume_feynTri_lt_top.ne
    (F := fun (s : ℂ × ℂ × ℂ) (p : ℝ × ℝ) ↦ loopIntC s.1 s.2.1 s.2.2 p.1 p.2 i) ?_ ?_ ?_
  · intro p hp
    exact continuousAt_loopIntC (T := (ℂ × ℂ × ℂ) × (ℝ × ℝ)) (e := ((s₁, s₂, s₃), p))
      (a := fun t ↦ t.1.1) (b := fun t ↦ t.1.2.1) (c := fun t ↦ t.1.2.2)
      (x := fun t ↦ (t.2.1 : ℂ)) (y := fun t ↦ (t.2.2 : ℂ)) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) hp rfl rfl h i
  · filter_upwards [h.eventually] with s hs p hp
    exact differentiableAt_loopIntC (a := fun t : ℂ × ℂ × ℂ ↦ t.1) (b := fun t ↦ t.2.1)
      (c := fun t ↦ t.2.2) (by fun_prop) (by fun_prop) (by fun_prop) hp hs i
  · filter_upwards [h.eventually] with s hs p hp
    exact (continuousAt_loopIntC (T := ℝ × ℝ) (e := p) (a := fun _ ↦ s.1) (b := fun _ ↦ s.2.1)
      (c := fun _ ↦ s.2.2) (x := fun t ↦ (t.1 : ℂ)) (y := fun t ↦ (t.2 : ℂ)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hp rfl rfl hs i).continuousWithinAt

/-! ### The four domains -/

/-- The squares are regular in each domain, for all orders. -/
theorem LoopDomain.regular {κ U q S : ℝ} {s : Fin 3 → ℂ} (h : LoopDomain κ U q S s)
    (σ : Equiv.Perm (Fin 3)) : LoopRegular (s (σ 0)) (s (σ 1)) (s (σ 2)) := by
  have hs := h.sides.regular h.factor_pos (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have o : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
    revert σ
    decide
  rcases o with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rw [a, b, c]
  exacts [hs, hs.swap, hs.rotate.rotate.swap, hs.rotate.rotate, hs.rotate, hs.rotate.swap]

theorem differentiable_lengthSquares (i : Fin 3) :
    Differentiable ℂ fun v : ℂ × ℂ × ℂ ↦ lengthSquares v.1 v.2.1 v.2.2 i := by
  fin_cases i <;> simp only [lengthSquares, longRatio, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- **Joint differentiability in the scale, the ratio and the angular variable** at all points of
the four domains, for all orders of the lengths. -/
theorem LoopDomain.differentiableAt {κ U q S : ℝ} {M r w : ℂ}
    (h : LoopDomain κ U q S (lengthSquares M r w)) (σ : Equiv.Perm (Fin 3)) (i : Fin 12) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ loopFunC (lengthSquares v.1 v.2.1 v.2.2 (σ 0))
      (lengthSquares v.1 v.2.1 v.2.2 (σ 1)) (lengthSquares v.1 v.2.1 v.2.2 (σ 2)) i) (M, r, w) :=
  DifferentiableAt.comp (M, r, w)
    (g := fun s : ℂ × ℂ × ℂ ↦ loopFunC s.1 s.2.1 s.2.2 i)
    (f := fun v : ℂ × ℂ × ℂ ↦ (lengthSquares v.1 v.2.1 v.2.2 (σ 0),
      lengthSquares v.1 v.2.1 v.2.2 (σ 1), lengthSquares v.1 v.2.1 v.2.2 (σ 2)))
    (differentiableAt_loopFunC (h.regular σ) i)
    ((differentiable_lengthSquares _ _).prodMk
      ((differentiable_lengthSquares _ _).prodMk (differentiable_lengthSquares _ _)))

theorem analyticAt_lengthSquares {M r w : ℂ → ℂ} {z : ℂ} (hM : AnalyticAt ℂ M z)
    (hr : AnalyticAt ℂ r z) (hw : AnalyticAt ℂ w z) (j : Fin 3) :
    AnalyticAt ℂ (fun t ↦ lengthSquares (M t) (r t) (w t) j) z := by
  fin_cases j
  · exact (hr.mul hM).pow 2
  · exact hM.pow 2
  · exact ((analyticAt_const.add (hr.mul hw)).mul hM).pow 2

/-- The loop functions are analytic along analytic curves of regular squares. -/
theorem analyticAt_loopFunC {a b c : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z)
    (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z) (h : LoopRegular (a z) (b z) (c z))
    (i : Fin 12) : AnalyticAt ℂ (fun t ↦ loopFunC (a t) (b t) (c t) i) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have reg := (ha.continuousAt.prodMk (hb.continuousAt.prodMk hc.continuousAt)).eventually
    h.eventually
  filter_upwards [reg, ha.eventually_analyticAt, hb.eventually_analyticAt,
    hc.eventually_analyticAt] with t ht a' b' c'
  exact DifferentiableAt.comp t (g := fun s : ℂ × ℂ × ℂ ↦ loopFunC s.1 s.2.1 s.2.2 i)
    (f := fun t ↦ (a t, b t, c t)) (differentiableAt_loopFunC ht i)
    (a'.differentiableAt.prodMk (b'.differentiableAt.prodMk c'.differentiableAt))

/-- **Analyticity of the loop functions** in one complex variable `z`, on which the scale, the
ratio and the angular variable depend analytically. -/
theorem LoopDomain.analyticAt {κ U q S : ℝ} {M r w : ℂ → ℂ} {z : ℂ}
    (h : LoopDomain κ U q S (lengthSquares (M z) (r z) (w z))) (hM : AnalyticAt ℂ M z)
    (hr : AnalyticAt ℂ r z) (hw : AnalyticAt ℂ w z) (σ : Equiv.Perm (Fin 3)) (i : Fin 12) :
    AnalyticAt ℂ (fun t ↦ loopFunC (lengthSquares (M t) (r t) (w t) (σ 0))
      (lengthSquares (M t) (r t) (w t) (σ 1)) (lengthSquares (M t) (r t) (w t) (σ 2)) i) z := by
  have k : ∀ j, AnalyticAt ℂ (fun t ↦ lengthSquares (M t) (r t) (w t) j) z :=
    analyticAt_lengthSquares hM hr hw
  exact analyticAt_loopFunC (k (σ 0)) (k (σ 1)) (k (σ 2)) (h.regular σ) i

end QED.FourLoop.SetFourA.Num.Bound
