/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphSumC

/-!
# Group IV(c) on the contour without shift

* `Settles`: the projected integrand is absolutely integrable over Euclidean momenta, and the
  integrals over the contours with the shifts `β b` tend to its integral;
* `settles_plain`: this holds for the pieces of the graph without inner photon;
* `linkProj_IVc_rest`: if it holds for the graphs with an inner photon and with a mass insertion,
  the projection of the limit of IV(c) is the sum of the integrals over Euclidean momenta. The terms
  with a factor `ε` have dropped out.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.PowerCounting (Packed)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-- The integrals of the projected integrand over the contours with the shifts `β b` tend to the
absolutely convergent integral over Euclidean momenta. -/
def Settles (F : Integrand) (m : ℝ) (b : Fin F.L → ℝ) : Prop :=
  Integrable (fun ℓ => F.proj m (shiftPt I 0 ℓ)) ∧
    Tendsto (fun β : ℝ => ∫ ℓ, F.proj m (shiftPt I (fun s => β * b s) ℓ)) (𝓝[>] 0)
      (𝓝 (∫ ℓ, F.proj m (shiftPt I 0 ℓ)))

/-! ### The graph without inner photon -/

/-- The lines of the open electron among the denominators of a piece. -/
def pieceOpen (H : Host) : (two : Bool) → PieceIx H two → Bool
  | false => openLines H
  | true => Sum.elim (openLines H) fun _ => false

theorem touches_piece {H : Host} {b : Fin H.l → ℤ} (hb : Lowers H b) {s : Fin (H.c + 1)}
    {m M μ Λ : ℝ} (hm : 0 < m) (hM : 0 < M) (hμ : 0 < μ) (hΛ : 0 < Λ) : ∀ two, ∃ β₀,
      Touches (pieceLines H s m M μ Λ two) (fun s => (b s : ℝ)) (pieceOpen H two) β₀ := by
  obtain ⟨β₁, h1⟩ := touches_host hb hm hM hμ hΛ
  obtain ⟨β₂, h2⟩ := touches_host hb hm hm hμ hΛ
  obtain ⟨g₁, hg₁, f1⟩ := h1.far
  obtain ⟨g₂, hg₂, f2⟩ := h2.far
  have l1 : min β₁ β₂ ≤ β₁ := min_le_left _ _
  have l2 : min β₁ β₂ ≤ β₂ := min_le_right _ _
  have h0 : 0 < min β₁ β₂ := lt_min h1.pos h2.pos
  have near : ∀ β, 0 ≤ β → β ≤ min β₁ β₂ → ∀ i,
      (firstLines H s m M μ Λ).off (fun k => β * b k) i ^ 2 ≤ (firstLines H s m M μ Λ).M i ^ 2 := by
    rintro β a1 a2 (j | j | j)
    · exact h1.near β a1 (a2.trans l1) (.inl j)
    · change _ ≤ loopMass s m M j ^ 2
      unfold loopMass
      split_ifs
      · exact h2.near β a1 (a2.trans l2) (.inr (.inl j))
      · exact h1.near β a1 (a2.trans l1) (.inr (.inl j))
    · exact h1.near β a1 (a2.trans l1) (.inr (.inr j))
  have far : ∀ β, 0 ≤ β → β ≤ min β₁ β₂ → ∀ i, openLines H i = false →
      (firstLines H s m M μ Λ).off (fun k => β * b k) i ^ 2 + min g₁ g₂ ≤
        (firstLines H s m M μ Λ).M i ^ 2 := by
    have e1 : min g₁ g₂ ≤ g₁ := min_le_left _ _
    have e2 : min g₁ g₂ ≤ g₂ := min_le_right _ _
    rintro β a1 a2 (j | j | j) hj
    · simp [openLines] at hj
    · change _ ≤ loopMass s m M j ^ 2
      unfold loopMass
      split_ifs
      · exact (add_le_add_right e2 _).trans (f2 β a1 (a2.trans l2) (.inr (.inl j)) rfl)
      · exact (add_le_add_right e1 _).trans (f1 β a1 (a2.trans l1) (.inr (.inl j)) rfl)
    · exact (add_le_add_right e1 _).trans (f1 β a1 (a2.trans l1) (.inr (.inr j)) rfl)
  have gap (two) : ∀ β, 0 < β → β ≤ min β₁ β₂ → (pieceLines H s m M μ Λ two).Gap fun k => β * b k :=
    fun β a1 a2 => gap_piece (h1.gap β a1 (a2.trans l1)) (h2.gap β a1 (a2.trans l2)) two
  rintro (_ | _)
  · exact ⟨_, h0, h1.rest, near, ⟨_, lt_min hg₁ hg₂, far⟩, gap false, h1.row⟩
  · refine ⟨_, h0, ?_, ?_, ⟨_, lt_min hg₁ hg₂, ?_⟩, gap true, ?_⟩
    · rintro (j | j)
      exacts [h1.rest j, h1.rest (.inr (.inl s))]
    · rintro β a1 a2 (j | j)
      exacts [near β a1 a2 j, h2.near β a1 (a2.trans l2) (.inr (.inl s))]
    · rintro β a1 a2 (j | j) hj
      · exact far β a1 a2 j hj
      · exact (add_le_add_right (min_le_right g₁ g₂) _).trans
          (f2 β a1 (a2.trans l2) (.inr (.inl s)) rfl)
    · rintro (j | j) hj
      · exact h1.row j hj
      · simp [pieceOpen] at hj

theorem rows_plain : ∀ i, ∀ j : Fin 2, lineRow (plain i) (denLine (plain i) (.inl j)) =
    ![![-1, -1, 0], ![-1, 0, 0]] j := by decide +kernel

theorem weights_plain (i : Fin 6) (s : Fin 4) (m M μ Λ : ℝ) : ∀ two, Integrable fun ℓ =>
    (pieceLines (plain i) s m M μ Λ two).maj (pieceDeg (plain i) s two) ℓ *
      ∏ x, lineWeight (pieceLines (plain i) s m M μ Λ two) (pieceOpen (plain i) two) x ℓ ^ 3 := by
  have r0 (ℓ : Fin 3 → Fin 4 → ℝ) : rowv ((firstLines (plain i) s m M μ Λ).row (.inl 0)) ℓ =
      -(ℓ 0 + ℓ 1) := by
    rw [show (firstLines (plain i) s m M μ Λ).row (.inl 0) = _ from rows_plain i 0]
    simp [rowv, Fin.sum_univ_three]
    abel
  have r1 (ℓ : Fin 3 → Fin 4 → ℝ) : rowv ((firstLines (plain i) s m M μ Λ).row (.inl 1)) ℓ =
      -ℓ 0 := by
    rw [show (firstLines (plain i) s m M μ Λ).row (.inl 1) = _ from rows_plain i 1]
    simp [rowv, Fin.sum_univ_three]
  have hp := powerCount_piece (packed_plainC i s) m M μ Λ
  rintro (_ | _)
  · exact integrable_weights (n := 1) (hp false) r0 r1
  · refine (integrable_two_soft (n := 1) _ _ (hp true).2).congr (.of_forall fun ℓ => ?_)
    have e (x) :
        lineWeight (secondLines (plain i) s m M μ Λ) (pieceOpen (plain i) true) (.inl x) ℓ =
        lineWeight (firstLines (plain i) s m M μ Λ) (openLines (plain i)) x ℓ := rfl
    have e' (x) :
        lineWeight (secondLines (plain i) s m M μ Λ) (pieceOpen (plain i) true) (.inr x) ℓ = 1 :=
      rfl
    change _ = _ * ∏ x : (Fin 2 ⊕ Fin 4 ⊕ Fin 3 × Bool) ⊕ Unit, lineWeight
      (secondLines (plain i) s m M μ Λ) (pieceOpen (plain i) true) x ℓ ^ 3
    rw [Fintype.prod_sum_type]
    simp only [e, e', one_pow, Finset.prod_const_one, mul_one]
    rw [Fintype.prod_sum_type, Fin.prod_univ_two]
    have e2 (x) :
        lineWeight (firstLines (plain i) s m M μ Λ) (openLines (plain i)) (.inr x) ℓ = 1 :=
      rfl
    have e3 : lineWeight (firstLines (plain i) s m M μ Λ) (openLines (plain i)) (.inl 0) ℓ =
        1 + ‖ℓ 0 + ℓ 1‖⁻¹ := by
      rw [← norm_neg (ℓ 0 + ℓ 1), ← r0]
      rfl
    have e4 : lineWeight (firstLines (plain i) s m M μ Λ) (openLines (plain i)) (.inl 1) ℓ =
        1 + ‖ℓ 0‖⁻¹ := by
      rw [← norm_neg (ℓ 0), ← r1]
      rfl
    simp only [e2, one_pow, Finset.prod_const_one, mul_one]
    rw [e3, e4, soft, soft, mul_assoc, mul_comm ((1 + ‖ℓ 0‖⁻¹) ^ 3)]

variable {P : Params} {D : Ct}

/-- **The graph without inner photon** on the contour without shift. -/
theorem settles_plain (hp : Regulated P) (i : Fin 6) (x : Fields × Fin 4 × Bool) :
    Settles (termC P (.inr (.inl i), x)) P.m (shiftC P (.inr (.inl i), x)) := by
  obtain ⟨β₀, h⟩ := touches_piece (s := x.2.1) (gap_plain i) hp.hm (mass_pos hp x.1) hp.hγ hp.hΛ
    x.2.2
  exact tendsto_touch (pieceOf (plain i) P (packed_plainC i) x) h
    (weights_plain i x.2.1 P.m _ P.mγ P.Λ x.2.2) P.m

/-! ### The group -/

/-- **The projection of the limit of IV(c) over Euclidean momenta.** -/
theorem linkProj_IVc_rest (hp : Regulated P) (hd : lower P D) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
      EntryLim (fun ε p' p => amplitudeIVc P D p' p ε) x.1 x.2 (V x.1 x.2))
    (hc : ∀ g x, Settles (termC P (.inl g, x)) P.m (shiftC P (.inl g, x)))
    (hm : ∀ g x, Settles (termC P (.inr (.inr (.inl g)), x)) P.m
      (shiftC P (.inr (.inr (.inl g)), x))) :
    linkProj P.m V = ∑ k, mainC P D k * (I ^ (termC P k).L *
      ∫ ℓ, (termC P k).proj P.m (shiftPt I 0 ℓ)) := by
  obtain ⟨β₀, h0, hg⟩ := gap_termC hp
  have key (k) : Tendsto (fun β : ℝ => mainC P D k * (I ^ (termC P k).L *
      ∫ ℓ, (termC P k).proj P.m (shiftPt I (fun s => β * shiftC P k s) ℓ))) (𝓝[>] 0)
        (𝓝 (mainC P D k * (I ^ (termC P k).L * ∫ ℓ, (termC P k).proj P.m (shiftPt I 0 ℓ)))) := by
    rcases k with ⟨g | i | g | g, x⟩
    · exact ((hc g x).2.const_mul _).const_mul _
    · exact ((settles_plain hp i x).2.const_mul _).const_mul _
    · exact ((hm g x).2.const_mul _).const_mul _
    · have e : mainC P D (.inr (.inr (.inr g)), x) = 0 := by simp [mainC, graphCoeff]
      simp only [e, zero_mul]
      exact tendsto_const_nhds
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (tendsto_finsetSum Finset.univ fun k _ => key k)
  filter_upwards [Ioc_mem_nhdsGT h0] with β hβ
  exact linkProj_IVc hp hd hV (hg β hβ.1 hβ.2)

end QED.FourLoop.Ring

end
