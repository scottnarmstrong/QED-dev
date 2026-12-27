/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.JointTriple
public import QED.FourLoop.SetFour.GraphLimitC

/-!
# The graphs of IV(c) on the contour without shift

The integrand is one piece of the difference of two loop masses (`pieceIntegrand`), in loop momenta
which move with the transfer (`reroute`). At half the transfer in `ℓ 0` the open lines with `ℓ 0`
carry no transfer. The other open lines have the momentum `ℓ 3` of the additional photon alone. If
there are two of them, their contributions to the derivative cancel.

* `touches_moved`: only the open lines touch the mass shell when the shift goes to zero;
* `tendsto_piece`: the limit theorem for a general graph;
* `settle_chordC`, `settle_massC`: for every graph `chordC i a` and `massC i v`, every loop line and
  both parts of the difference, the projected integrand is absolutely integrable in all the loop
  momenta together on the contour without shift, and its integral is the limit of the integrals over
  the shifted contours.
-/

@[expose] public section

open QED.WickModel QED.PowerCounting
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtProj
open QED.FourLoop.OpenPhoton (restSize one_le_restSize restSize_pos)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-! ### The lines of a piece -/

/-- Lines which are, one by one, lines of two families which touch the mass shell. -/
theorem Touches.pull {L : ℕ} {ι κ : Type*} {S₁ S₂ : ProjLines L ι} {S : ProjLines L κ}
    {b : Fin L → ℝ} {s : ι → Bool} {s' : κ → Bool} {β₁ β₂ β₀ : ℝ} (h₁ : Touches S₁ b s β₁)
    (h₂ : Touches S₂ b s β₂)
    (hS : ∀ x, ∃ y, s' x = s y ∧ ((S.row x = S₁.row y ∧ S.q x = S₁.q y ∧ S.M x = S₁.M y) ∨
      (S.row x = S₂.row y ∧ S.q x = S₂.q y ∧ S.M x = S₂.M y)))
    (h0 : 0 < β₀) (h1 : β₀ ≤ β₁) (h2 : β₀ ≤ β₂) : Touches S b s' β₀ := by
  have hoff {S₃ : ProjLines L ι} {x y} (hr : S.row x = S₃.row y) (hq : S.q x = S₃.q y)
      (b : Fin L → ℝ) : S.off b x = S₃.off b y := by
    simp only [ProjLines.off, hr, hq]
  obtain ⟨g₁, hg₁, f₁⟩ := h₁.far
  obtain ⟨g₂, hg₂, f₂⟩ := h₂.far
  refine ⟨h0, fun x j => ?_, fun β hβ hβ' x => ?_, ⟨min g₁ g₂, lt_min hg₁ hg₂,
    fun β hβ hβ' x hx => ?_⟩, fun β hβ hβ' x => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨y, hs, ⟨hr, hq, hM⟩ | ⟨hr, hq, hM⟩⟩ := hS x
  · rw [hq, h₁.rest]
  · rw [hq, h₂.rest]
  · rw [hoff hr hq, hM]
    exact h₁.near β hβ (hβ'.trans h1) y
  · rw [hoff hr hq, hM]
    exact h₂.near β hβ (hβ'.trans h2) y
  · rw [hoff hr hq, hM]
    exact (by gcongr; exact min_le_left _ _ : _ ≤ _).trans
      (f₁ β hβ (hβ'.trans h1) y (hs ▸ hx))
  · rw [hoff hr hq, hM]
    exact (by gcongr; exact min_le_right _ _ : _ ≤ _).trans
      (f₂ β hβ (hβ'.trans h2) y (hs ▸ hx))
  · rw [hoff hr hq, hM]
    exact h₁.gap β hβ (hβ'.trans h1) y
  · rw [hoff hr hq, hM]
    exact h₂.gap β hβ (hβ'.trans h2) y
  · rw [hr]
    exact h₁.row y (hs ▸ hx)
  · rw [hr]
    exact h₂.row y (hs ▸ hx)

/-- The open lines `j` with `ρ j` among the lines of a piece. -/
def openMark (H : Host) (ρ : Fin H.m → Bool) : (two : Bool) → PieceIx H two → Bool
  | false => Sum.elim ρ fun _ => false
  | true => Sum.elim (Sum.elim ρ fun _ => false) fun _ => false

/-- **Only the open lines of a piece touch the mass shell**, and their energy stays away from
zero. -/
theorem touches_moved {H : Host} {b : Fin H.l → ℤ} (h : Lowers H b) {m M μ Λ : ℝ} (hm : 0 < m)
    (hM : 0 < M) (hμ : 0 < μ) (hΛ : 0 < Λ) (s : Fin (H.c + 1)) (two : Bool) (w : Fin H.l → ℝ) :
    ∃ β₀, Touches ((pieceLines H s m M μ Λ two).reroute w) (fun s => (b s : ℝ))
      (openMark H (fun _ => true) two) β₀ ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i,
        openMark H (fun _ => true) two i = true →
          m / 2 ≤ |((pieceLines H s m M μ Λ two).reroute w).off (fun k => β * b k) i| := by
  obtain ⟨β₁, h₁⟩ := touches_host h hm hM hμ hΛ
  obtain ⟨β₂, h₂⟩ := touches_host h hm hm hμ hΛ
  have hmass (j) : loopMass s m M j = M ∨ loopMass s m M j = m := by
    unfold loopMass
    split_ifs <;> simp
  refine ⟨min (min β₁ β₂) (m / 6), h₁.pull h₂ (fun x => ?_)
    (lt_min (lt_min h₁.pos h₂.pos) (by positivity)) ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)), fun β h0 h1 x hx => ?_⟩
  · match two, x with
    | false, .inl j => exact ⟨.inl j, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | false, .inr (.inl j) =>
      exact ⟨.inr (.inl j), rfl, (hmass j).imp (fun h => ⟨rfl, rfl, h⟩) fun h => ⟨rfl, rfl, h⟩⟩
    | false, .inr (.inr j) => exact ⟨.inr (.inr j), rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | true, .inl (.inl j) => exact ⟨.inl j, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | true, .inl (.inr (.inl j)) =>
      exact ⟨.inr (.inl j), rfl, (hmass j).imp (fun h => ⟨rfl, rfl, h⟩) fun h => ⟨rfl, rfl, h⟩⟩
    | true, .inl (.inr (.inr j)) => exact ⟨.inr (.inr j), rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | true, .inr () => exact ⟨.inr (.inl s), rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  · have key (j : Fin H.m) : m / 2 ≤ |(hostLines H m M μ Λ).off (fun k => β * b k) (.inl j)| := by
      rw [off_hostLines]
      have h2 := h.1 j
      simp only [denLine, Sum.elim_inl] at h2 ⊢
      rw [h2.1]
      have h3 : (-3 : ℝ) ≤ ((rise H b ((j.castAdd (H.c + 1)).castAdd H.w) : ℤ) : ℝ) := by
        exact_mod_cast h2.2.2
      have h4 := h1.trans (min_le_right _ _)
      refine le_trans ?_ (le_abs_self _)
      push_cast
      nlinarith
    match two, x with
    | false, .inl j => exact key j
    | false, .inr _ => simp [openMark] at hx
    | true, .inl (.inl j) => exact key j
    | true, .inl (.inr _) => simp [openMark] at hx
    | true, .inr _ => simp [openMark] at hx

/-- The factors of the open lines of a graph. -/
noncomputable def openBound (H : Host) (ρ : Fin H.m → Bool) (ℓ : Fin H.l → Fin 4 → ℝ) : ℝ :=
  (∏ j, restSize (rowv (lineRow H (denLine H (.inl j))) ℓ)) *
    (1 + ∑ j with ρ j = true, √(restSize (rowv (lineRow H (denLine H (.inl j))) ℓ)))

theorem restBound_piece (H : Host) (s : Fin (H.c + 1)) (m M μ Λ : ℝ) (w : Fin H.l → ℝ)
    (ρ : Fin H.m → Bool) (ℓ : Fin H.l → Fin 4 → ℝ) : ∀ two,
    restBound ((pieceLines H s m M μ Λ two).reroute w) (pieceDeg H s two)
      (openMark H (fun _ => true) two) (openMark H ρ two) ℓ =
        (pieceLines H s m M μ Λ two).maj (pieceDeg H s two) ℓ * openBound H ρ ℓ := by
  rintro (_ | _)
  · unfold restBound openBound
    rw [mul_assoc]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [Finset.sum_filter]
    erw [Fintype.prod_sum_type, Fintype.sum_sum_type]
    simp only [openMark, restWeightOf, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
      ite_false, Finset.prod_const_one, mul_one, Finset.sum_const_zero, add_zero]
    rfl
  · unfold restBound openBound
    rw [mul_assoc]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [Finset.sum_filter]
    erw [Fintype.prod_sum_type, Fintype.sum_sum_type, Fintype.prod_sum_type, Fintype.sum_sum_type]
    simp only [openMark, restWeightOf, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
      ite_false, Finset.prod_const_one, mul_one, Finset.sum_const_zero, add_zero]
    rfl

theorem integrable_maj_piece {H : Host} {s : Fin (H.c + 1)}
    (h : Packed (lineRow H) (decaysAt H 1 s)) (m M μ Λ : ℝ) (two : Bool) :
    Integrable fun ℓ : Fin H.l → Fin 4 → ℝ =>
      (pieceLines H s m M μ Λ two).maj (pieceDeg H s two) ℓ :=
  (powerCount_piece h m M μ Λ two).2

/-- Twice the coefficient of the transfer in the line `j`, if the loop momenta move with
`v / 2` times the transfer. -/
def carry (H : Host) (v : Fin H.l → ℤ) (j : Fin H.m) : ℤ :=
  lineMomentum H (denLine H (.inl j)) (.inr true) -
    lineMomentum H (denLine H (.inl j)) (.inr false) +
      ∑ s, lineRow H (denLine H (.inl j)) s * v s

theorem carry_eq (H : Host) (v : Fin H.l → ℤ) (m M μ Λ : ℝ) (j : Fin H.m) :
    ((hostLines H m M μ Λ).reroute fun s => (v s : ℝ) / 2).c (.inl j) = (carry H v j : ℝ) / 2 := by
  simp only [ProjLines.reroute, hostLines, carry]
  push_cast
  rw [add_div, Finset.sum_div]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s _ => by ring)

/-- The contributions of the open lines outside `ρ` to the derivative in the transfer vanish, or two
of them cancel. -/
def Balanced (H : Host) (v : Fin H.l → ℤ) (ρ : Fin H.m → Bool) : Prop :=
  (∀ j, ρ j = false → carry H v j = 0) ∨ ∃ x y, x ≠ y ∧ ρ x = false ∧ ρ y = false ∧
    lineRow H (denLine H (.inl x)) = lineRow H (denLine H (.inl y)) ∧
    restCoeff H (denLine H (.inl x)) = restCoeff H (denLine H (.inl y)) ∧
    carry H v x = -carry H v y ∧ ∀ j, ρ j = false → j ≠ x → j ≠ y → carry H v j = 0

instance (H : Host) (v : Fin H.l → ℤ) (ρ : Fin H.m → Bool) : Decidable (Balanced H v ρ) := by
  unfold Balanced
  infer_instance

theorem drift_piece {H : Host} {v : Fin H.l → ℤ} {ρ : Fin H.m → Bool} (h : Balanced H v ρ)
    (s : Fin (H.c + 1)) (m M μ Λ : ℝ) (two : Bool) (a : Fin 3) (b : Fin H.l → ℝ)
    (ℓ : Fin H.l → Fin 4 → ℝ) :
    drift ((pieceLines H s m M μ Λ two).reroute fun s => (v s : ℝ) / 2)
      {i | openMark H (fun _ => true) two i = true ∧ openMark H ρ two i = false} a b ℓ = 0 := by
  classical
  set S := (hostLines H m M μ Λ).reroute fun s => (v s : ℝ) / 2
  let f (j : Fin H.m) : ℂ := ((S.c (.inl j) * rowv (S.row (.inl j)) ℓ a.succ : ℝ) : ℂ) *
    (S.den a 0 0 (shiftPt I b ℓ) (.inl j))⁻¹
  have e : drift ((pieceLines H s m M μ Λ two).reroute fun s => (v s : ℝ) / 2)
      {i | openMark H (fun _ => true) two i = true ∧ openMark H ρ two i = false} a b ℓ =
        ∑ j, if ρ j = false then f j else 0 := by
    cases two
    · unfold drift
      rw [Finset.sum_filter]
      erw [Fintype.sum_sum_type]
      simp only [openMark, Sum.elim_inl, Sum.elim_inr, true_and, Bool.false_eq_true, false_and,
        ite_false, Finset.sum_const_zero, add_zero]
      rfl
    · unfold drift
      rw [Finset.sum_filter]
      erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [openMark, Sum.elim_inl, Sum.elim_inr, true_and, Bool.false_eq_true, false_and,
        ite_false, Finset.sum_const_zero, add_zero]
      rfl
  have f0 {j} (hj : carry H v j = 0) : f j = 0 := by
    simp only [f, S, carry_eq, hj, Int.cast_zero, zero_div, zero_mul, ofReal_zero]
  rw [e]
  rcases h with h | ⟨x, y, hxy, hx, hy, hr, hq, hc, h⟩
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    exacts [f0 (h j hj), rfl]
  · rw [Finset.sum_eq_add x y hxy (fun j _ hj => by
      split_ifs with h1
      exacts [f0 (h j h1 hj.1 hj.2), rfl]) (by simp) (by simp), ite_eq_left hx, ite_eq_left hy]
    have h1 : S.row (.inl x) = S.row (.inl y) := hr
    have h2 : S.q (.inl x) = S.q (.inl y) := by
      change ((restCoeff H (denLine H (.inl x)) : ℤ) : ℝ) • restMomentum m =
        ((restCoeff H (denLine H (.inl y)) : ℤ) : ℝ) • restMomentum m
      rw [hq]
    have h3 : S.den a 0 0 (shiftPt I b ℓ) (.inl x) = S.den a 0 0 (shiftPt I b ℓ) (.inl y) := by
      have h4 : S.qx a 0 (shiftPt I b ℓ) (.inl x) = S.qx a 0 (shiftPt I b ℓ) (.inl y) := by
        funext μ
        simp only [ProjLines.qx, h1, h2, zero_mul]
      rw [ProjLines.den, ProjLines.den, h4]
      rfl
    have h4 : S.c (.inl x) = -S.c (.inl y) := by
      simp only [S, carry_eq, hc]
      push_cast
      ring
    simp only [f, h1, h3, h4]
    push_cast
    ring

/-- **The contour without shift for a piece of the difference**, for a general graph. -/
theorem tendsto_piece {H : Host} (X : Params) {M : ℝ} {s : Fin (H.c + 1)} (two : Bool)
    (hp : Packed (lineRow H) (decaysAt H 1 s)) {b v : Fin H.l → ℤ} (hL : Lowers H b)
    (hm : 0 < X.m) (hM : 0 < M) (hμ : 0 < X.mγ) (hΛ : 0 < X.Λ) {ρ : Fin H.m → Bool}
    (hρ : Balanced H v ρ) (hi : Integrable fun ℓ =>
      (pieceLines H s X.m M X.mγ X.Λ two).maj (pieceDeg H s two) ℓ * openBound H ρ ℓ) :
    Integrable (fun ℓ => ((pieceIntegrand H X M s two hp).reroute fun s => (v s : ℝ) / 2).proj X.m
        (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, ((pieceIntegrand H X M s two hp).reroute
          fun s => (v s : ℝ) / 2).proj X.m (shiftPt I (fun k => β * b k) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, ((pieceIntegrand H X M s two hp).reroute fun s => (v s : ℝ) / 2).proj X.m
          (shiftPt I 0 ℓ))) := by
  obtain ⟨β₀, hT, hoff⟩ := touches_moved hL hm hM hμ hΛ s two fun s => (v s : ℝ) / 2
  exact tendsto_rest ((pieceIntegrand H X M s two hp).reroute fun s => (v s : ℝ) / 2) hT
    (half_pos hm) hoff (r := openMark H ρ two)
    (fun β _ _ a ℓ => drift_piece hρ s X.m M X.mγ X.Λ two a (fun k => β * b k) ℓ)
    (hi.congr (.of_forall fun ℓ => (restBound_piece H s X.m M X.mγ X.Λ _ ρ ℓ two).symm)) X.m

/-! ### An additional photon -/

/-- The momenta of the open lines of `chordC i a`. -/
def rowsC : Fin 8 → Fin 4 → Fin 4 → ℤ :=
  let A := ![-1, -1, 0, 0]
  let B := ![-1, -1, 0, 1]
  let C := ![-1, 0, 0, 1]
  let D := ![-1, 0, 0, 0]
  let N := ![0, 0, 0, 1]
  ![![N, B, A, D], ![N, B, C, D], ![N, B, C, N], ![A, B, A, D], ![A, B, C, D], ![A, B, C, N],
    ![A, D, C, D], ![A, D, C, N]]

/-- The open lines on which the transfer acts, if there is only one. -/
def movedC : Fin 8 → Fin 4 → Bool :=
  let n := ![false, false, false, false]
  let x := ![true, false, false, false]
  let y := ![false, false, false, true]
  ![x, x, n, n, n, y, n, y]

/-- Triples of independent open lines. -/
def triplesC : Fin 8 → Fin 3 → Fin 3 → Fin 4 :=
  let T := fun f x y z : Fin 4 => ![![f, x, y], ![f, x, z], ![f, y, z]]
  let U := fun x y z : Fin 4 => fun _ : Fin 3 => ![x, y, z]
  ![T 3 0 1 2, T 1 0 2 3, U 0 1 2, U 0 1 3, T 3 0 1 2, T 2 3 0 1, U 1 0 2, T 0 3 1 2]

theorem rows_chordC : ∀ i a, ∀ j : Fin 4,
    lineRow (chordC i a) (denLine (chordC i a) (.inl j)) = rowsC a j := by decide +kernel

theorem balanced_chordC : ∀ i a, Balanced (chordC i a) ![1, 0, 0, 0] (movedC a) := by
  decide +kernel

theorem independent_chordC : ∀ a t, independent (n := 2) fun k => rowsC a (triplesC a t k) := by
  decide +kernel

theorem double_chordC : (rowsC 2 0 = rowsC 2 3) ∧ (rowsC 3 0 = rowsC 3 2) ∧
    (rowsC 6 1 = rowsC 6 3) := by decide +kernel

/-- The factors of the open lines are bounded by the triples. -/
theorem factors_chordC (a : Fin 8) {W : Fin 4 → ℝ} (h : ∀ j, 1 ≤ W j)
    (h2 : a = 2 → W 0 = W 3) (h3 : a = 3 → W 0 = W 2) (h6 : a = 6 → W 1 = W 3) :
    (∏ j, W j) * (1 + ∑ j with movedC a j = true, √(W j)) ≤
      2 * ∑ t, ∏ k, W (triplesC a t k) ^ (9 / 4 : ℝ) := by
  have p (j) : 0 < W j := one_pos.trans_le (h j)
  have q (x y z : Fin 4) : 0 ≤ W x ^ (9 / 4 : ℝ) * W y ^ (9 / 4 : ℝ) * W z ^ (9 / 4 : ℝ) := by
    have := p x
    have := p y
    have := p z
    positivity
  have r (f x y z : Fin 4) : W f * W x * W y * W z ≤ W f * W x * W y * W z * (1 + √(W x)) := by
    have := p f
    have := p x
    have := p y
    have := p z
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [Finset.sum_filter]
  fin_cases a <;>
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.prod_univ_four, Fin.prod_univ_three]
  · have := three_of_four (h 3) (h 0) (h 1) (h 2)
    change W 0 * W 1 * W 2 * W 3 * (1 + (√(W 0) + 0 + 0 + 0)) ≤ 2 * (_ * _ * _ + _ * _ * _ +
      _ * _ * _)
    exact le_trans (le_of_eq (by ring)) this
  · have := three_of_four (h 1) (h 0) (h 2) (h 3)
    change W 0 * W 1 * W 2 * W 3 * (1 + (√(W 0) + 0 + 0 + 0)) ≤ 2 * (_ * _ * _ + _ * _ * _ +
      _ * _ * _)
    exact le_trans (le_of_eq (by ring)) this
  · have h1 := double_line (h 0) (h 1) (h 2)
    have h4 := q 0 1 2
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + 0)) ≤ 2 * (W 0 ^ (9 / 4 : ℝ) *
      W 1 ^ (9 / 4 : ℝ) * W 2 ^ (9 / 4 : ℝ) + W 0 ^ (9 / 4 : ℝ) * W 1 ^ (9 / 4 : ℝ) *
        W 2 ^ (9 / 4 : ℝ) + W 0 ^ (9 / 4 : ℝ) * W 1 ^ (9 / 4 : ℝ) * W 2 ^ (9 / 4 : ℝ))
    rw [← h2 rfl]
    linarith
  · have h1 := double_line (h 0) (h 1) (h 3)
    have h4 := q 0 1 3
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + 0)) ≤ 2 * (W 0 ^ (9 / 4 : ℝ) *
      W 1 ^ (9 / 4 : ℝ) * W 3 ^ (9 / 4 : ℝ) + W 0 ^ (9 / 4 : ℝ) * W 1 ^ (9 / 4 : ℝ) *
        W 3 ^ (9 / 4 : ℝ) + W 0 ^ (9 / 4 : ℝ) * W 1 ^ (9 / 4 : ℝ) * W 3 ^ (9 / 4 : ℝ))
    rw [← h3 rfl]
    linarith
  · have := (r 3 0 1 2).trans (three_of_four (h 3) (h 0) (h 1) (h 2))
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + 0)) ≤ 2 * (_ * _ * _ + _ * _ * _ +
      _ * _ * _)
    exact le_trans (le_of_eq (by ring)) this
  · have := three_of_four (h 2) (h 3) (h 0) (h 1)
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + √(W 3))) ≤ 2 * (_ * _ * _ + _ * _ * _ +
      _ * _ * _)
    exact le_trans (le_of_eq (by ring)) this
  · have h1 := double_line (h 1) (h 0) (h 2)
    have h4 := q 1 0 2
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + 0)) ≤ 2 * (W 1 ^ (9 / 4 : ℝ) *
      W 0 ^ (9 / 4 : ℝ) * W 2 ^ (9 / 4 : ℝ) + W 1 ^ (9 / 4 : ℝ) * W 0 ^ (9 / 4 : ℝ) *
        W 2 ^ (9 / 4 : ℝ) + W 1 ^ (9 / 4 : ℝ) * W 0 ^ (9 / 4 : ℝ) * W 2 ^ (9 / 4 : ℝ))
    rw [← h6 rfl]
    linarith
  · have := three_of_four (h 0) (h 3) (h 1) (h 2)
    change W 0 * W 1 * W 2 * W 3 * (1 + (0 + 0 + 0 + √(W 3))) ≤ 2 * (_ * _ * _ + _ * _ * _ +
      _ * _ * _)
    exact le_trans (le_of_eq (by ring)) this

/-- The majorant with the factors of four open lines with the momenta `rowsC a`. -/
theorem integrable_rowsC {ι : Type*} [Fintype ι] (S : ProjLines 4 ι) (d : ι → ℕ)
    (hI : Integrable fun ℓ : Fin 4 → Fin 4 → ℝ => S.maj d ℓ) (a : Fin 8) :
    Integrable fun ℓ : Fin 4 → Fin 4 → ℝ => S.maj d ℓ * ((∏ j, restSize (rowv (rowsC a j) ℓ)) *
      (1 + ∑ j with movedC a j = true, √(restSize (rowv (rowsC a j) ℓ)))) := by
  have h := integrable_open (n := 2) S d hI (rowsC a) (movedC a)
    (fun t k => rowsC a (triplesC a t k)) (independent_chordC a) (C := 2) fun ℓ =>
      factors_chordC a (W := fun j => restSize (rowv (rowsC a j) ℓ)) (fun j => one_le_restSize _)
        (by rintro rfl; simp only [double_chordC.1]) (by rintro rfl; simp only [double_chordC.2.1])
        (by rintro rfl; simp only [double_chordC.2.2])
  exact h.congr (.of_forall fun ℓ => mul_assoc _ _ _)

/-- The factors of the open lines of `chordC i a`. -/
theorem openBound_chordC (i a) (ρ : Fin 4 → Bool) (ℓ : Fin 4 → Fin 4 → ℝ) :
    openBound (chordC i a) ρ ℓ = (∏ j, restSize (rowv (rowsC a j) ℓ)) *
      (1 + ∑ j with ρ j = true, √(restSize (rowv (rowsC a j) ℓ))) := by
  have e : (fun j : Fin 4 => lineRow (chordC i a) (denLine (chordC i a) (.inl j))) = rowsC a :=
    funext (rows_chordC i a)
  rw [← e]
  rfl

/-- The bound of the pieces of `chordC i a` is integrable. -/
theorem integrable_bound_chordC (i a) (s : Fin 4) (m M μ Λ : ℝ) (two : Bool) : Integrable fun ℓ =>
    (pieceLines (chordC i a) s m M μ Λ two).maj (pieceDeg (chordC i a) s two) ℓ *
      openBound (chordC i a) (movedC a) ℓ := by
  have h0 := integrable_maj_piece (packed_chordC i a s) m M μ Λ two
  have h := integrable_rowsC (pieceLines (chordC i a) s m M μ Λ two) (pieceDeg (chordC i a) s two)
    h0 a
  refine h.congr (.of_forall fun ℓ => ?_)
  exact congrArg _ (openBound_chordC i a (movedC a) ℓ).symm

/-- **The graphs with an additional photon, on the contour without shift.** For a piece of the
difference of two loop masses, in loop momenta which move with the transfer, the projected integrand
is absolutely integrable in all loop momenta together, and its integral is the limit of the
integrals over the shifted contours. -/
theorem settle_chordC (i a) (X : Params) {M : ℝ} (s : Fin 4) (two : Bool) (hm : 0 < X.m)
    (hM : 0 < M) (hμ : 0 < X.mγ) (hΛ : 0 < X.Λ) :
    Integrable (fun ℓ => ((pieceIntegrand (chordC i a) X M s two (packed_chordC i a s)).reroute
        ![1 / 2, 0, 0, 0]).proj X.m (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, ((pieceIntegrand (chordC i a) X M s two
          (packed_chordC i a s)).reroute ![1 / 2, 0, 0, 0]).proj X.m
            (shiftPt I (fun k => β * ((![1, 0, 0, -1] : Fin 4 → ℤ) k : ℝ)) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, ((pieceIntegrand (chordC i a) X M s two (packed_chordC i a s)).reroute
          ![1 / 2, 0, 0, 0]).proj X.m (shiftPt I 0 ℓ))) := by
  have e : (fun s : Fin 4 => ((![1, 0, 0, 0] : Fin 4 → ℤ) s : ℝ) / 2) = ![1 / 2, 0, 0, 0] := by
    funext s
    fin_cases s <;> simp
  have h := tendsto_piece X two (packed_chordC i a s) (gap_chordC i a) hm hM hμ hΛ
    (balanced_chordC i a) (integrable_bound_chordC i a s X.m M X.mγ X.Λ two)
  erw [e] at h
  exact h

/-! ### A mass insertion -/

/-- The momenta of the open lines of `massC i v`. -/
def rowsMassC : Fin 2 → Fin 3 → Fin 3 → ℤ :=
  let A := ![-1, -1, 0]
  let D := ![-1, 0, 0]
  ![![A, A, D], ![A, D, D]]

theorem rows_massC : ∀ i v, ∀ j : Fin 3,
    lineRow (massC i v) (denLine (massC i v) (.inl j)) = rowsMassC v j := by decide +kernel

theorem balanced_massC : ∀ i v, Balanced (massC i v) ![1, 0, 0] fun _ => false := by
  decide +kernel

theorem independent_massC :
    independent (n := 1) ![![-1, -1, 0], ![-1, 0, 0], ![0, 0, 1]] := by decide +kernel

/-- The majorant with the factors of three open lines with the momenta `rowsMassC v`. -/
theorem integrable_rowsMassC {ι : Type*} [Fintype ι] (S : ProjLines 3 ι) (d : ι → ℕ)
    (hI : Integrable fun ℓ : Fin 3 → Fin 4 → ℝ => S.maj d ℓ) (v : Fin 2) :
    Integrable fun ℓ : Fin 3 → Fin 4 → ℝ => S.maj d ℓ *
      ((∏ j, restSize (rowv (rowsMassC v j) ℓ)) *
        (1 + ∑ j with (fun _ : Fin 3 => false) j = true,
          √(restSize (rowv (rowsMassC v j) ℓ)))) := by
  have h := integrable_open (n := 1) (q := 1) S d hI (rowsMassC v)
    (fun _ => false) (fun _ => ![![-1, -1, 0], ![-1, 0, 0], ![0, 0, 1]])
    (fun _ => independent_massC) (C := 1) fun ℓ => by
      have hx := one_le_restSize (rowv ![-1, -1, 0] ℓ)
      have hy := one_le_restSize (rowv ![-1, 0, 0] ℓ)
      have hz := one_le_restSize (rowv ![0, 0, 1] ℓ)
      have h1 := double_line hx hy hz
      have h2 := double_line hy hx hz
      have x0 := one_pos.trans_le hx
      have y0 := one_pos.trans_le hy
      simp only [Bool.false_eq_true, Finset.filter_false, Finset.sum_empty, add_zero, mul_one,
        one_mul, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_three]
      fin_cases v
      · change restSize (rowv ![-1, -1, 0] ℓ) * restSize (rowv ![-1, -1, 0] ℓ) *
          restSize (rowv ![-1, 0, 0] ℓ) ≤ _
        exact (le_mul_of_one_le_right (by positivity) hz).trans h1
      · change restSize (rowv ![-1, -1, 0] ℓ) * restSize (rowv ![-1, 0, 0] ℓ) *
          restSize (rowv ![-1, 0, 0] ℓ) ≤ _
        refine (le_mul_of_one_le_right (by positivity) hz).trans ?_
        refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
        change _ = restSize (rowv ![-1, -1, 0] ℓ) ^ (9 / 4 : ℝ) *
          restSize (rowv ![-1, 0, 0] ℓ) ^ (9 / 4 : ℝ) * restSize (rowv ![0, 0, 1] ℓ) ^ (9 / 4 : ℝ)
        ring
  exact h.congr (.of_forall fun ℓ => mul_assoc _ _ _)

/-- The factors of the open lines of `massC i v`. -/
theorem openBound_massC (i v) (ρ : Fin 3 → Bool) (ℓ : Fin 3 → Fin 4 → ℝ) :
    openBound (massC i v) ρ ℓ = (∏ j, restSize (rowv (rowsMassC v j) ℓ)) *
      (1 + ∑ j with ρ j = true, √(restSize (rowv (rowsMassC v j) ℓ))) := by
  have e : (fun j : Fin 3 => lineRow (massC i v) (denLine (massC i v) (.inl j))) = rowsMassC v :=
    funext (rows_massC i v)
  rw [← e]
  rfl

/-- The bound of the pieces of `massC i v` is integrable. -/
theorem integrable_bound_massC (i v) (s : Fin 4) (m M μ Λ : ℝ) (two : Bool) : Integrable fun ℓ =>
    (pieceLines (massC i v) s m M μ Λ two).maj (pieceDeg (massC i v) s two) ℓ *
      openBound (massC i v) (fun _ => false) ℓ := by
  have h0 := integrable_maj_piece (packed_massC i v s) m M μ Λ two
  have h := integrable_rowsMassC (pieceLines (massC i v) s m M μ Λ two)
    (pieceDeg (massC i v) s two) h0 v
  refine h.congr (.of_forall fun ℓ => ?_)
  exact congrArg _ (openBound_massC i v (fun _ => false) ℓ).symm

/-- **The graphs with a mass insertion, on the contour without shift.** -/
theorem settle_massC (i v) (X : Params) {M : ℝ} (s : Fin 4) (two : Bool) (hm : 0 < X.m)
    (hM : 0 < M) (hμ : 0 < X.mγ) (hΛ : 0 < X.Λ) :
    Integrable (fun ℓ => ((pieceIntegrand (massC i v) X M s two (packed_massC i v s)).reroute
        ![1 / 2, 0, 0]).proj X.m (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, ((pieceIntegrand (massC i v) X M s two
          (packed_massC i v s)).reroute ![1 / 2, 0, 0]).proj X.m
            (shiftPt I (fun k => β * ((![1, 0, 0] : Fin 3 → ℤ) k : ℝ)) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, ((pieceIntegrand (massC i v) X M s two (packed_massC i v s)).reroute
          ![1 / 2, 0, 0]).proj X.m (shiftPt I 0 ℓ))) := by
  have e : (fun s : Fin 3 => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ) / 2) = ![1 / 2, 0, 0] := by
    funext s
    fin_cases s <;> simp
  have h := tendsto_piece X two (packed_massC i v s) (gap_massC i v) hm hM hμ hΛ
    (balanced_massC i v) (integrable_bound_massC i v s X.m M X.mγ X.Λ two)
  erw [e] at h
  exact h

end QED.FourLoop.Ring

end
