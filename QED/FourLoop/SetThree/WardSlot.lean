/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardTriangle

/-!
# Words with any number of other photons

A `Slot c` is a factor of the electron line in a graph with `c` other photons. A line or a
counterterm step carries the external momentum of its side and the momenta of a set of photons.

`Fits L T` is the power counting of a word by its order: each photon of `T` has a line of its own
which is under this photon and under earlier ones only, and each counterterm step has a line of the
same momentum on its left. Then the word, and the sum of its insertions at momentum zero, are
bounded on the rotated contour by one decaying propagator for each photon of `T` (`Fits.bound`).
Hence they are integrable with the photon functions if `T` contains all photons
(`Fits.integrable`).
-/

@[expose] public section

open Complex MeasureTheory QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- A factor of the electron line with `c` other photons. The Boolean is `true` on the left of the
external photon, and the finite set contains the photons above the line. -/
inductive Slot (c : ℕ)
  | line (o : Bool) (S : Finset (Fin c))
  | vertex (A : Mat)
  | step (d₂ dm : ℂ) (o : Bool) (S : Finset (Fin c))

variable {c : ℕ}

/-- The momentum of a line: the external momentum of its side and the photons of `S`. -/
noncomputable def mom (d : ℝ) (q : Bool → Fin 4 → ℂ) (y : Fin c → Pt) (o : Bool)
    (S : Finset (Fin c)) : Fin 4 → ℂ := q o + ∑ j ∈ S, turn d (y j)

/-- The factor of a slot. -/
noncomputable def Slot.factor (d : ℝ) (q : Bool → Fin 4 → ℂ) (y : Fin c → Pt) : Slot c → Factor
  | line o S => .line (mom d q y o S)
  | vertex A => .vertex A
  | step d₂ dm o S => .step d₂ dm (mom d q y o S)

/-- The energy offset of a line is at most `b₀`. -/
def Slot.Room (b₀ d : ℝ) (b : Bool → ℝ) : Slot c → Prop
  | line o S => |b o + S.card * d| ≤ b₀
  | _ => True

theorem mom_turn (d : ℝ) (b : Bool → ℝ) (x : Bool → Pt) (y : Fin c → Pt) (o : Bool)
    (S : Finset (Fin c)) : mom d (fun o => turn (b o) (x o)) y o S =
      turn (b o + S.card * d) (x o + ∑ j ∈ S, y j) := by
  unfold mom
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.card_insert_of_notMem hk,
      add_left_comm, ih, turn_add]
    congr 1
    · push_cast; ring
    · abel

/-- The value of a word of slots. -/
noncomputable def val (m d : ℝ) (q : Bool → Fin 4 → ℂ) (L : List (Slot c)) (y : Fin c → Pt) : Mat :=
  ((L.map (Slot.factor d q y)).map fun f => (f.letter m 0).value).prod

/-- The sum of the insertions of `κ` at momentum zero. -/
noncomputable def zer (m d : ℝ) (κ : Fin 4 → ℂ) (q : Bool → Fin 4 → ℂ) (L : List (Slot c))
    (y : Fin c → Pt) : Mat := zeroSum m κ (L.map (Slot.factor d q y))

theorem val_cons (m d : ℝ) (q : Bool → Fin 4 → ℂ) (s : Slot c) (L : List (Slot c))
    (y : Fin c → Pt) : val m d q (s :: L) y =
      ((s.factor d q y).letter m 0).value * val m d q L y := by simp [val]

theorem zer_cons (m d : ℝ) (κ : Fin 4 → ℂ) (q : Bool → Fin 4 → ℂ) (s : Slot c) (L : List (Slot c))
    (y : Fin c → Pt) : zer m d κ q (s :: L) y =
      (s.factor d q y).zeroInsertion m κ * val m d q L y +
        ((s.factor d q y).letter m 0).value * zer m d κ q L y := rfl

/-- The power counting of a word by its order, from left to right. -/
inductive Fits : List (Slot c) → Finset (Fin c) → Prop
  | nil : Fits [] ∅
  | vertex {L T} (A : Mat) (h : Fits L T) : Fits (.vertex A :: L) T
  | line {L T} (o : Bool) (S : Finset (Fin c)) (h : Fits L T) : Fits (.line o S :: L) T
  | pay {L T} (o : Bool) (S : Finset (Fin c)) (k : Fin c) (h : Fits L T) (hS : ∀ j ∈ S, j ≤ k)
      (hk : k ∈ S) (hT : k ∉ T) : Fits (.line o S :: L) (insert k T)
  | absorb {L T} (d₂ dm : ℂ) (o : Bool) (S : Finset (Fin c)) (h : Fits L T) :
      Fits (.line o S :: .step d₂ dm o S :: L) T
  | tree {L T} (d₂ dm : ℂ) (o : Bool) (h : Fits L T) : Fits (.step d₂ dm o ∅ :: L) T

section Bounds
variable {m b₀ d : ℝ} {b : Bool → ℝ} (x : Bool → Pt)

theorem line_dom (h0 : 0 ≤ b₀) (hm : b₀ < m) {o : Bool} {S : Finset (Fin c)}
    (h : |b o + S.card * d| ≤ b₀) : Dom (fun y : Fin c → Pt => (1 + ‖x o + ∑ j ∈ S, y j‖)⁻¹)
      fun y => epC m 0 (mom d (fun o => turn (b o) (x o)) y o S) := by
  obtain ⟨C, hC, hb⟩ := epC_decay h0 hm
  exact ⟨C, hC, fun y i j => by beta_reduce; rw [mom_turn]; exact hb _ h _ i j⟩

theorem line_one (h0 : 0 ≤ b₀) (hm : b₀ < m) {o : Bool} {S : Finset (Fin c)}
    (h : |b o + S.card * d| ≤ b₀) : Dom (fun _ : Fin c → Pt => 1)
      fun y => epC m 0 (mom d (fun o => turn (b o) (x o)) y o S) :=
  (line_dom x h0 hm h).mono fun y =>
    inv_le_one_of_one_le₀ (by linarith [norm_nonneg (x o + ∑ j ∈ S, y j)])

theorem den_ne (h0 : 0 ≤ b₀) (hm : b₀ < m) {o : Bool} {S : Finset (Fin c)}
    (h : |b o + S.card * d| ≤ b₀) (y : Fin c → Pt) :
    denC m 0 (mom d (fun o => turn (b o) (x o)) y o S) ≠ 0 := by
  rw [mom_turn]; exact den_turn_ne h0 hm h _

/-- A counterterm step next to a line of the same momentum. -/
theorem line_step {q : Fin 4 → ℂ} (h : denC m 0 q ≠ 0) (d₂ dm : ℂ) :
    epC m 0 q * stepValue m d₂ dm q = (-d₂) • (1 : Mat) + ((d₂ - dm) * m) • epC m 0 q := by
  have e : stepValue m d₂ dm q = (-d₂) • inv m q + ((d₂ - dm) * m) • (1 : Mat) := by
    rw [stepValue, inv]; module
  rw [e, mul_add, mul_smul_comm, mul_smul_comm, (inverse_epC h).1, mul_one]

theorem step_dom (h0 : 0 ≤ b₀) (hm : b₀ < m) {o : Bool} {S : Finset (Fin c)}
    (h : |b o + S.card * d| ≤ b₀) (d₂ dm : ℂ) : Dom (fun _ : Fin c → Pt => 1) fun y =>
      epC m 0 (mom d (fun o => turn (b o) (x o)) y o S) *
        stepValue m d₂ dm (mom d (fun o => turn (b o) (x o)) y o S) := by
  simp only [line_step (den_ne x h0 hm h _)]
  exact ((Dom.const 1).smul _).add ((line_one x h0 hm h).smul _)

/-- **The word and its insertions at momentum zero have one decaying propagator for each photon of
`T`.** -/
theorem Fits.bound (h0 : 0 ≤ b₀) (hm : b₀ < m) (κ : Fin 4 → ℂ) {L : List (Slot c)}
    {T : Finset (Fin c)} (h : Fits L T) (hr : ∀ s ∈ L, s.Room b₀ d b) :
    ∃ a, Early a ∧ Dom (decay T a) (val m d (fun o => turn (b o) (x o)) L) ∧
      Dom (decay T a) (zer m d κ (fun o => turn (b o) (x o)) L) := by
  induction h with
  | nil =>
    refine ⟨fun _ _ => 0, ⟨fun _ => continuous_const, fun _ _ _ _ => rfl⟩, ?_, ?_⟩
    · exact (Dom.const (1 : Mat)).mono fun y => by simp [decay]
    · exact Dom.zero
  | @vertex L T A h ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih fun s hs => hr s (.tail _ hs)
    refine ⟨a, ha, ?_, ?_⟩
    · exact h1.left (Dom.const A)
    · have e : zer m d κ (fun o => turn (b o) (x o)) (.vertex A :: L) =
          fun y => A * zer m d κ (fun o => turn (b o) (x o)) L y := by
        funext y
        rw [zer_cons]
        simp [Slot.factor, Factor.zeroInsertion, Factor.letter, Letter.vertex]
      rw [e]
      exact h2.left (Dom.const A)
  | @line L T o S h ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih fun s hs => hr s (.tail _ hs)
    have hl := line_one x h0 hm (hr _ (.head _))
    refine ⟨a, ha, h1.left hl, ?_⟩
    have h3 := h1.left ((hl.left (Dom.const (slashC κ))).left hl)
    obtain ⟨C, hC, t⟩ := h3.add (h2.left hl)
    refine ⟨C, hC, fun y i j => ?_⟩
    have := t y i j
    rw [zer_cons]
    simpa only [Slot.factor, Factor.zeroInsertion, Factor.letter, Letter.line, mul_assoc] using this
  | @pay L T o S k h hS hk hT ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih fun s hs => hr s (.tail _ hs)
    let v : (Fin c → Pt) → Pt := fun y => x o + ∑ j ∈ S.erase k, y j
    have hv (y : Fin c → Pt) : x o + ∑ j ∈ S, y j = y k + v y := by
      change _ = y k + (x o + _)
      rw [← Finset.add_sum_erase _ _ hk]; abel
    have ha' : Early (Function.update a k v) := by
      constructor
      · intro i
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self]; fun_prop
        · rw [Function.update_of_ne hi]; exact ha.cont i
      · intro i y y' hy
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self]
          refine congrArg (x o + ·) (Finset.sum_congr rfl fun j hj => hy j ?_)
          exact lt_of_le_of_ne (hS j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        · rw [Function.update_of_ne hi]; exact ha.dep i y y' hy
    have hd (y : Fin c → Pt) : (1 + ‖x o + ∑ j ∈ S, y j‖)⁻¹ * decay T a y =
        decay (insert k T) (Function.update a k v) y := by
      rw [decay, decay, Finset.prod_insert hT, Function.update_self, hv]
      refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hT)]
    have hg (y : Fin c → Pt) : (0 : ℝ) ≤ (1 + ‖x o + ∑ j ∈ S, y j‖)⁻¹ := by positivity
    have hl := line_dom x h0 hm (hr _ (.head _))
    have hl1 := line_one x h0 hm (hr _ (.head _))
    have r1 := (hl.mul h1 hg).mono fun y => (hd y).le
    have r2 := (hl.mul h2 hg).mono fun y => (hd y).le
    have r3 := (hl.mul ((h1.left hl1).left (Dom.const (slashC κ))) hg).mono fun y => (hd y).le
    refine ⟨_, ha', r1, ?_⟩
    obtain ⟨C, hC, t⟩ := r3.add r2
    refine ⟨C, hC, fun y i j => ?_⟩
    have := t y i j
    rw [zer_cons]
    simpa only [Slot.factor, Factor.zeroInsertion, Factor.letter, Letter.line, mul_assoc] using this
  | @absorb L T d₂ dm o S h ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih fun s hs => hr s (.tail _ (.tail _ hs))
    have hl1 := line_one x h0 hm (hr _ (.head _))
    have hs := step_dom x h0 hm (hr _ (.head _)) d₂ dm
    have r1 := h1.left hs
    have r2 := h2.left hs
    have r3 := (r1.left (Dom.const (slashC κ))).left hl1
    have r4 := (h1.left (Dom.const (d₂ • slashC κ))).left hl1
    refine ⟨a, ha, ?_, ?_⟩
    · obtain ⟨C, hC, t⟩ := r1
      refine ⟨C, hC, fun y i j => ?_⟩
      have := t y i j
      rw [val_cons, val_cons]
      simpa only [Slot.factor, Factor.letter, Letter.line, Letter.step, mul_assoc] using this
    · obtain ⟨C, hC, t⟩ := r3.add (r4.add r2)
      refine ⟨C, hC, fun y i j => ?_⟩
      have := t y i j
      rw [zer_cons, zer_cons, val_cons]
      simpa only [Slot.factor, Factor.zeroInsertion, Factor.letter, Letter.line, Letter.step,
        mul_assoc, mul_add] using this
  | @tree L T d₂ dm o h ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih fun s hs => hr s (.tail _ hs)
    have hs : Dom (fun _ : Fin c → Pt => 1) fun y =>
        stepValue m d₂ dm (mom d (fun o => turn (b o) (x o)) y o ∅) := by
      simpa only [mom, Finset.sum_empty, add_zero] using
        Dom.const (stepValue m d₂ dm (turn (b o) (x o)))
    exact ⟨a, ha, h1.left hs, (h1.left (Dom.const (d₂ • slashC κ))).add (h2.left hs)⟩

/-! ### Continuity -/

theorem continuous_mom (d : ℝ) (q : Bool → Fin 4 → ℂ) (o : Bool) (S : Finset (Fin c)) :
    Continuous fun y : Fin c → Pt => mom d q y o S :=
  continuous_const.add (continuous_finsetSum _ fun j _ => (continuous_turn d).comp
    (continuous_apply j))

theorem continuous_slashC : Continuous slashC := by unfold slashC; fun_prop

theorem slot_cont (h0 : 0 ≤ b₀) (hm : b₀ < m) {s : Slot c} (hr : s.Room b₀ d b) :
    Continuous fun y => ((s.factor d (fun o => turn (b o) (x o)) y).letter m 0).value := by
  cases s with
  | line o S =>
    have e : (fun y : Fin c → Pt => epC m 0 (mom d (fun o => turn (b o) (x o)) y o S)) =
        (fun z => epC m 0 (turn (b o + S.card * d) z)) ∘ fun y => x o + ∑ j ∈ S, y j := by
      funext y; rw [mom_turn]; rfl
    change Continuous fun y : Fin c → Pt => epC m 0 (mom d (fun o => turn (b o) (x o)) y o S)
    rw [e]
    exact (continuous_epC_turn h0 hm hr).comp (by fun_prop)
  | vertex A => exact continuous_const
  | step d₂ dm o S =>
    change Continuous fun y : Fin c → Pt => stepValue m d₂ dm (mom d _ y o S)
    unfold stepValue
    exact ((continuous_slashC.comp (continuous_mom d _ o S)).const_smul d₂ |>.add
      continuous_const).neg

theorem word_cont (h0 : 0 ≤ b₀) (hm : b₀ < m) (κ : Fin 4 → ℂ) {L : List (Slot c)}
    (hr : ∀ s ∈ L, s.Room b₀ d b) : Continuous (val m d (fun o => turn (b o) (x o)) L) ∧
      Continuous (zer m d κ (fun o => turn (b o) (x o)) L) := by
  induction L with
  | nil => exact ⟨continuous_const, continuous_const⟩
  | cons s L ih =>
    obtain ⟨h1, h2⟩ := ih fun t ht => hr t (.tail _ ht)
    have hs := slot_cont x h0 hm (hr s (.head _))
    have hz : Continuous fun y =>
        (s.factor d (fun o => turn (b o) (x o)) y).zeroInsertion m κ := by
      cases s with
      | line o S => exact (hs.matrix_mul continuous_const).matrix_mul hs
      | vertex A => exact continuous_const
      | step d₂ dm o S => exact continuous_const
    constructor
    · exact (hs.matrix_mul h1).congr fun y => (val_cons ..).symm
    · exact ((hz.matrix_mul h1).add (hs.matrix_mul h2)).congr fun y => (zer_cons ..).symm

/-- **The words are integrable over the momenta of all other photons.** -/
theorem Fits.integrable (h0 : 0 ≤ b₀) (hm : b₀ < m) (κ : Fin 4 → ℂ) {L : List (Slot c)}
    (h : Fits L Finset.univ) (hr : ∀ s ∈ L, s.Room b₀ d b) {D : Pt → ℂ} (hD : Tame D) (z : ℂ) :
    MatIntegrable volume (fun y => ((∏ k, D (y k)) * z) •
        val m d (fun o => turn (b o) (x o)) L y) ∧
      MatIntegrable volume fun y => ((∏ k, D (y k)) * z) •
        zer m d κ (fun o => turn (b o) (x o)) L y := by
  obtain ⟨a, ha, h1, h2⟩ := h.bound x h0 hm κ hr
  obtain ⟨c1, c2⟩ := word_cont x h0 hm κ hr
  exact ⟨integrable_of_dom hD ha c1 h1 z, integrable_of_dom hD ha c2 h2 z⟩

end Bounds

end QED.FourLoop.SetThree.Ward
end
