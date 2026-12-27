/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsValue

/-!
# The words are integrable over the momenta of their photons

`check_integrable`: if a word passes the test `Dia.check`, then its value `Env.prod` on the rotated
contour, multiplied with the functions of the photons, is integrable over the momenta of all
photons. The momentum of the longitudinal photon is fixed.

A line under the longitudinal photon has the momentum of a line without it, for external momenta
which are shifted by the momentum of this photon (`mom_shift`). So the bounds of `WardSlot` for one
line and for one counterterm next to a line apply. `Pays.bound` puts them together: the word is
bounded by one decaying propagator for each photon.
-/

@[expose] public section

open Complex MeasureTheory QED.ChainPilot.Mixed
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj

namespace QED.FourLoop.SetThree.Ward.Long

variable {c : ℕ} {E : Env} {b : Bool → ℝ} {e : ℝ} {x : Bool → Pt} {z : Pt}

/-- The photons of a line. -/
def photons (S : Fin c → Bool) : Finset (Fin c) := Finset.univ.filter fun j => S j = true

/-- The momenta of the photons on the contour. -/
noncomputable def contourPt (E : Env) (y : Fin c → Pt) : Fin c → Fin 4 → ℂ :=
  fun j => turn E.X.d (y j)

/-- The energy offsets of the external momenta, shifted for a line under the longitudinal photon. -/
def shiftB (b : Bool → ℝ) (e : ℝ) (v : Bool) (o : Bool) : ℝ := b o + if v then e else 0

/-- The external momenta, shifted for a line under the longitudinal photon. -/
def shiftX (x : Bool → Pt) (z : Pt) (v : Bool) (o : Bool) : Pt := x o + if v then z else 0

theorem mom_shift (hq : E.q = pair b x) (hκ : E.κ = turn e z) (y : Fin c → Pt) (o v : Bool)
    (S : Fin c → Bool) : E.mom (contourPt E y) o v S =
      mom E.X.d (fun o => turn (shiftB b e v o) (shiftX x z v o)) y o (photons S) := by
  simp only [Env.mom, mom, photons, Finset.sum_filter, hq, hκ, pair, shiftB, shiftX, contourPt]
  congr 1
  cases v
  · simp
  · exact turn_add ..

/-- The energy offset of a line that passes the test. -/
theorem room_shift (ho : E.X.Offsets 2 b e) {o v : Bool} {S : Fin c → Bool}
    (h : (Atom.line o v S).roomy = true) :
    |shiftB b e v o + (photons S).card * E.X.d| ≤ E.X.b₀ := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  change (photons S).card ≤ 2 at h2
  change v = true ∨ 1 ≤ (photons S).card at h1
  rw [shiftB]
  cases v with
  | false =>
    simpa using ho.value o _ (h1.resolve_left (by simp)) h2
  | true =>
    rcases Nat.eq_zero_or_pos (photons S).card with h0 | h0
    · simpa [h0] using ho.zero o
    · simpa using ho.moved o _ h0 h2

/-- The matrix of an atom without loop momentum is constant. -/
theorem mat_static {a : Atom c} (ha : a.static = true) (t : Fin c → Duo)
    (w w' : Fin c → Fin 4 → ℂ) : E.mat w t a = E.mat w' t a := by
  cases a <;> first | rfl | cases ha

/-- **A word has one decaying propagator for each photon of `T`.** -/
theorem Pays.bound (ho : E.X.Offsets 2 b e) (hq : E.q = pair b x) (hκ : E.κ = turn e z)
    (t : Fin c → Duo) {L : List (Atom c)} {T : Finset (Fin c)} (h : Pays L T)
    (hr : ∀ a ∈ L, a.roomy = true) :
    ∃ a, Early a ∧ Dom (decay T a) fun y => E.prod (contourPt E y) t L := by
  have h0 := E.X.nonneg
  have hm := E.X.lt
  induction h with
  | nil =>
    refine ⟨fun _ _ => 0, ⟨fun _ => continuous_const, fun _ _ _ _ => rfl⟩, ?_⟩
    exact (Dom.const (1 : Mat)).mono fun y => by simp [decay]
  | static a' ha' h ih =>
    obtain ⟨a, ha, h1⟩ := ih fun s hs => hr s (.tail _ hs)
    refine ⟨a, ha, ?_⟩
    simp only [Env.prod_cons, mat_static ha' t _ 0]
    exact h1.left (Dom.const _)
  | line o v S h ih =>
    obtain ⟨a, ha, h1⟩ := ih fun s hs => hr s (.tail _ hs)
    have hl := line_one (shiftX x z v) h0 hm (room_shift ho (hr _ (.head _)))
    refine ⟨a, ha, ?_⟩
    simp only [Env.prod_cons, Env.mat, mom_shift hq hκ]
    exact h1.left (hl.smul _)
  | @pay L T o v S k h hS hk hT ih =>
    obtain ⟨a, ha, h1⟩ := ih fun s hs => hr s (.tail _ hs)
    have hk' : k ∈ photons S := by simpa [photons] using hk
    let u : (Fin c → Pt) → Pt := fun y => shiftX x z v o + ∑ j ∈ (photons S).erase k, y j
    have hu (y : Fin c → Pt) : shiftX x z v o + ∑ j ∈ photons S, y j = y k + u y := by
      change _ = y k + (shiftX x z v o + _)
      rw [← Finset.add_sum_erase _ _ hk']; abel
    have ha' : Early (Function.update a k u) := by
      constructor
      · intro i
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self]; fun_prop
        · rw [Function.update_of_ne hi]; exact ha.cont i
      · intro i y y' hy
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self]
          refine congrArg (shiftX x z v o + ·) (Finset.sum_congr rfl fun j hj => hy j ?_)
          exact lt_of_le_of_ne (hS j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2)
            (Finset.ne_of_mem_erase hj)
        · rw [Function.update_of_ne hi]; exact ha.dep i y y' hy
    have hd (y : Fin c → Pt) : (1 + ‖shiftX x z v o + ∑ j ∈ photons S, y j‖)⁻¹ * decay T a y =
        decay (insert k T) (Function.update a k u) y := by
      rw [decay, decay, Finset.prod_insert hT, Function.update_self, hu]
      refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hT)]
    have hl := line_dom (shiftX x z v) h0 hm (room_shift ho (hr _ (.head _)))
    refine ⟨_, ha', ?_⟩
    simp only [Env.prod_cons, Env.mat, mom_shift hq hκ]
    exact ((hl.smul _).mul h1 fun y => by positivity).mono fun y => (hd y).le
  | absorb l o v S h ih =>
    obtain ⟨a, ha, h1⟩ := ih fun s hs => hr s (.tail _ (.tail _ hs))
    have hs := step_dom (shiftX x z v) h0 hm (room_shift ho (hr _ (.head _))) (E.ct₂ l) (E.ctm l)
    refine ⟨a, ha, ?_⟩
    simp only [Env.prod_cons, Env.mat, mom_shift hq hκ, ← mul_assoc, smul_mul_smul_comm]
    exact h1.left (hs.smul _)
  | @tree L T l o v S hS h ih =>
    obtain ⟨a, ha, h1⟩ := ih fun s hs => hr s (.tail _ hs)
    have hS' : photons S = ∅ := by simp [photons, hS]
    refine ⟨a, ha, ?_⟩
    simp only [Env.prod_cons, Env.mat, mom_shift hq hκ, hS', mom, Finset.sum_empty, add_zero]
    exact h1.left (Dom.const _)

/-- The value of a word is continuous in the momenta of the photons. -/
theorem prod_continuous (ho : E.X.Offsets 2 b e) (hq : E.q = pair b x) (hκ : E.κ = turn e z)
    (t : Fin c → Duo) {L : List (Atom c)} (hr : ∀ a ∈ L, a.roomy = true) :
    Continuous fun y => E.prod (contourPt E y) t L := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    simp only [Env.prod_cons]
    refine Continuous.matrix_mul ?_ (ih fun s hs => hr s (.tail _ hs))
    have ha := hr a (.head _)
    cases a with
    | line o v S =>
      simp only [Env.mat, mom_shift hq hκ]
      have h : Continuous fun y : Fin c → Pt => epC E.X.m 0 (mom E.X.d
          (fun o => turn (shiftB b e v o) (shiftX x z v o)) y o (photons S)) :=
        slot_cont (shiftX x z v) E.X.nonneg E.X.lt (s := .line o (photons S)) (room_shift ho ha)
      exact h.const_smul (1 / I)
    | kinetic l o v S =>
      simp only [Env.mat, mom_shift hq hκ]
      have h : Continuous fun y : Fin c → Pt => stepValue E.X.m (E.ct₂ l) (E.ctm l) (mom E.X.d
          (fun o => turn (shiftB b e v o) (shiftX x z v o)) y o (photons S)) :=
        slot_cont (b := shiftB b e v) (shiftX x z v) E.X.nonneg E.X.lt
          (s := .step (E.ct₂ l) (E.ctm l) o (photons S)) trivial
      exact h.const_smul I
    | gauge a => exact continuous_const
    | current l a => exact continuous_const
    | slash => exact continuous_const
    | slashCt l => exact continuous_const

/-- **A word that passes the test is integrable** over the momenta of its photons, with their
functions. -/
theorem check_integrable (E : Env) {b : Bool → ℝ} {e : ℝ} {x : Bool → Pt} {z : Pt}
    (ho : E.X.Offsets 2 b e) (hq : E.q = pair b x) (hκ : E.κ = turn e z) {d : Dia}
    (hd : d.check = true) (t : Fin d.1 → Duo) (r : ℂ) :
    MatIntegrable volume fun y : Fin d.1 → Pt =>
      ((∏ k, E.X.D (y k)) * r) • E.prod (fun j => turn E.X.d (y j)) t d.2 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hd
  have hr := List.all_eq_true.mp h1
  obtain ⟨a, ha, hb⟩ := (pays_sound _ _ h2).bound ho hq hκ t hr
  exact integrable_of_dom E.X.tame ha (prod_continuous ho hq hκ t hr) hb r

end QED.FourLoop.SetThree.Ward.Long

end
