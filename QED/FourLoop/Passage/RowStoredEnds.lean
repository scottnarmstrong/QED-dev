/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndLeg
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.Passage.RowTwoEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A stored row between two ends

A stored row without a target. Its path may begin at `0`, and the row has limits at both ends.

* `Stored.endsTest`: the test of the points;
* `Stored.checked`: all finite checks of the row, from the tests of the legs and the joints;
* `Stored.totalLegs_le`: the sum of the errors;
* `Stored.tendsto_first`, `Stored.tendsto_last`: **the limits of the row at both ends**, from the
  conditions `FinEnd` and `FarEnd` of the first and the last leg.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Finset Matrix Filter Topology

noncomputable section

namespace Stored

variable {D : Stored} {N : ℕ}

variable (D) in
/-- The points increase from a number that is not negative, and the last leg begins at `1` or later.
The points `bad` are not inside a leg. All legs were written with the offset which the tests
use. -/
def endsTest (bad : List (ℕ × ℕ)) : Bool :=
  and (and (decide (D.offs = List.replicate (D.K + 1) offset)) (decide (1 ≤ D.x D.K)))
    (and (allBelow (fun k => decide (D.x k < D.x (k + 1))) D.K)
    (bad.all fun q => and (allBelow (fun k =>
      or (decide ((q.1 / q.2 : ℚ) ≤ D.x k)) (decide (D.x (k + 1) ≤ q.1 / q.2))) D.K)
        (decide ((q.1 / q.2 : ℚ) ≤ D.x D.K))))

section Points

variable {bad : List (ℕ × ℕ)} (h : D.endsTest bad = true)

include h

theorem one_le_last : 1 ≤ D.x D.K :=
  of_decide_eq_true ((Bool.and_eq_true _ _).to_iff.1 ((Bool.and_eq_true _ _).to_iff.1 h).1).2

theorem ends_mono (k : ℕ) (hk : k < (D.row N).K) : (D.row N).p k < (D.row N).p (k + 1) :=
  Rat.cast_lt.2 (of_decide_eq_true (allBelow_sound
    ((Bool.and_eq_true _ _).to_iff.1 ((Bool.and_eq_true _ _).to_iff.1 h).2).1 k hk))

theorem ends_not_bad (k : ℕ) (hk : k ≤ (D.row N).K) (y : ℝ) (hy : y ∈ (D.row N).leg k) :
    y ∉ badSet bad := by
  intro h1
  obtain ⟨q, hq, rfl⟩ := mem_badSet.1 h1
  have h2 := List.all_eq_true.1 ((Bool.and_eq_true _ _).to_iff.1
    ((Bool.and_eq_true _ _).to_iff.1 h).2).2 q hq
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  have e1 : (q.1 / q.2 : ℝ) = ((q.1 / q.2 : ℚ) : ℝ) := by push_cast; rfl
  unfold RowData.leg at hy
  split_ifs at hy with h5
  · have h6 := allBelow_sound h3 k h5
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h6
    rw [e1] at hy
    rcases h6 with h6 | h6
    · exact absurd hy.1 (not_lt.2 (Rat.cast_le.2 h6))
    · exact absurd hy.2 (not_lt.2 (Rat.cast_le.2 h6))
  · obtain rfl : k = D.K := le_antisymm hk (not_lt.1 h5)
    rw [e1] at hy
    exact absurd hy (not_lt.2 (Rat.cast_le.2 (of_decide_eq_true h4)))

end Points

theorem x_nonneg (k : ℕ) : 0 ≤ (D.row N).p k := by
  rw [p_eq]
  positivity

/-- **All finite checks of a stored row without a target.** -/
theorem checked {bad : List (ℕ × ℕ)} (h : D.endsTest bad = true) (hS : incrs D.sys = true)
    (hc : ∀ i : Fin N, ∀ y : ℝ, 0 < y → y ∉ badSet bad → evp (eqLead D.sys i) y ≠ 0)
    (hF : ∀ k < D.K, FinChecks N D.cs (D.leg k)) (hL : ∀ k < D.K, D.legTest k = true)
    (hF' : FarChecks N D.cs D.far) (hL' : D.farTests N = true)
    (hJ : ∀ k < D.K, (D.row N).JointOk (eqE D.sys) (eqM D.sys) k) :
    Checked (D.row N) (eqE D.sys) (eqM D.sys) := by
  have hpos (k : ℕ) (y : ℝ) (hy : y ∈ (D.row N).leg k) : 0 < y := by
    unfold RowData.leg at hy
    split_ifs at hy with h1
    · exact (x_nonneg k).trans_lt hy.1
    · exact (x_nonneg k).trans_lt hy
  have hreg (k : ℕ) (hk : k ≤ D.K) (y : ℝ) (hy : y ∈ (D.row N).leg k) (i : Fin N) :
      evp (eqLead D.sys i) y ≠ 0 := hc i y (hpos k y hy) (ends_not_bad h k hk y hy)
  have h1 := one_le_last h
  refine ⟨x_nonneg 0, ?_, ends_mono h, fun k hk y hy s => hreg k hk y hy s.1, fun k hk y hy => ?_,
    fun k hk y hy => residual hk (hF k hk) (hL k hk) hy
      (leadMat_mul_eq hS (hreg k (le_of_lt hk) y hy)),
    fun y hy => residual_far hF' h1 hL' hy (leadMat_mul_eq hS (hreg D.K le_rfl y hy)), hJ⟩
  · exact one_pos.trans_le (by exact_mod_cast h1 : (1 : ℝ) ≤ D.x D.K)
  · rcases lt_or_eq_of_le hk with hk | rfl
    · exact deriv hk (hF k hk) (hL k hk) hy
    · exact deriv_far hF' h1 hy

theorem totalLegs_le {ε : ℚ} (h : decide (D.totalQ N ≤ ε) = true) : totalLegs (D.row N) ≤ ε := by
  refine le_trans ?_ (total_le (N := N) h)
  have h1 : 0 ≤ (D.row N).δ 0 := by
    change (0 : ℝ) ≤ ((D.d 0 : ℚ) : ℝ)
    rw [d]
    positivity
  rw [totalLegs, RowData.total]
  linarith

/-! ### The limits at both ends -/

/-- The product of a row and the functions, for the lowest order. -/
theorem dot_ord (v w : Ord (fun _ : Fin N => 0) → ℝ) :
    v ⬝ᵥ w = ∑ j : Fin N, v ⟨j, 0⟩ * w ⟨j, 0⟩ := by
  rw [dotProduct, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Fin.sum_univ_one _

variable {M d : ℕ} {Xs : List Further} {σ τ : ℕ → Size} {G : ℝ → Fin N → ℝ}
  {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ} {b : Fin Xs.length → ℝ}

/-- **The limit at the first point**, which is the centre of the first leg. -/
theorem tendsto_first (hK : 0 < D.K) {Es : List EndData} (hE : (D.leg 0).length = Es.length)
    {C R Q : ℕ} (hp : D.pt 0 = (C, Q)) (hR : 0 < R) (hQ : 0 < Q)
    (h : FinEnd ((D.leg 0).zip Es) D.sys N C R Q M d Xs σ τ)
    (hH : ∀ᶠ x in 𝓝[>] (C / Q : ℝ), ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G ((C + R * z) / Q) j) (c j))
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H ((C + R * z) / Q) e) (b e)) :
    Tendsto (fun x => (D.row N).lam 0 x ⬝ᵥ fun s => G x s.1) (𝓝[>] (D.row N).p 0)
      (𝓝 (∑ j : Fin N, (endFun (((D.leg 0).zip Es).map fun B => B.1.finEnd B.2.den B.2.w B.2.coef)
        (fun l => cvFin C R Q l d) Xs σ M (Q ^ d) j : ℝ) * c j + ∑ e : Fin Xs.length,
          (endRow (((D.leg 0).zip Es).map fun B => B.1.finEnd B.2.den B.2.w B.2.coef)
            (fun l => cvFin C R Q l d) Xs τ M (Q ^ d) e : ℝ) * b e)) := by
  have key := h.tendsto hR hQ hH hG hH'
  rw [List.map_fst_zip hE.le] at key
  rw [p_eq, hp, lam_fin hK]
  simp only [dot_ord]
  exact key

/-- **The limit at infinity.** -/
theorem tendsto_last {Es : List EndData} (hE : D.far.length = Es.length) {R Q : ℕ} (hR : 0 < R)
    (hQ : 0 < Q) (h : FarEnd ((D.far.map Prod.fst).zip Es) D.sys N R Q M d Xs σ τ)
    (hH : ∀ᶠ x in atTop, ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G (Q / (R * z)) j) (c j))
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H (Q / (R * z)) e) (b e)) :
    Tendsto (fun x => (D.row N).lam D.K x ⬝ᵥ fun s => G x s.1) atTop
      (𝓝 (∑ j : Fin N, (endFun (((D.far.map Prod.fst).zip Es).map
        fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar R Q l d) Xs σ (M + d)
          (R ^ d) j : ℝ) * c j + ∑ e : Fin Xs.length, (endRow (((D.far.map Prod.fst).zip Es).map
            fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar R Q l d) Xs τ (M + d)
              (R ^ d) e : ℝ) * b e)) := by
  have key := h.tendsto hR hQ hH hG hH'
  rw [List.map_fst_zip (by rw [List.length_map]; exact hE.le)] at key
  rw [lam_far]
  simp only [dot_ord]
  exact key

end Stored

end

end QED.FourLoop.Passage.Leg
