/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWordMatch

/-!
# Fibration of principal values across the zero of the leading coefficient of the pole
-/

@[expose] public section

open Set Filter Real QED.Polylog.MwordTable
open scoped Topology

namespace QED.Polylog

variable {c c' : ℕ → ℝ → ℝ} {g : ℕ → ℕ → ℝ → ℝ} {S w : List ℕ} {d : ℕ} {q : ℝ → ℝ} {b y : ℝ}

/-- The coefficient of `π ^ 2 / 2` in the principal value of `[-a, x, y]`. -/
noncomputable def pvCorr (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 1
  | x :: y :: _ => log (a + x) + mwordInf [y]

/-- Words at infinity; for a negative first letter `d` the principal value without its `π ^ 2`. -/
noncomputable def pvWords (c : ℕ → ℝ → ℝ) (d : ℕ) (w : List ℕ) (y : ℝ) : ℝ :=
  if w.head? = some d ∧ c d y < 0 then mwordInfPV (c d y) (w.tail.map (c · y)) -
    π ^ 2 / 2 * pvCorr (-c d y) (w.tail.map (c · y)) else mwordInf (w.map (c · y))

/-- The letter `d` occurs at most as first letter of a word of length at most three. -/
def PvShape (d : ℕ) (S w : List ℕ) : Prop :=
  (∀ i ∈ w, i ∈ S) ∨ ∃ v, w = d :: v ∧ v.length ≤ 2 ∧ ∀ i ∈ v, i ∈ S

theorem pvWords_of_mem (hd : d ∉ S) (hw : ∀ i ∈ w, i ∈ S) (y : ℝ) :
    pvWords c d w y = mwordInf (w.map (c · y)) :=
  ite_eq_right fun h => hd (hw d (List.mem_of_mem_head? h.1))

theorem PvLetters.pvWords_hasDerivAt {U : Set ℝ}
    (h : PvLetters c c' g (fun y => -c d y) (fun y => -c' d y) U S) (h0 : 0 ∈ S) (hd : d ∉ S)
    (hg : ∀ i ∈ S, ∀ y ∈ U, g d i y = pvGap c c' (fun y => -c d y) (fun y => -c' d y) i y)
    (hw : PvShape d S w) (hy : y ∈ U) : HasDerivAt (pvWords c d w)
      (mwordVar (fun i j => g i j y) 0 (pvWords c d · y) w) y := by
  have hJ (w : List ℕ) (hw : ∀ i ∈ w, i ∈ S) : HasDerivAt (fun y => mwordInf (w.map (c · y)))
      (mwordVar (fun i j => g i j y) 0 (fun u => mwordInf (u.map (c · y))) w) y := by
    have hs : ∀ i ∈ 0 :: w, i ∈ S := by simpa [h0] using hw
    refine mwordInf_hasDerivAt h.isOpen (fun y _ => h.zero y) (fun i hi => h.pos i (hw i hi))
      (fun i hi => h.deriv i (hs i hi)) (fun i hi => h.cont i (hs i hi))
      (fun i hi j hj => h.gapC i (hs i hi) j (hs j hj)) h.symm (h.self 0) (fun y hy => ?_) hy
    exact (List.pairwise_of_forall_mem_list fun i hi j hj => h.gap i (hs i (by simpa [or_comm]
      using hi)) j (hs j (by simpa [or_comm] using hj)) y hy).isChain
  rcases hw with hw | ⟨v, rfl, hl, hv⟩
  · refine ((hJ w hw).congr_of_eventuallyEq (.of_forall (pvWords_of_mem hd hw))).congr_deriv
      (mwordVar_congr _ 0 fun u hu _ => (pvWords_of_mem hd (fun i hi => hw i (hu.subset hi)) y).symm)
  have hn : ∀ᶠ z in 𝓝 y, c d z < 0 := by
    filter_upwards [h.isOpen.mem_nhds hy] with z hz using neg_pos.1 (h.pole z hz)
  have hy0 := hn.self_of_nhds
  have e (v : List ℕ) : pvWords c d (d :: v) =ᶠ[𝓝 y] fun z => mwordInfPV (c d z) (v.map (c · z)) -
      π ^ 2 / 2 * pvCorr (-c d z) (v.map (c · z)) := by
    filter_upwards [hn] with z hz; simp [pvWords, hz]
  have e' (v : List ℕ) := (e v).self_of_nhds
  match v, hl, hv with
  | [], _, _ =>
    have h1 := h.pv_nil hy
    simp only [neg_neg] at h1
    refine (h1.congr_of_eventuallyEq ((e []).trans (.of_forall fun z => by simp [pvCorr]))
      ).congr_deriv ?_
    simp [mwordVar, mwordGapSum, hg 0 h0 y hy, pvWords]
  | [i], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have h1 := (h.pv_one h0 hi hy).sub_const (π ^ 2 / 2)
    simp only [neg_neg] at h1
    refine (h1.congr_of_eventuallyEq ((e [i]).trans (.of_forall fun z => by simp [pvCorr]))
      ).congr_deriv ?_
    simp [mwordVar, mwordGapSum, hg i hi y hy, e', pvCorr, pvWords_of_mem hd (w := [i]) (by simpa)]
  | [i, j], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have hj : j ∈ S := hv j (by simp)
    have h2 : 0 < -c d y + c i y := add_pos_of_pos_of_nonneg (h.pole y hy) (h.nonneg hi hy)
    have h1 := (h.pv_two h0 hi hj hy).sub ((((h.pole' y hy).add (h.deriv i hi y hy)).log
      h2.ne').add (hJ [j] (by simpa)) |>.const_mul (π ^ 2 / 2))
    simp only [neg_neg] at h1
    refine (h1.congr_of_eventuallyEq (e [i, j])).congr_deriv ?_
    simp [mwordVar, mwordGapSum, hg i hi y hy, e', pvCorr, pvGap,
      pvWords_of_mem hd (w := [i, j]) (by simp [hi, hj]), add_comm (-c d y), add_comm (-c' d y)]
    ring

/-- The words match where the letter `d` passes through infinity. -/
theorem PvPole.pvWords_match (h : PvPole c q b d S) (h0 : 0 ∈ S) (hw : PvShape d S w) :
    MwordMatch b (pvWords c d w) := by
  have hd : d ≠ 0 := fun e => h.ne (e ▸ h0)
  rcases hw with hw | ⟨v, rfl, hl, hv⟩
  · have key (σ : ℝ) := mwordInf_reg (o := 0) (e := fun i ε => c i (b + σ * ε)) (k := (c · b))
      (w := w) (fun _ => h.zero _) (h.zero b) (fun i hi => h.letter i (hw i hi))
      fun i hi _ => mword_rate (h.line σ (hw i hi)) (by simp) fun _ _ => rfl
    exact ⟨_, by simpa [pvWords_of_mem h.ne hw] using key 1,
      by simpa [pvWords_of_mem h.ne hw, ← sub_eq_add_neg] using key (-1)⟩
  have hL := h.left_reg (w := d :: v) (by simpa using fun i hi => .inr (hv i hi)) hd
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), pvWords c d (d :: v) (b + ε) = mwordInfPV (c d (b + ε))
      (v.map (c · (b + ε))) - π ^ 2 / 2 * pvCorr (-c d (b + ε)) (v.map (c · (b + ε))) := by
    filter_upwards [h.right_ev h0] with ε hε
    simp [pvWords, neg_pos.1 hε.1]
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      pvWords c d (d :: v) (b - ε) = mwordInf ((d :: v).map (c · (b - ε))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((h.lineq
      (-1)).continuousAt.eventually_const_lt (h.pos.trans_eq (by simp)))] with ε (hε : 0 < ε) h1
    refine ite_eq_right fun h2 => h2.2.not_ge ?_
    rw [h.pole, sub_sub_cancel]
    exact div_nonneg (by simpa [← sub_eq_add_neg] using h1.le) hε.le
  refine ⟨_, ?_, hL.congr (e2.mono fun _ h => h.symm)⟩
  refine MwordReg.congr ?_ (e1.mono fun _ h => h.symm)
  match v, hl, hv with
  | [], _, _ =>
    refine ((h.right_nil h0).congr (.of_forall fun ε => ?_)).cast ?_ <;> simp [pvCorr, mwordConv]
  | [i], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have hid : i ≠ d := fun e => h.ne (e ▸ hi)
    refine ((h.right_one hi h0).congr (.of_forall fun ε => ?_)).cast ?_
    · simp [pvCorr]
    · simp [mwordConv, hid]; ring
  | [i, j], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have hj : j ∈ S := hv j (by simp)
    have hid : i ≠ d := fun e => h.ne (e ▸ hi)
    have hjd : j ≠ d := fun e => h.ne (e ▸ hj)
    refine ((h.right_two hi hj h0).congr (.of_forall fun ε => ?_)).cast ?_
    · simp [pvCorr]
    · simp [mwordConv, hid, hjd]; ring

end QED.Polylog
