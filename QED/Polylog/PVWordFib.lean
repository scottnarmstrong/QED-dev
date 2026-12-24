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
    (hw : PvShape d S w) (hg : d ∈ w → ∀ i ∈ S, ∀ y ∈ U,
      g d i y = pvGap c c' (fun y => -c d y) (fun y => -c' d y) i y) (hy : y ∈ U) :
      HasDerivAt (pvWords c d w)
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
      (mwordVar_congr _ 0 fun u hu _ => (pvWords_of_mem hd (hw · <| hu.subset ·) y).symm)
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
    simp [mwordVar, mwordGapSum, hg (by simp) 0 h0 y hy, pvWords]
  | [i], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have h1 := (h.pv_one h0 hi hy).sub_const (π ^ 2 / 2)
    simp only [neg_neg] at h1
    refine (h1.congr_of_eventuallyEq ((e [i]).trans (.of_forall fun z => by simp [pvCorr]))
      ).congr_deriv ?_
    simp [mwordVar, mwordGapSum, hg (by simp) i hi y hy, e', pvCorr,
      pvWords_of_mem hd (w := [i]) (by simpa)]
  | [i, j], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have hj : j ∈ S := hv j (by simp)
    have h2 : 0 < -c d y + c i y := add_pos_of_pos_of_nonneg (h.pole y hy) (h.nonneg hi hy)
    have h1 := (h.pv_two h0 hi hj hy).sub ((((h.pole' y hy).add (h.deriv i hi y hy)).log
      h2.ne').add (hJ [j] (by simpa)) |>.const_mul (π ^ 2 / 2))
    simp only [neg_neg] at h1
    refine (h1.congr_of_eventuallyEq (e [i, j])).congr_deriv ?_
    simp [mwordVar, mwordGapSum, hg (by simp) i hi y hy, e', pvCorr, pvGap,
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

/-- Words of the table `T` with the letter `d` at most in front of at most two letters. -/
def PvOk (T : MwordTable) (d : ℕ) (w : List ℕ) : Prop := (∀ i ∈ w, i < T.lead.length) ∧
  okWord T (w ++ [0]) = true ∧ d ∉ w.tail ∧ (d ∈ w → w.length ≤ 3)

theorem PvOk.sublist {T : MwordTable} {u : List ℕ} (hw : PvOk T d w) (hu : u.Sublist w) :
    PvOk T d u := ⟨fun i hi => hw.1 i (hu.subset hi),
  MwordFamily.okWord_iff.2 ((MwordFamily.okWord_iff.1 hw.2.1).sublist (hu.append_right [0])),
  fun hi => hw.2.2.1 (hu.tail.subset hi), fun hi => hu.length_le.trans (hw.2.2.2 (hu.subset hi))⟩

theorem PvOk.shape {T : MwordTable} (hw : PvOk T d w) : PvShape d (0 :: w.filter (· ≠ d)) w := by
  match w, hw with
  | [], _ => exact .inl (by simp)
  | a :: v, hw =>
    have hv : ∀ i ∈ v, i ≠ d := fun i hi e => hw.2.2.1 (e ▸ hi)
    by_cases e : a = d
    · exact .inr ⟨v, e ▸ rfl, Nat.le_of_lt_succ (hw.2.2.2 (by simp [e])),
        by simp +contextual [hv]⟩
    · exact .inl (by simp +contextual [e, hv])

theorem PvOk.mem {T : MwordTable} (hw : PvOk T d w) (hd0 : 0 < d) (hdT : d < T.lead.length)
    (i : ℕ) (hi : i ∈ 0 :: w.filter (· ≠ d)) : i ∈ w ++ [0] ∧ i ≠ d ∧ i < T.lead.length := by
  rcases List.mem_cons.1 hi with rfl | hi
  · exact ⟨by simp, hd0.ne, hd0.trans hdT⟩
  · have := List.mem_filter.1 hi
    exact ⟨by simp [this.1], by simpa using this.2, hw.1 i this.1⟩

/-- Total differential of `pvWords` on an open set where the letter `d` has a constant sign. -/
theorem PvOk.hasDerivAt {T : MwordTable} {K : ℕ → ℝ → ℝ} {U : Set ℝ} (hw : PvOk T d w) (hd0 : 0 < d)
    (hdT : d < T.lead.length) (hU : IsOpen U) (h0 : ∀ y, c 0 y = 0) (h0' : ∀ y, c' 0 y = 0)
    (hn : (∀ y ∈ U, 0 < c d y) ∨ ∀ y ∈ U, c d y < 0)
    (hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y ∈ U, 0 < c i y)
    (hd : ∀ i < T.lead.length, ∀ y ∈ U, HasDerivAt (c i) (c' i y) y)
    (hc : ∀ i < T.lead.length, ContinuousOn (c' i) U) (hK : ∀ k, ContinuousOn (K k) U)
    (hg : ∀ y ∈ U, ∀ p ∈ T.gaps, (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) (hy : y ∈ U) : HasDerivAt (pvWords c d w)
      (mwordVar (fun i j => MwordFamily.gapValue T K i j y) 0 (pvWords c d · y) w) y := by
  have hp := MwordFamily.okWord_iff.1 hw.2.1
  have hC (i j : ℕ) : ContinuousOn (MwordFamily.gapValue T K i j) U :=
    continuousOn_list_sum _ fun k _ => continuousOn_const.mul (hK k.1)
  rcases hn with hn | hn
  · have hl : ∀ i ∈ 0 :: w, i < T.lead.length := by simpa [hd0.trans hdT] using hw.1
    have e (u : List ℕ) (y : ℝ) (hy : y ∈ U) : pvWords c d u y = mwordInf (u.map (c · y)) :=
      ite_eq_right fun h => h.2.not_gt (hn y hy)
    exact ((mwordInf_hasDerivAt hU (fun y _ => h0 y) (fun i hi h y hy => if e : i = d then
      e ▸ hn y hy else hpos i (Nat.pos_of_ne_zero h) (hw.1 i hi) e y hy)
      (fun i hi => hd i (hl i hi)) (fun i hi => hc i (hl i hi)) (fun i _ j _ => hC i j)
      MwordFamily.gapValue_symm (MwordFamily.gapValue_self 0) (fun y hy =>
        (hp.imp (MwordFamily.gapValue_mul_of (hg y hy) ·)).isChain) hy).congr_of_eventuallyEq
      (mem_of_superset (hU.mem_nhds hy) (e w))).congr_deriv
      (mwordVar_congr _ 0 fun u _ _ => (e u y hy).symm)
  have hi := hw.mem hd0 hdT
  have gap (y) (hy : y ∈ U) :=
    (hp.imp (MwordFamily.gapValue_mul_of (hg y hy) ·)).forall_of_forall_of_flip
      (fun i _ => by simp) (hp.imp fun e => by
        have := MwordFamily.gapValue_mul_of (hg y hy) e
        rw [flip, MwordFamily.gapValue_symm]; linarith)
  refine PvLetters.pvWords_hasDerivAt ⟨hU, fun y hy => neg_pos.2 (hn y hy), fun y hy =>
    (hd d hdT y hy).neg, (hc d hdT).neg, h0, h0', fun i h h0 => hpos i (Nat.pos_of_ne_zero h0)
      (hi i h).2.2 (hi i h).2.1, fun i h => hd i (hi i h).2.2, fun i h => hc i (hi i h).2.2,
    MwordFamily.gapValue_symm, MwordFamily.gapValue_self, fun i _ j _ => hC i j,
    fun i h j h' y hy => gap y hy (hi i h).1 (hi j h').1⟩
    (by simp) (fun h => (hi d h).2.1 rfl) hw.shape (fun hdw i h y hy => ?_) hy
  have h2 := gap y hy (hi i h).1 (List.mem_append_left _ hdw)
  have h3 : 0 ≤ c i y := i.eq_zero_or_pos.elim (fun e => (e ▸ h0 y).ge) fun h0 =>
    (hpos i h0 (hi i h).2.2 (hi i h).2.1 y hy).le
  rw [MwordFamily.gapValue_symm, pvGap, eq_div_iff (by linarith [hn y hy])]
  linarith

/-- **Principal values are the glued fibration** where the letter `d = q / (b - y)` is negative. -/
theorem pvWords_fib {T : MwordTable} {B s : ℝ} {R Λ : ℕ → ℝ} (hb : 0 < b) (hR0 : R 0 = 0)
    (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true)
    (h₀ : MwordFamily T b s c c' (fun k y => (y + R k)⁻¹) Λ) (hq : ∀ y, c d y = q y / (b - y))
    (hqd : DifferentiableAt ℝ q b) (hq0 : ∀ y ∈ Ico b B, 0 < q y) (hd0 : 0 < d)
    (hdT : d < T.lead.length)
    (hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y ∈ Ico b B, 0 < c i y)
    (hd : ∀ i < T.lead.length, ∀ y ∈ Ico b B, (i = d → y ≠ b) →
      HasDerivAt (c i) (c' i y) y) (hc : ∀ i, i < T.lead.length → ContinuousOn (c' i) (Ioo b B))
    (hg : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B, (p.2.2.map fun k => (k.2 : ℝ) * (y + R k.1)⁻¹).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) (hw : PvOk T d w) (hy : y ∈ Ioo b B) :
    pvWords c d w y = (fib T w.length w).value s Λ fun w => mwordGlue b mword (w.map R) y := by
  obtain ⟨h, h1⟩ := mwordBehind_glue hb hR0 hR hT h₀ hg
  have hl : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo 0 b := Ioo_mem_nhdsLT hb
  have hn (y : ℝ) (hy : y ∈ Ioo b B) : 0 < -c d y :=
    neg_pos.2 (hq y ▸ div_neg_of_pos_of_neg (hq0 y ⟨hy.1.le, hy.2⟩) (sub_neg.2 hy.1))
  refine h.fib_eq_of h₀ hb hT (hl.mono fun y hy => (h1 y hy).1) (H := pvWords c d) (P := PvOk T d)
    (fun w hw => ⟨hw.1, fun u hu => hw.sublist hu⟩) (fun y _ => by simp [pvWords])
    (fun w hw => ?_) (fun w hw y hy => ?_) _
    (fun m _ w h2 hw => hl.mono fun y hy => (ite_eq_right fun h => h.2.not_gt
      (h₀.pos d hd0 hdT y hy)).trans ((h1 y hy).2 m w h2 hw.1 hw.2.1)) w le_rfl hw y hy
  · have hi := hw.mem hd0 hdT
    have hb : b ∈ Ico b B := ⟨le_rfl, hy.1.trans hy.2⟩
    exact PvPole.pvWords_match ⟨h₀.zero, hq, hqd, hq0 b hb, fun i h h0 => hpos i (Nat.pos_of_ne_zero
      h0) (hi i h).2.2 (hi i h).2.1 b hb, fun i h => (hd i (hi i h).2.2 b hb fun e =>
        absurd e (hi i h).2.1).differentiableAt, fun h => (hi d h).2.1 rfl⟩ (by simp) hw.shape
  · exact hw.hasDerivAt hd0 hdT isOpen_Ioo h₀.zero h₀.zero' (.inr fun y hy => neg_pos.1 (hn y hy))
      (fun i h h' e y hy => hpos i h h' e y ⟨hy.1.le, hy.2⟩) (fun i h y hy => hd i h y
        ⟨hy.1.le, hy.2⟩ fun _ => hy.1.ne') hc h.ker (fun y hy p hp => hg p hp y hy) hy

end QED.Polylog
