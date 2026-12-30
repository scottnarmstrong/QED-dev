/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsRetained

/-! # Join the certified polynomial steps to all physical Euler derivatives -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage
open QED.FourLoop.Ends (theta)

noncomputable section

/-- Indices, shifts and precision of a derivative step. -/
structure StepData where
  row : ℕ
  next : ℕ
  s : ℕ
  d : ℕ
  sh : ℕ
  K : ℕ
  deriving Inhabited

/-- The physical function, order, Laurent shift and precision of one row. -/
structure RowTag where
  index : ℕ
  order : ℕ
  shift : ℕ
  precision : ℕ
  deriving Inhabited

/-- The relation of a positive-order row to its selected step and preceding row. -/
abbrev ValidLink (p count : ℕ) (steps : List StepData) (tags : ℕ → RowTag)
    (parent : ℕ → ℕ) (a : ℕ) : Prop :=
  let st := steps.getD (parent a) default
  let old := tags st.row
  let new := tags a
  parent a < steps.length ∧ st.row < count ∧ st.next = a ∧
    old.index = new.index ∧ old.order + 1 = new.order ∧ old.shift = st.s ∧
    new.shift + st.sh = st.s + st.d ∧ st.K = st.s + st.d + new.precision ∧
    st.d ≤ p ∧ new.precision + p ≤ old.precision

/-- Check physical indices and the links of every nonzero-order row. -/
def joinRange (n p count : ℕ) (steps : List StepData) (tags : ℕ → RowTag)
    (parent : ℕ → ℕ) (a len : ℕ) : Bool :=
  (List.range' a len).all fun j => decide ((tags j).index < n ∧
    ((tags j).order = 0 ∨ ValidLink p count steps tags parent j))

/-- Adjacent ranges of row-tag checks combine into their union. -/
theorem joinRange_append {n p count : ℕ} {steps : List StepData} {tags : ℕ → RowTag}
    {parent : ℕ → ℕ} {a l m : ℕ}
    (h : joinRange n p count steps tags parent a l = true)
    (h' : joinRange n p count steps tags parent (a+l) m = true) :
    joinRange n p count steps tags parent a (l+m) = true := by
  unfold joinRange at *
  rw [← List.range'_append_1, List.all_append, h, h']
  rfl

/-- The two congruences for all the recorded steps give all the physical Euler rows,
provided the bases and the row-tag links are certified. -/
theorem join_derivatives {N n count p : ℕ} [NeZero n]
    {G : ℝ → Fin n → ℝ} {H : ℝ → Fin N → ℝ}
    {lookup : ℕ → Col} {v : ℕ → ℕ} {P Q : ℕ → ℕ → FracPoly}
    {steps : List StepData} {tags : ℕ → RowTag} {parent : ℕ → ℕ}
    (hG : AnalyticOnNhd ℝ G (Set.Ioi 0))
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hsys : ∀ t, 0 < t → ∀ j : Fin N, (E lookup j).eval t * deriv (fun x => H x j) t =
      ∑ l : Fin N, (m lookup j l).eval t * H t l)
    (htest : ∀ j : Fin N, leadTest p (v j) ((lookup j).e.getD 0 []) = true)
    (hlinks : joinRange n p count steps tags parent 0 count = true)
    (hbases : ∀ a : Fin count, (tags a).order = 0 →
      Rep H (fun t => G t (Fin.ofNat n (tags a).index)) (tags a).shift
        ((tags a).shift+(tags a).precision) (fun j => (P a j).poly))
    (hquotients : ∀ (b : ℕ) (hb : b < steps.length) (j : Fin N),
      X^(steps[b].K+v j) ∣ E lookup j * (Q b j).poly - X^(steps[b].d+1) * (P steps[b].row j).poly)
    (hrows : ∀ (b : ℕ) (hb : b < steps.length) (l : Fin N),
      X^steps[b].K ∣ X^steps[b].d * (X * derivative (P steps[b].row l).poly -
        C (steps[b].s : ℝ) * (P steps[b].row l).poly) + ∑ j : Fin N, (Q b j).poly * m lookup j l -
        X^steps[b].sh * (P steps[b].next l).poly) :
    ∀ a : Fin count, Rep H (theta^[(tags a).order] (fun t => G t (Fin.ofNat n (tags a).index)))
      (tags a).shift ((tags a).shift+(tags a).precision) (fun j => (P a j).poly) := by
  have get (a : Fin count) := of_decide_eq_true
    (List.all_eq_true.mp hlinks a.val (by simp [← List.range_eq_range']))
  have key (k : ℕ) : ∀ a : Fin count, (tags a).order = k →
      Rep H (theta^[k] (fun t => G t (Fin.ofNat n (tags a).index)))
        (tags a).shift ((tags a).shift+(tags a).precision) (fun j => (P a j).poly) := by
    induction k with
    | zero =>
      intro a ha
      exact hbases a ha
    | succ k ih =>
      intro a ha
      have hv := (get a).2.resolve_left (by omega)
      let b := parent a
      change ValidLink p count steps tags parent a at hv
      dsimp only [ValidLink] at hv
      obtain ⟨hb, hold, hn, hi, ho, hs, hsh, hK, hd, hM⟩ := hv
      -- Replace the default lookup by the actual checked index.
      have hget : steps.getD (parent a) default = steps[parent a] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      rw [hget] at hold hn hi ho hs hsh hK hd hM
      let old : Fin count := ⟨steps[b].row, hold⟩
      have ho' : (tags old).order = k := by
        change (tags steps[b].row).order = k
        exact Nat.succ.inj (ho.trans ha)
      have hprev := ih old ho'
      have hi' : (tags old).index = (tags a).index := hi
      rw [hi'] at hprev
      have hshift : (tags old).shift = steps[b].s := hs
      have hqNew (j : Fin N) : X^((tags old).shift+steps[b].d+(tags a).precision+v j) ∣
          E lookup j * (Q b j).poly - X^(steps[b].d+1) * (P old j).poly := by
        rw [hshift, ← hK]
        exact hquotients b hb j
      have hrowNew (l : Fin N) : X^((tags old).shift+steps[b].d+(tags a).precision) ∣
          X^steps[b].d * (X * derivative (P old l).poly -
            C ((tags old).shift : ℝ) * (P old l).poly) +
          ∑ j : Fin N, (Q b j).poly * m lookup j l - X^steps[b].sh * (P a l).poly := by
        rw [hshift, ← hK]
        have hh := hrows b hb l
        rw [hn] at hh
        exact hh
      rw [Function.iterate_succ_apply']
      refine shifted_step hprev hH (fun t ht => ?_) (system_sound htest hsys)
        (fun j => (leadTest_sound (htest j)).2.2) (fun j => (leadTest_sound (htest j)).2.1)
        (fun j => (leadTest_sound (htest j)).1) hd ?_ hM hqNew hrowNew
      · exact (analyticOn_theta_iterate
          (fun t ht => analyticAt_pi_iff.mp (hG t ht) _) k t ht).differentiableAt
      · rw [hshift]
        exact hsh
  exact fun a => key (tags a).order a rfl

end

end QED.FourLoop.GroupV.CutRows
