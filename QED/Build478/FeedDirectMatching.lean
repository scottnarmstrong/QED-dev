/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedDirectJoint
public import QED.FourLoop.GroupV.Rows.JointColumns

/-! # The exact joint equations on the checked columns -/

open Finset Polynomial QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.MatchingEnds

open QED.FourLoop.GroupV.Rows

open QED.FourLoop.GroupV.LegsGraded.Feed478

/-- The Taylor digits of the finite part follow from the finite test on the singular terms. -/
theorem readDirectParts {n K : ℕ} {r : DirectEndRow n}
    (L : DirectEndTerms r K) {p : QED.FourLoop.Passage.Leg.ITree (List ℤ)}
    (h : partsTest L.T L.Q L.d K r.N (Leg.heads (r.blocks)) p = true)
    {j : ℕ} (hj : j < r.N) :
    HasTaylor (K + 1)
      (C ((L.n' : ℚ) * (L.Q : ℚ) ^ (K + L.d + 1)) * L.finitePart j) (p.get j) := by
  have hq : (L.n' : ℚ) * (L.Q : ℚ) ^ (K + L.d + 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast L.hn.ne') (pow_ne_zero _ (by exact_mod_cast L.hQ.ne'))
  exact partsTest_sound h hq hj

/-- The recorded endpoint data agree with the checked singular terms. -/
structure DirectBinding {n K : ℕ} {r : DirectEndRow n}
    (L : DirectEndTerms r K) (N Q d den : ℕ) (T : Leg.Tab)
    (H : List Packed.Head) : Prop where
  dim : r.N = N
  scale : L.Q = Q
  power : L.d = d
  den_eq : L.n' = den
  table : L.T = T
  heads : Leg.heads (r.blocks) = H

/-- The test of the recorded heads gives the Taylor coefficients of the bound row. -/
theorem DirectBinding.read {n K N Q d den : ℕ} {r : DirectEndRow n}
    {L : DirectEndTerms r K} {T : Leg.Tab} {H : List Packed.Head}
    {p : Leg.ITree (List ℤ)} (b : DirectBinding L N Q d den T H)
    (h : partsTest T Q d K N H p = true) {j : ℕ} (hj : j < N) :
    HasTaylor (K + 1) (C ((den : ℚ) * (Q : ℚ) ^ (K + d + 1)) * L.finitePart j) (p.get j) := by
  have ht : partsTest L.T L.Q L.d K r.N (Leg.heads (r.blocks)) p = true := by
    rwa [b.table, b.scale, b.power, b.dim, b.heads]
  have hr := readDirectParts L ht (b.dim ▸ hj)
  rwa [b.den_eq, b.scale, b.power] at hr

/-- Reindex the row sum by the checked size of the stored change of functions. -/
theorem sum_directStored {n N : ℕ} {r : DirectEndRow n} (hN : r.N = N)
    {A : MatrixRows} (hS : ∀ j i, r.S j i = storedMatrix N n A (Fin.cast hN j) i)
    (f : ℕ → ℚ[X]) (i : Fin n) :
    ∑ j : Fin r.N, f j * r.S j i = ∑ j : Fin N, f j * storedMatrix N n A j i := by
  simp only [hS]
  exact (finCongr hN).sum_comp (fun j => f j * storedMatrix N n A j i)

/-- A sparse residual costs at most the sum of the costs of its entries. -/
theorem directSparseError {n : ℕ} [NeZero n] (B : Fin n → ℚ) (hB : ∀ i, 0 ≤ B i)
    (w : List (ℕ × ℕ × List ℤ)) :
    ∑ i : Fin n, |(w.map fun e =>
      if e.1 = i.val then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum| * B i ≤
      (w.map fun e => |(e.2.2.getD 0 0 : ℚ) / e.2.1| * B (Fin.ofNat n e.1)).sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [List.map_cons, List.sum_cons]
    calc _ ≤ ∑ i : Fin n, ((if e.1 = i.val then
            |(e.2.2.getD 0 0 : ℚ) / e.2.1| * B (Fin.ofNat n e.1) else 0) +
          |(w.map fun f => if f.1 = i.val then (f.2.2.getD 0 0 : ℚ) / f.2.1 else 0).sum| *
            B i) := by
          refine sum_le_sum fun i _ => ?_
          refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hB i)).trans ?_
          rw [add_mul]
          refine add_le_add_left (le_of_eq ?_) _
          split_ifs with h
          · rw [h, show Fin.ofNat n i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
          · simp
      _ ≤ _ := by
          rw [sum_add_distrib]
          refine add_le_add ?_ ih
          by_cases he : e.1 < n
          · rw [sum_eq_single_of_mem (⟨e.1, he⟩ : Fin n) (mem_univ _) fun i _ hi =>
              ite_eq_right fun h => hi (Fin.ext h.symm), ite_eq_left rfl]
          · rw [sum_eq_zero fun i _ => ite_eq_right fun h => he (lt_of_eq_of_lt h i.isLt)]
            exact mul_nonneg (abs_nonneg _) (hB _)

/-- A checked adjoint equation with a value residual bounds the jump of the two rows. -/
theorem directJointOfEquation {n K : ℕ} {r r' : DirectEndRow n}
    {G : ℝ → Fin n → ℝ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {δ : ℚ} {B d : Fin n → ℚ} {y : Fin n → ℚ[X]}
    (L : DirectEndTerms r K) (R : DirectEndTerms r' K)
    (eq : ∀ i, ∃ w : ℚ[X], ∑ j : Fin r.N, L.finitePart j * r.S j i -
        ∑ j : Fin r'.N, R.finitePart j * r'.S j i =
      (X - 1) * (derivative (y i * (e i).map (Int.castRingHom ℚ)) +
        ∑ j, y j * (m j i).map (Int.castRingHom ℚ)) -
        (K : ℚ[X]) * (y i * (e i).map (Int.castRingHom ℚ)) +
        (C (d i) * (X - 1) ^ K + (X - 1) ^ (K + 1) * w))
    (err : ∑ i, |d i| * B i ≤ δ) (bound : ∀ i, |G 1 i| ≤ B i)
    (sol : Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G) :
    DirectJoint r r' G δ :=
  (directValueData (e := e) (m := m) (y := y) L R
    (fun i => (eq i).choose_spec) err bound).jointAtOne sol

end QED.FourLoop.GroupV.OtherFive.MatchingEnds

end
