/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointSectors
public import QED.FourLoop.GroupV.EndIdent

/-!
# Checking the expansions of both first and second powers

For each sign the change of loop momenta supplies one packed polynomial
expansion. Testing the degree against the normalization of the path
also protects the square against an accidental factor of two.
-/

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.Ends (Fam)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- A test of the signed expansion. The polynomial expansion of the numerator
is evaluated to its full degree, including coincident terms. -/
def moveTest (extra : List Sec) (s : ℤ) (m : Chg) (κ power : ℕ)
    (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  (signed extra s).chOk ((signed extra s).tab m.k') m &&
  (decide (κ / 16 ^ 14 = m.k) && (Nat.blt m.k' 17 && (decide (m.D = 1) &&
  (decide (digSum 14 (m.num 14 κ) = power) && (Nat.ble power 6 &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble power (dgt κ a)
    else Nat.ble (dgt κ a) 6) && (decide (m.ls = same11) &&
  decide ((((expn m.fs (m.num 14 κ)).filter fun u => decide (u.2 ≠ 0)).map
    fun u => (m.base 14 κ - u.1 / 16, u.1 % 16, u.2)).Perm
      (terms.map fun u => (u.1, u.2.1, (-s) ^ u.2.1 * u.2.2))))))))))

/-- Apply the change of variables at a nonnegative parameter. -/
theorem moveTest_eq {extra : List Sec} {s : ℤ} {m : Chg} {κ power : ℕ}
    {terms : List (ℕ × ℕ × ℤ)} (h : moveTest extra s m κ power terms = true)
    {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hK : ((signed extra s).sec (κ / 16 ^ 14)).K = 14)
    (hF : (signed extra s).Fine d t (κ / 16 ^ 14))
    (hT : ∀ k < 17, (signed extra s).Fine d t k) :
    (signed extra s).packVal 14 d t κ = (terms.map fun u =>
      (u.2.2 : ℂ) * (((-s : ℤ) * t : ℝ) : ℂ) ^ u.2.1 *
        (signed extra s).packVal 14 d t u.1).sum := by
  simp only [moveTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨ok, hk, hhost, hD, hpow, h6, digits, hls, hp⟩ := h
  rw [hk] at hF hK
  have hK' : ((signed extra s).sec m.k').K = 14 := by
    rw [sec_host extra s hhost]
    exact sec_K ⟨_, hhost⟩
  have he := Prob.move_pack (Prob.good rfl ok) hd ht hF (hT _ hhost) hK hK' hk
    (fun a ha hmem => by
      rw [hls, mem_same11] at hmem
      have ha' := digits a ha
      rw [show Nat.blt a 11 = true from Nat.ble_eq_true_of_le hmem, Bool.cond_true] at ha'
      rw [hpow]
      exact Nat.le_of_ble_eq_true ha')
    (fun a ha hmem => by
      rw [hls, mem_same11] at hmem
      have ha' := digits a ha
      rw [show Nat.blt a 11 = false from Bool.eq_false_iff.2 fun h =>
        hmem (Nat.le_of_ble_eq_true h), Bool.cond_false] at ha'
      exact Nat.le_of_ble_eq_true ha') (hpow.le.trans h6)
  rw [hD, Nat.cast_one, one_pow, one_mul] at he
  rw [he, ← sum_filter_ne _ fun u hu => by rw [hu, Int.cast_zero, zero_mul, zero_mul]]
  have H := (hp.map fun u => (u.2.2 : ℂ) * (t : ℂ) ^ u.2.1 *
    (signed extra s).packVal 14 d t u.1).sum_eq
  rw [List.map_map, List.map_map] at H
  refine H.trans (congrArg List.sum (List.map_congr_left fun u _ => ?_))
  simp only [Function.comp_apply]
  push_cast
  ring

/-- All exponents of the same variable may be read using the two signed tests. -/
theorem expansion_of_moves {n : ℕ} {D : Family n} {i : Fin n} {extra : List Sec}
    {k R κ : ℕ} {δ : ℤ} (fam : Fam 4 (hosts ++ extra) k 14 δ R κ)
    {minus plus : Chg}
    (a : moveTest extra (-1) minus κ (D.power i) (D.terms i) = true)
    (b : moveTest extra 1 plus κ (D.power i) (D.terms i) = true) :
    Expansion (D.side i) (signed extra (-1)) 14 κ := by
  intro d z hd h0 hz
  have hf : (signed extra (-1)).Fine d z (κ / 16 ^ 14) := fam.hk.symm ▸ fam.fine d z hd hz
  have hb : Fixed ((signed extra (-1)).sec (κ / 16 ^ 14)) := fam.hk.symm ▸ fam.b
  have hK : ((signed extra (-1)).sec (κ / 16 ^ 14)).K = 14 := fam.hk.symm ▸ fam.hK
  have hh (u) (hu : u ∈ D.terms i) : u.1 / 16 ^ 14 < 17 :=
    (mem_hostLabels.1 (seedTest_sound (List.all_eq_true.1 (D.tests i) u hu)).2).1
  have host :
      Path.sideVal (D.side i) d z = ((D.terms i).map fun u =>
        (u.2.2 : ℂ) * (z : ℂ) ^ u.2.1 * (signed extra (-1)).packVal 14 d z u.1).sum := by
    rw [Path.sideVal, Family.side, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [value_host extra (hh u hu)]
    simp [Path.pv, QED.Algebra.RowCert.Poly.eval]
  rw [host]
  rcases le_or_gt 0 z with h | h
  · have he := moveTest_eq a h0 h hK hf (fun _ hk => fine_host extra hk hd hz)
    simp only [neg_neg, Int.cast_one, one_mul] at he
    exact he.symm
  · have he := moveTest_eq b h0 (neg_nonneg.2 h.le) hK (fine_flip hb hf)
      (fun _ hk => fine_flip (fixed_host extra hk) (fine_host extra hk hd hz))
    rw [value_flip hb rfl, he]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [value_flip (fixed_host extra (hh u hu)) rfl]
    simp

end QED.FourLoop.GroupV.OtherFive
