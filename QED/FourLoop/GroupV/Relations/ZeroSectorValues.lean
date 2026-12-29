/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles

/-!
# Zero Sector Values

Why an integral with a checked label in a zero sector vanishes.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
namespace QED.FourLoop.GroupV.Relations

/-- An integral with a checked zero-sector label has value zero. -/
theorem zero_val' {κ : ℕ} (h : zeroLab κ = true) {d : ℝ} (hd : Irr d) (h0 : 0 < d) :
    val d κ = 0 := by
  unfold zeroLab at h
  split at h
  next hk =>
    let k : Fin 17 := ⟨κ / 16 ^ 14, hk⟩
    have hK : (prob.sec k).K = 14 := sec_K k
    have hN : (probShell.sec k).N = 11 := sec_N k
    rw [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hOff, z, hz, hzOff⟩ := h
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hOff hzOff
    rw [val, Prob.packVal_eq hK (show κ / 16 ^ 14 = (k : ℕ) from rfl),
      val_one d 0 k _ k.isLt]
    have hS := shell k
    refine Prob.val_zero hS.shell hS.base (zerosOk_shell k) hd h0 le_rfl hz ?_ ?_
    · intro b hb
      rw [mem_range_lines, not_lt] at hb
      have hb14 : (b : ℕ) < 14 := b.isLt.trans_eq hK
      have hbn : 11 ≤ (b : ℕ) := hN ▸ hb
      have he := (hOff b hb14).resolve_left (Nat.not_lt.mpr hbn)
      change (dgt κ b : ℤ) - 6 ≤ 0
      omega
    · intro i hi
      have hi11 : (i : ℕ) < 11 := i.isLt.trans_eq hN
      have he := (hzOff i hi11).resolve_left (by rw [hi]; decide)
      change (dgt κ i : ℤ) - 6 ≤ 0
      omega
  next => contradiction

end QED.FourLoop.GroupV.Relations
