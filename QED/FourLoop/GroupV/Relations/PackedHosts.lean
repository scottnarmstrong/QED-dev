/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeForms
public import QED.FourLoop.GroupV.Relations.ChangeInverse

/-!
# Packed Hosts

Decoding data for the host sectors and recovering line equalities from packed checks.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The base for packing 800-bit words. -/
abbrev WordBase : ℕ := 2 ^ 800

/-- The packed polynomial at a position in the host's polynomial data. -/
def qDigit (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 736
  | 1 => 2 ^ 768
  | b + 2 => qOf ((prob.sec k).var b)

private theorem qDigit_lt (k i : ℕ) : qDigit k i < WordBase := by
  rcases i with _ | _ | i
  · change (2 : ℕ) ^ 736 < 2 ^ 800
    decide +kernel
  · change (2 : ℕ) ^ 768 < 2 ^ 800
    decide +kernel
  · exact qOf_lt _

private theorem hd_q (k : ℕ) : (hdOf k).q = pack WordBase (fun i : Fin 16 => qDigit k i) := by
  unfold hdOf
  change 2 ^ 736 + 2 ^ 768 * 2 ^ 800 +
    ((List.range 14).map fun b => qOf ((prob.sec k).var b) * 2 ^ (800 * (b + 2))).sum = _
  rw [sum_range_eq_fin]
  unfold pack
  conv_rhs =>
    rw [Fin.sum_univ_succ]
    arg 2
    rw [Fin.sum_univ_succ]
  have hpow (i : ℕ) : (2 : ℕ) ^ (800 * i) = WordBase ^ i := pow_mul _ _ _
  have hc (i : ℕ) : qDigit k (i + 1 + 1) = qOf ((prob.sec k).var i) := rfl
  simp only [hpow, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, mul_one, Nat.zero_add, hc,
    show qDigit k 0 = 2 ^ 736 from rfl, show qDigit k 1 = 2 ^ 768 from rfl, add_assoc,
    Nat.reduceAdd]

/-- Reads the packed polynomial of a valid host index. -/
theorem at8_q (k i : ℕ) (hi : i < 16) : at8 (hdOf k).q i = qDigit k i := by
  rw [at8_digit, hd_q]
  exact pack_digit (by positivity : 0 < WordBase) _ (fun j => qDigit_lt k j) ⟨i, hi⟩

private theorem hd_p (k : ℕ) :
    (hdOf k).p = pack WordBase (fun i : Fin 14 => packF ((prob.sec k).var i).u) := by
  change ((List.range 14).map (fun b => packF ((prob.sec k).var b).u * 2 ^ (800 * b))).sum = _
  rw [sum_range_eq_fin]
  simp only [pack, WordBase, pow_mul]

/-- Reads the packed first form of a valid host variable. -/
theorem at8_p (k b : ℕ) (hb : b < 14) :
    at8 (hdOf k).p b = packF ((prob.sec k).var b).u := by
  rw [at8_digit, hd_p]
  exact pack_digit (by positivity : 0 < WordBase) _ (fun j => packF_lt _) ⟨b, hb⟩

/-- The byte indicating whether a host variable is a line. -/
def hostLine (k b : ℕ) : ℕ :=
  if b < (prob.sec k).N ∧ ((prob.sec k).var b).isLine 4 = true then 1 else 0

private theorem hostLine_le (k b : ℕ) : hostLine k b ≤ 1 := by
  unfold hostLine
  split <;> decide

private theorem hd_l (k : ℕ) : (hdOf k).l = pack 256 (fun j : Fin 14 => hostLine k j) := by
  change ((List.range 14).map fun b =>
    if b < (prob.sec k).N ∧ ((prob.sec k).var b).isLine 4 = true then 256 ^ b else 0).sum = _
  rw [sum_range_eq_fin]
  simp [pack, hostLine, ite_mul]

/-- Identifies the line flag of a host variable. -/
theorem hostLine_spec (k b : ℕ) (hb : b < 14) :
    lineBit (hdOf k).l b = 1 ↔
      b < (prob.sec k).N ∧ ((prob.sec k).var b).isLine 4 = true := by
  have hd := pack_digit (by decide : 0 < 256) (fun j : Fin 14 => hostLine k j)
    (fun j => (hostLine_le k j).trans_lt (by decide)) (⟨b, hb⟩ : Fin 14)
  have hh := congrArg (· % 2) hd
  have ht : 2 ∣ (256 : ℕ) := by decide
  rw [Nat.mod_mod_of_dvd _ ht, Nat.mod_eq_of_lt ((hostLine_le ..).trans_lt (by decide))] at hh
  rw [lineBit, hd_l, hh]
  simp [hostLine]

/-- The host table satisfies the coefficient bounds used in the change proofs. -/
theorem host_bounds : ∀ (k : Fin 17) (a : Fin 14),
    let w := (prob.sec k).var a
    |w.a| ≤ 1 ∧ |w.b| ≤ 1 ∧
      ∀ i : Fin 5, |w.u.getD i 0| ≤ 2 ∧ |w.v.getD i 0| ≤ 2 := by decide +kernel

private theorem host_numerator : ∀ (k : Fin 17) (a : Fin 14), 11 ≤ a.val →
    ∃ i : Fin 5, ((prob.sec k).var a).u.getD i 0 ≠ 0 ∧
      ((prob.sec k).var a).v.getD i 0 = 0 := by decide +kernel

/-- The coefficients of the polynomial of a host variable are at most `8` in absolute value. -/
theorem host_coeff_bound {k a : ℕ} (hk : k < 17) (ha : a < 14) (l : Fin 25) :
    |varCoeff ((prob.sec k).var a) l| ≤ 8 := by
  obtain ⟨h₁, h₂, huv⟩ := host_bounds ⟨k, hk⟩ ⟨a, ha⟩
  exact quad_bound (M := 2) (by decide) (fun i => (huv i).1) (fun i => (huv i).2)
    (h₁.trans (by decide)) (h₂.trans (by decide)) (by decide) l

/-- After a change of variables with a matrix that passes `rowsOk`, the coefficients of a host
variable are at most `3276800` in absolute value. -/
theorem host_pull_bound {x : List ℕ} (hx : rowsOk x = true) {k a : ℕ}
    (hk : k < 17) (ha : a < 14) (l : Fin 25) :
    |pullCoeff x ((prob.sec k).var a) l| ≤ 3276800 := by
  obtain ⟨h₁, h₂, huv⟩ := host_bounds ⟨k, hk⟩ ⟨a, ha⟩
  have hl := (rows_spec hx).1
  exact quad_bound (M := 1280) (by decide)
    (fun i => pull_bound hl (by decide : (0 : ℤ) ≤ 2) (fun j => (huv j).1) i)
    (fun i => pull_bound hl (by decide : (0 : ℤ) ≤ 2) (fun j => (huv j).2) i)
    (h₁.trans (by decide)) (h₂.trans (by decide)) (by decide) l

/-- If a checked substitution yields a line, the original variable is within the line range. -/
theorem pull_eq_line {x y : List ℕ} (hx : rowsOk x = true) (hy : rowsOk y = true)
    (hinv : invOk x y = true) {k a : ℕ} (hk : k < 17) (ha : a < 14) (v : Var)
    (hv : v.isLine 4 = true) (h : pullCoeff x ((prob.sec k).var a) = varCoeff v) :
    a < (prob.sec k).N := by
  rw [sec_lines hk]
  by_contra! hnum
  obtain ⟨i, hiu, hiv⟩ := host_numerator ⟨k, hk⟩ ⟨a, ha⟩ hnum
  let u := (prob.sec k).var a
  have hline := hv
  simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    at hline
  obtain ⟨huv, _, _, j, hj, hjnz⟩ := hline
  let j₀ : Fin 5 := ⟨j, by omega⟩
  let U (r : Fin 5) := pullX 4 (matX x) u.u r
  let V (r : Fin 5) := pullX 4 (matX x) u.v r
  let W (r : Fin 5) := v.u.getD r 0
  have he (r s : Fin 5) : mixed U V r s = 2 * W r * W s := by
    let l : Fin 25 := ⟨eL r + eL s, (big_lanes r s).trans (by decide)⟩
    have hh := congrFun h l
    change quadAt U V u.a u.b (eL r + eL s) =
      quadAt (fun z => v.u.getD z 0) (fun z => v.v.getD z 0) v.a v.b (eL r + eL s) at hh
    rw [← huv] at hh
    rw [← quad_hit U V u.a u.b r s, hh, quad_hit]
    unfold mixed W
    ring
  have hprod (r : Fin 5) : U r * V r = W r ^ 2 := by
    have hh := he r r
    unfold mixed at hh
    nlinarith
  have hcross (r : Fin 5) : U r * V j₀ = V r * U j₀ := by
    have hh := he r j₀
    unfold mixed at hh
    have heq : (U r * V j₀ - V r * U j₀) ^ 2 = 0 := by
      calc
        _ = (U r * V j₀ + V r * U j₀) ^ 2 - 4 * (U r * V r) * (U j₀ * V j₀) := by ring
        _ = 0 := by rw [hh, hprod, hprod]; ring
    rw [pow_two, mul_eq_zero, or_self] at heq
    have hz : U r * V j₀ - V r * U j₀ = 0 := heq
    exact sub_eq_zero.mp hz
  have hu := pull_cancel hx hy hinv u.u i
  have hv' := pull_cancel hx hy hinv u.v i
  change ∑ r : Fin 5, U r * ent (matX y) r i = _ at hu
  change ∑ r : Fin 5, V r * ent (matX y) r i = _ at hv'
  have hmul : u.u.getD i 0 * V j₀ = u.v.getD i 0 * U j₀ := by
    rw [← hu, ← hv', Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_right_comm (U r), hcross, mul_right_comm (V r)]
  change u.u.getD i 0 ≠ 0 at hiu
  change u.v.getD i 0 = 0 at hiv
  rw [hiv, zero_mul] at hmul
  have hz := (mul_eq_zero.1 hmul).resolve_left hiu
  have hp := hprod j₀
  rw [hz, mul_zero] at hp
  have hwz := hp.symm
  rw [pow_two, mul_eq_zero, or_self] at hwz
  exact hjnz hwz

end QED.FourLoop.GroupV.Relations.ChangeProof
