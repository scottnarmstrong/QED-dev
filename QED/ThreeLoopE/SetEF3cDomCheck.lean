/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomClass
public import QED.ThreeLoopE.SetEF3cDomMaj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponent check in one region

`ovChoices co e` writes a monomial `e` in the nine letters as monomials in the twelve block
coordinates (in units of `1 / 12`); there are several, because the letters are sums of two terms.

`ovChkS G T P` checks that every vector of `P` satisfies the linear conditions of the shifted form
after multiplication by one of the gate combinations in `T`. `ovChkD` does the same for the direct
form; an entry of the table also gives the power of `exp (-W y²)` which is used, and the power of
the last block in the volume of the outer pair. The results `ovChkS_sound` and `ovChkD_sound` bound
the monomials of `P` by finitely many integrable majorants.
-/

public section

namespace QED.ThreeLoopE.SetEOv

/-! ### Letters and block coordinates -/

/-- The vector of the letter `a`, times `m`. -/
@[expose] def ovChA (co : ℕ) (m : ℤ) : List ℤ :=
  match co with
  | 0 => [0, 0, 0, 0, 0, m]
  | _ => [0, m]

/-- The vectors of the two terms of the letter `b`, times `m`. -/
@[expose] def ovChB (co : ℕ) (b : Bool) (m : ℤ) : List ℤ :=
  match co with
  | 1 => bif b then [0, m] else [0, 0, 0, 0, m]
  | 2 => bif b then [0, m] else [0, 0, 0, 0, m]
  | _ => bif b then [0, 0, m] else [0, 0, 0, m]

/-- The vectors of the two terms of the letter `c`, times `m`. -/
@[expose] def ovChC (co : ℕ) (b : Bool) (m : ℤ) : List ℤ :=
  match co with
  | 0 => bif b then [0, 0, 0, m] else [0, 0, 0, 0, m]
  | 1 => bif b then [0, 0, 0, m] else [0, 0, 0, 0, m]
  | _ => bif b then [0, m] else [0, 0, m]

/-- The vectors of the two terms of the coupling, times `m`. -/
@[expose] def ovChG (b : Bool) (m : ℤ) : List ℤ :=
  bif b then [m, 0, m, 0, m, 0, Int.neg m] else [m, m, 0, m, 0, 0, Int.neg m]

/-- One choice of the terms of the letters `b`, `c` and of the coupling. -/
@[expose] def ovChoice (co : ℕ) (b c g : Bool) (e : List ℤ) : List ℤ :=
  ovAdd [Int.neg (Int.mul 12 (e.getD 0 0)), 0, 0, 0, 0, 0, Int.neg (Int.mul 12 (e.getD 1 0)),
      Int.mul 12 (e.getD 6 0), 0, Int.neg (Int.mul 12 (e.getD 2 0)), Int.mul 12 (e.getD 8 0)]
    (ovAdd (ovChA co (Int.mul 12 (e.getD 3 0))) (ovAdd (ovChB co b (Int.mul 12 (e.getD 4 0)))
      (ovAdd (ovChC co c (Int.mul 12 (e.getD 5 0))) (ovChG g (Int.mul 12 (e.getD 7 0))))))

/-- The list of choices; a choice is skipped if the exponent is zero. -/
@[expose] def ovChoices (co : ℕ) (e : List ℤ) : List (List ℤ) :=
  let B : ℕ → List Bool := fun i => bif Nat.beq (e.getD i 0).toNat 0 then [true] else [true, false]
  (B 4).flatMap fun b => (B 5).flatMap fun c => (B 7).map fun g => ovChoice co b c g e

/-- The letters `a, b, c` of a corner. -/
@[expose] noncomputable def OvPt.let₃ (p : OvPt) (co : ℕ) : ℝ × ℝ × ℝ :=
  match co with
  | 0 => (p.x₄ + (p.x₅ + p.x₆), p.x₄ + p.x₅, p.x₅ + p.x₆)
  | 1 => (p.x₁, p.x₁ + p.x₆, p.x₅ + p.x₆)
  | 2 => (p.x₁, p.x₁ + p.x₆, p.x₁ + p.x₄)
  | _ => (p.x₁, p.x₄ + p.x₅, p.x₁ + p.x₄)

/-- The letter for the coupling of the blocks. -/
@[expose] noncomputable def OvPt.cpl (p : OvPt) : ℝ := p.V * (p.x₄ * p.x₆ + p.x₁ * p.x₅) / p.W

/-- The logarithms of the nine letters. -/
@[expose] noncomputable def OvPt.log₉ (p : OvPt) (co : ℕ) : List ℝ :=
  [-Real.log p.V, -Real.log p.W, -Real.log p.T, Real.log (p.let₃ co).1, Real.log (p.let₃ co).2.1,
    Real.log (p.let₃ co).2.2, Real.log p.y, Real.log p.cpl, Real.log p.z]

section

variable {p : OvPt} (h : p.Ok)
include h

theorem OvPt.Ok.cpl_pos : 0 < p.cpl := by
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have hW := h.W; unfold OvPt.cpl; positivity

theorem OvPt.Ok.cpl_le : p.cpl ≤ 1 := by
  have a := h.w₄₆; have b := h.w₁₅
  rw [OvPt.cpl, div_le_one h.W]; linarith

/-- The letters other than the inverse sums are at most one. -/
theorem OvPt.Ok.log₉_neg (co : ℕ) : ∀ x ∈ (p.log₉ co).drop 3, x ≤ 0 := by
  have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆; have hs := h.sum
  have a : 0 < (p.let₃ co).1 ∧ (p.let₃ co).1 ≤ 1 ∧ 0 < (p.let₃ co).2.1 ∧ (p.let₃ co).2.1 ≤ 1 ∧
      0 < (p.let₃ co).2.2 ∧ (p.let₃ co).2.2 ≤ 1 := by
    rcases co with _ | _ | _ | co <;> simp only [OvPt.let₃] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  intro x hx
  simp only [OvPt.log₉, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Real.log_nonpos a1.le a2
  · exact Real.log_nonpos a3.le a4
  · exact Real.log_nonpos a5.le a6
  · exact Real.log_nonpos h.y₀.le h.y₁.le
  · exact Real.log_nonpos h.cpl_pos.le h.cpl_le
  · exact Real.log_nonpos h.z₀.le h.z₁.le

end

private theorem log_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x + y) ≤ Real.log 2 + Real.log x ∨ Real.log (x + y) ≤ Real.log 2 + Real.log y := by
  rcases le_total y x with h | h
  · left; rw [← Real.log_mul (by norm_num) hx.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  · right; rw [← Real.log_mul (by norm_num) hy.ne']
    exact Real.log_le_log (by positivity) (by linarith)

private theorem mem_B (n : ℤ) (b : Bool) (h : n.toNat = 0 → b = true) :
    b ∈ (bif Nat.beq n.toNat 0 then [true] else [true, false]) := by
  cases hb : Nat.beq n.toNat 0 with
  | true => simp [h (Nat.eq_of_beq_eq_true hb)]
  | false => cases b <;> simp

/-- For exponent zero the choice does not matter. -/
private theorem fix_choice {n : ℤ} (hn : 0 ≤ n) {x K : ℝ} {f : Bool → ℝ}
    (h : ∃ b, x ≤ K + f b) : ∃ b, (n.toNat = 0 → b = true) ∧ n * x ≤ n * K + n * f b := by
  obtain ⟨b, hb⟩ := h
  by_cases h0 : n = 0
  · exact ⟨true, fun _ => rfl, by simp [h0]⟩
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨b, fun h => absurd (by omega) h0, by nlinarith [mul_le_mul_of_nonneg_left hb this]⟩

/-- **A letter monomial is bounded by its choices.** -/
theorem ovChoices_le {co : ℕ} {S : Set OvPt} (hS : ∀ p ∈ S, p.Ok) {e : List ℤ}
    (hl : e.length ≤ 9) (hb : 0 ≤ e.getD 4 0) (hc : 0 ≤ e.getD 5 0) (hg : 0 ≤ e.getD 7 0) :
    OvLe S OvPt.log (fun p => ovMon e (p.log₉ co)) (ovChoices co e) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, he⟩ : ∃ e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℤ,
      (∀ l : List ℝ, l.length = 9 → ovDot e l =
        ovDot [e0, e1, e2, e3, e4, e5, e6, e7, e8] l) ∧ e0 = e.getD 0 0 ∧ e1 = e.getD 1 0 ∧
        e2 = e.getD 2 0 ∧ e3 = e.getD 3 0 ∧ e4 = e.getD 4 0 ∧ e5 = e.getD 5 0 ∧ e6 = e.getD 6 0 ∧
        e7 = e.getD 7 0 ∧ e8 = e.getD 8 0 := by
    refine ⟨_, _, _, _, _, _, _, _, _, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro l hl'
    match l, hl' with
    | [l0, l1, l2, l3, l4, l5, l6, l7, l8], _ =>
      rcases e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ |
        ⟨_, e⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [ovDot] at hl ⊢
  obtain ⟨he, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := he
  rw [← r4] at hb; rw [← r5] at hc; rw [← r7] at hg
  refine ⟨Real.exp (Real.log 2 * (e4 + e5 + e7)), (Real.exp_pos _).le, fun p hp => ?_⟩
  have h := hS p hp
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have hW := h.W
  -- the dominating choices
  have cb : ∃ b : Bool, Real.log (p.let₃ co).2.1 ≤ Real.log 2 + (match co with
      | 1 => (bif b then Real.log p.x₁ else Real.log p.x₆)
      | 2 => (bif b then Real.log p.x₁ else Real.log p.x₆)
      | _ => (bif b then Real.log p.x₄ else Real.log p.x₅)) := by
    rcases co with _ | _ | _ | co <;> simp only [OvPt.let₃] <;>
      first
      | (rcases log_two h1 h6 with a | a
         · exact ⟨true, a⟩
         · exact ⟨false, a⟩)
      | (rcases log_two h4 h5 with a | a
         · exact ⟨true, a⟩
         · exact ⟨false, a⟩)
  have cc : ∃ b : Bool, Real.log (p.let₃ co).2.2 ≤ Real.log 2 + (match co with
      | 0 => (bif b then Real.log p.x₅ else Real.log p.x₆)
      | 1 => (bif b then Real.log p.x₅ else Real.log p.x₆)
      | _ => (bif b then Real.log p.x₁ else Real.log p.x₄)) := by
    rcases co with _ | _ | _ | co <;> simp only [OvPt.let₃] <;>
      first
      | (rcases log_two h5 h6 with a | a
         · exact ⟨true, a⟩
         · exact ⟨false, a⟩)
      | (rcases log_two h1 h4 with a | a
         · exact ⟨true, a⟩
         · exact ⟨false, a⟩)
  have cg : ∃ b : Bool, Real.log p.cpl ≤ Real.log 2 + (Real.log p.V - Real.log p.W) +
      (bif b then Real.log p.x₄ + Real.log p.x₆ else Real.log p.x₁ + Real.log p.x₅) := by
    rw [OvPt.cpl, Real.log_div (by positivity) hW.ne', Real.log_mul hV.ne' (by positivity)]
    rcases log_two (mul_pos h4 h6) (mul_pos h1 h5) with a | a
    · rw [Real.log_mul h4.ne' h6.ne'] at a; exact ⟨true, by simp only [Bool.cond_true]; linarith⟩
    · rw [Real.log_mul h1.ne' h5.ne'] at a; exact ⟨false, by simp only [Bool.cond_false]; linarith⟩
  obtain ⟨b, mb, kb⟩ := fix_choice hb cb
  obtain ⟨c, mc, kc⟩ := fix_choice hc cc
  obtain ⟨g, mg, kg⟩ := fix_choice (K := Real.log 2 + (Real.log p.V - Real.log p.W)) hg cg
  have mem : ovChoice co b c g e ∈ ovChoices co e := by
    simp only [ovChoices, List.mem_flatMap, List.mem_map]
    rw [r4] at mb; rw [r5] at mc; rw [r7] at mg
    exact ⟨b, mem_B _ b mb, c, mem_B _ c mc, g, mem_B _ g mg, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ovMon_le_sum mem _) (Real.exp_pos _).le)
  unfold ovMon
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have m12 : ∀ n : ℤ, Int.mul 12 n = 12 * n := fun _ => rfl
  have ng : ∀ n : ℤ, Int.neg n = -n := fun _ => rfl
  rw [he _ rfl, ovChoice]
  simp only [ovDot_add, ← r0, ← r1, ← r2, ← r3, ← r4, ← r5, ← r6, ← r7, ← r8, m12, ng]
  have d2 : ovDot (ovChA co (12 * e3)) p.log =
      e3 * Real.log (p.let₃ co).1 := by
    rcases co with _ | _ | _ | co <;> simp only [ovChA, ovDot, OvPt.log, OvPt.let₃] <;>
      push_cast <;> ring
  have d3 : (e4 : ℝ) * Real.log (p.let₃ co).2.1 ≤ e4 * Real.log 2 +
      ovDot (ovChB co b (12 * e4)) p.log := by
    refine kb.trans (le_of_eq ?_)
    rcases co with _ | _ | _ | co <;> cases b <;>
      simp only [ovChB, ovDot, OvPt.log, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  have d4 : (e5 : ℝ) * Real.log (p.let₃ co).2.2 ≤ e5 * Real.log 2 +
      ovDot (ovChC co c (12 * e5)) p.log := by
    refine kc.trans (le_of_eq ?_)
    rcases co with _ | _ | _ | co <;> cases c <;>
      simp only [ovChC, ovDot, OvPt.log, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  have d5 : (e7 : ℝ) * Real.log p.cpl ≤ e7 * Real.log 2 +
      ovDot (ovChG g (12 * e7)) p.log := by
    refine kg.trans (le_of_eq ?_)
    cases g <;> simp only [ovChG, ng, ovDot, OvPt.log, Bool.cond_true, Bool.cond_false] <;>
      push_cast <;> ring
  have d1 : ovDot [-(12 * e0), 0, 0, 0, 0, 0, -(12 * e1), 12 * e6, 0, -(12 * e2), 12 * e8] p.log =
      -(e0 * Real.log p.V) - e1 * Real.log p.W - e2 * Real.log p.T + e6 * Real.log p.y +
        e8 * Real.log p.z := by
    simp only [ovDot, OvPt.log]; push_cast; ring
  have d0 : ovDot [e0, e1, e2, e3, e4, e5, e6, e7, e8] (p.log₉ co) =
      -(e0 * Real.log p.V) - e1 * Real.log p.W - e2 * Real.log p.T + e6 * Real.log p.y +
        e8 * Real.log p.z + e3 * Real.log (p.let₃ co).1 + e4 * Real.log (p.let₃ co).2.1 +
        e5 * Real.log (p.let₃ co).2.2 + e7 * Real.log p.cpl := by
    simp only [ovDot, OvPt.log₉]; ring
  rw [d0, d1, d2]
  linarith

/-! ### The checks -/

/-- The check for the shifted form. -/
@[expose] def ovChkS (G : List (List ℤ)) (T : List (List ℕ)) (P : List (List ℤ)) : Bool :=
  ovForceL (T.map (ovComb G)) fun T' => P.all fun p => ovForce p fun p =>
    T'.any fun t => ovForce (ovAdd p t) ovOkS

/-- The vectors after the gates, shifted form. -/
@[expose] def ovEndS (G : List (List ℤ)) (T : List (List ℕ)) (P : List (List ℤ)) :
    List (List ℤ) :=
  (P.flatMap fun p => T.map fun t => ovAdd p (ovComb G t)).filter ovOkS

/-- A table entry of the direct form as an exponent vector. -/
@[expose] def ovCombD (G : List (List ℤ)) (t : List ℕ × ℕ × ℕ) : List ℤ :=
  ovAdd (ovComb G t.1) [0, 0, 0, 0, 0, 0, -(t.2.1 : ℤ)]

/-- Replace the powers of `W` by powers of the core mass. -/
@[expose] def ovRepl (k : ℕ) (e : List ℤ) : List ℤ := ovAdd e (ovSmul (e.getD 6 0) (ovPairW k))

/-- The check for the direct form in the sector `k`; `hi` says that `y` is bounded below. -/
@[expose] def ovChkD (k : ℕ) (hi : Bool) (G : List (List ℤ)) (T : List (List ℕ × ℕ × ℕ))
    (P : List (List ℤ)) : Bool :=
  (T.all fun t => hi || Nat.beq t.2.1 0) &&
    ovForceL (T.map (ovCombD G)) fun T' => P.all fun p => ovForce p fun p =>
      (T'.zip T).any fun t => ovForce (ovAdd p t.1) fun q => ovForce (ovRepl k q)
        (ovOkD k t.2.2.2)

/-- The vectors after the gates, direct form, with the power of the last block. -/
@[expose] def ovEndD (k : ℕ) (G : List (List ℤ)) (T : List (List ℕ × ℕ × ℕ))
    (P : List (List ℤ)) : List (ℕ × List ℤ) :=
  (P.flatMap fun p => T.map fun t => (t.2.2, ovRepl k (ovAdd p (ovCombD G t)))).filter
    fun x => ovOkD k x.1 x.2

section

variable {S : Set OvPt} {G : List (List ℤ)} {P : List (List ℤ)}

theorem ovChkS_sound {T : List (List ℕ)} (h : ovChkS G T P = true)
    (hG : ∀ p ∈ S, ∀ g ∈ G, -ovK ≤ ovDot g p.log) {e : List ℤ} (he : e ∈ P) :
    OvLe S OvPt.log (fun p => ovMon e p.log) (ovEndS G T P) := by
  rw [ovChkS, ovForceL_eq] at h
  have h1 := List.all_eq_true.1 h e he
  rw [ovForce_eq] at h1
  obtain ⟨t', ht', h2⟩ := List.any_eq_true.1 h1
  rw [ovForce_eq] at h2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  exact OvLe.gate ovK_nonneg hG t (List.mem_filter.2 ⟨List.mem_flatMap.2
    ⟨e, he, List.mem_map.2 ⟨t, ht, rfl⟩⟩, h2⟩)

theorem ovEndS_ok {T : List (List ℕ)} {f : List ℤ} (h : f ∈ ovEndS G T P) : ovOkS f = true :=
  (List.mem_filter.1 h).2

theorem ovEndD_ok {k : ℕ} {T : List (List ℕ × ℕ × ℕ)} {f : ℕ × List ℤ} (h : f ∈ ovEndD k G T P) :
    ovOkD k f.1 f.2 = true := (List.mem_filter.1 h).2

/-- The exponential of the second block gives negative powers of `W` when `y` is bounded below. -/
theorem ov_exp_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : OvPt, p.Ok → 1 / 8 ≤ p.y →
    Real.exp (-(p.W * p.y ^ 2)) ≤ C * Real.exp (-(n : ℝ) * (Real.log p.W / 12)) := by
  refine ⟨1 + n.factorial * 64 ^ n, by positivity, fun p h hy => ?_⟩
  have hW := h.W
  have h1 : p.W / 64 ≤ p.W * p.y ^ 2 := by
    have : (1 / 8 : ℝ) ^ 2 ≤ p.y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    nlinarith
  have h2 : Real.exp (-(p.W * p.y ^ 2)) ≤ Real.exp (-(p.W / 64)) :=
    Real.exp_le_exp.2 (neg_le_neg h1)
  have e : Real.exp (-(n : ℝ) * (Real.log p.W / 12)) =
      (Real.exp ((n : ℝ) * (Real.log p.W / 12)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rcases le_total p.W 1 with hw | hw
  · have a : Real.exp ((n : ℝ) * (Real.log p.W / 12)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hW.le hw) (by norm_num)))
    have b : Real.exp (-(p.W / 64)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have c : (0 : ℝ) ≤ n.factorial * 64 ^ n := by positivity
    have := mul_le_mul b a (Real.exp_pos _).le zero_le_one
    linarith
  · have a : Real.exp ((n : ℝ) * (Real.log p.W / 12)) ≤ p.W ^ n := by
      rw [← Real.exp_log hW, ← Real.exp_nat_mul, Real.log_exp]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
      linarith [Real.log_nonneg hw]
    have b := Real.pow_div_factorial_le_exp (p.W / 64) (by positivity) n
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at b
    have c : Real.exp (-(p.W / 64)) * p.W ^ n ≤ n.factorial * 64 ^ n := by
      have := mul_le_mul_of_nonneg_left b (Real.exp_pos (-(p.W / 64))).le
      refine this.trans (le_of_eq ?_)
      rw [Real.exp_neg]; field_simp
    have := mul_le_mul_of_nonneg_left a (Real.exp_pos (-(p.W / 64))).le
    linarith

private theorem zip_mem {β γ : Type*} {f : β → γ} : ∀ (T : List β) {a : γ} {b : β},
    (a, b) ∈ (T.map f).zip T → b ∈ T ∧ a = f b
  | [], _, _, h => by simp at h
  | t :: T, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · have := zip_mem T h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem ovChkD_sound {k : ℕ} {hi : Bool} {T : List (List ℕ × ℕ × ℕ)}
    (h : ovChkD k hi G T P = true) (hS : ∀ p ∈ S, p.Ok)
    (hG : ∀ p ∈ S, ∀ g ∈ G, -ovK ≤ ovDot g p.log)
    (hy : hi = true → ∀ p ∈ S, 1 / 8 ≤ p.y)
    (hk : ∀ p ∈ S, p.pair k ≤ p.W ∧ p.W ≤ 8 * p.pair k) {e : List ℤ} (he : e ∈ P) :
    OvLe S OvPt.log (fun p => ovMon e p.log * Real.exp (-(p.W * p.y ^ 2)))
      ((ovEndD k G T P).map Prod.snd) := by
  rw [ovChkD, ovForceL_eq, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.2 e he
  rw [ovForce_eq] at h1
  obtain ⟨⟨t', t⟩, ht', h2⟩ := List.any_eq_true.1 h1
  rw [ovForce_eq, ovForce_eq] at h2
  have ht : t ∈ T ∧ t' = ovCombD G t := zip_mem T ht'
  obtain ⟨ht, rfl⟩ := ht
  have mem : ovRepl k (ovAdd e (ovCombD G t)) ∈ (ovEndD k G T P).map Prod.snd :=
    List.mem_map.2 ⟨(t.2.2, _), List.mem_filter.2 ⟨List.mem_flatMap.2
      ⟨e, he, List.mem_map.2 ⟨t, ht, rfl⟩⟩, h2⟩, rfl⟩
  have hρ := List.all_eq_true.1 h.1 t ht
  -- the exponential
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, Real.exp (-(p.W * p.y ^ 2)) ≤
      C * Real.exp (-(t.2.1 : ℝ) * (Real.log p.W / 12)) := by
    rcases Bool.or_eq_true _ _ ▸ hρ with h0 | h0
    · obtain ⟨C, hC, b⟩ := ov_exp_le t.2.1
      exact ⟨C, hC, fun p hp => b p (hS p hp) (hy h0 p hp)⟩
    · have h0 : t.2.1 = 0 := Nat.eq_of_beq_eq_true h0
      refine ⟨1, zero_le_one, fun p hp => ?_⟩
      have := (hS p hp).W
      rw [h0]
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  obtain ⟨C, hC, b⟩ := key
  have K := ovK_nonneg
  set n : ℤ := (ovAdd e (ovCombD G t)).getD 6 0 with hn
  refine ⟨C * Real.exp (ovK * t.1.sum + |(n : ℝ)| * ovK), by positivity, fun p hp => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ovMon_le_sum mem _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (b p hp) (ovMon_pos _ _).le).trans ?_
  have d1 := ovDot_comb_ge K G t.1 (hG p hp)
  have d2 := ovPairW_abs (hS p hp) (hk p hp).1 (hk p hp).2
  have d3 : -(|(n : ℝ)| * ovK) ≤ n * ovDot (ovPairW k) p.log := by
    have := mul_le_mul_of_nonneg_left d2 (abs_nonneg (n : ℝ))
    rw [← abs_mul] at this
    linarith [neg_abs_le ((n : ℝ) * ovDot (ovPairW k) p.log)]
  have d4 : ovDot [0, 0, 0, 0, 0, 0, -(t.2.1 : ℤ)] p.log = -(t.2.1 : ℝ) * (Real.log p.W / 12) := by
    simp only [ovDot, OvPt.log]; push_cast; ring
  have e1 : ovMon (ovRepl k (ovAdd e (ovCombD G t))) p.log = Real.exp (ovDot e p.log +
      (ovDot (ovComb G t.1) p.log + -(t.2.1 : ℝ) * (Real.log p.W / 12)) +
        n * ovDot (ovPairW k) p.log) := by
    rw [ovMon, ovRepl, ovDot_add, ovDot_smul, ← hn, ovDot_add, ovCombD, ovDot_add, d4]
  rw [e1, ovMon, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  linarith

end

/-! ### The problems of a region -/

/-- The prefactor: the numerators of the lines and `U⁻²`, without the line of the second block. -/
@[expose] def ovBase : List ℤ := [12, 0, 12, 12, 12, 0, -24, 0, 0, -12, 12, 0]

/-- The factor `W y` of the second block, in the shifted form. -/
@[expose] def ovWy : List ℤ := [0, 0, 0, 0, 0, 0, 12, 12]

/-- The four terms which bound the shift of the last block. -/
@[expose] def ovShiftV : List (List ℤ) :=
  [[1, 0, 0, 1, 1], [1, 1, 1], [1, 1, 0, 1], [1, 0, 1, 0, 1]]

/-- The factors of the change of the last block, see `ov_change`. -/
@[expose] def ovTail : List (List ℤ) :=
  ovShiftV.map (fun q => ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 9]) ++
    (ovShiftV.map (fun q => ovAdd (ovSmul 12 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -12]) ++
      (ovShiftV.map (fun q => ovAdd (ovSmul 3 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15]) ++
        ovShiftV.map (fun q => ovAdd (ovSmul 6 q) [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 12])))

/-- The factor `z`. -/
@[expose] def ovZ : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]

/-- The problems of a region: the class `R`, the corner and the factors `Q`. -/
@[expose] def ovProbs (co : ℕ) (b : List ℤ) (R Q : List (List ℤ)) : List (List ℤ) :=
  R.flatMap fun e => (ovChoices co e).flatMap fun c => Q.map fun q => ovAdd b (ovAdd c q)

/-- The gates of a region. -/
@[expose] def ovGates (c : OvChart) (X : List (List ℤ)) : List (List ℤ) :=
  ovGateC c ++ (ovGateW ++ X)

/-- The condition on a class which is needed for the choices. -/
@[expose] def ovClsNN (R : List (List ℤ)) : Bool :=
  R.all fun e => Nat.ble e.length 9 && (decide (0 ≤ e.getD 4 0) && (decide (0 ≤ e.getD 5 0) &&
    decide (0 ≤ e.getD 7 0)))

end QED.ThreeLoopE.SetEOv
