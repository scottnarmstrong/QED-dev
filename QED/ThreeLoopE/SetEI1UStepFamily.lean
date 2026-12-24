/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordConst
public import QED.ThreeLoopE.SetEI1UStepData
public import QED.ThreeLoopE.SetEMastersI7FibKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The letters of the three fibrations

Every moving letter is a quotient of polynomials of degree at most `2` in the current variable.
`i1u_family` proves `MwordFamily` for such letters from the table of coefficients;
`i1u_familyP`, `i1u_familyQ`, `i1u_familyT` are the three instances. The limit letters of one
family are the moving letters of the next.
-/

@[expose] public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- Coefficients of a quotient of two polynomials of degree at most `2`. -/
abbrev I1URat := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- A polynomial of degree at most `2`. -/
def i1uQuad (a : ℝ × ℝ × ℝ) (y : ℝ) : ℝ := a.1 + a.2.1 * y + a.2.2 * y ^ 2

/-- Value of the quotient. -/
noncomputable def i1uRat (r : I1URat) (y : ℝ) : ℝ := i1uQuad r.1 y / i1uQuad r.2 y

/-- Derivative of the quotient. -/
noncomputable def i1uRat' (r : I1URat) (y : ℝ) : ℝ :=
  ((r.1.2.1 + 2 * r.1.2.2 * y) * i1uQuad r.2 y - i1uQuad r.1 y * (r.2.2.1 + 2 * r.2.2.2 * y)) /
    i1uQuad r.2 y ^ 2

/-- The leading term of the quotient at `0` is `y ^ e * ℓ`, for `e = -1, 0, 1`. -/
def I1ULead (r : I1URat) (e : ℤ) (ℓ : ℝ) : Prop :=
  (e = 0 ∧ r.2.1 ≠ 0 ∧ r.1.1 / r.2.1 = ℓ) ∨ (e = 1 ∧ r.1.1 = 0 ∧ r.2.1 ≠ 0 ∧ r.1.2.1 / r.2.1 = ℓ) ∨
    (e = -1 ∧ r.2.1 = 0 ∧ r.2.2.1 ≠ 0 ∧ r.1.1 / r.2.2.1 = ℓ)

theorem i1uRat_hasDerivAt {r : I1URat} {y : ℝ} (h : i1uQuad r.2 y ≠ 0) :
    HasDerivAt (i1uRat r) (i1uRat' r y) y :=
  i7Fib_deriv_ratio r.1.1 r.1.2.1 r.1.2.2 0 0 r.2.1 r.2.2.1 r.2.2.2 0 0
    (fun t => by simp [i1uRat, i1uQuad]) (by simpa [i1uQuad] using h) (by simp [i1uRat', i1uQuad])

theorem I1ULead.lead {r : I1URat} {e : ℤ} {ℓ : ℝ} (h : I1ULead r e ℓ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] (0 : ℝ), |i1uRat r y - y ^ e * ℓ| ≤ C * y ^ (e + 1) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h0, h1, h2⟩ | ⟨rfl, h0, h1, h2⟩
  · exact i7Fib_lead_ratio 0 r.1.1 r.1.2.1 r.1.2.2 0 0 r.2.1 r.2.2.1 r.2.2.2 0 0 h1 h2
      fun y _ => by simp [i1uRat, i1uQuad]
  · refine i7Fib_lead_ratio 1 r.1.2.1 r.1.2.2 0 0 0 r.2.1 r.2.2.1 r.2.2.2 0 0 h1 h2 fun y _ => ?_
    simp only [i1uRat, i1uQuad, h0, zpow_one, ← mul_div_assoc]
    congr 1 <;> ring
  · refine i7Fib_lead_ratio (-1) r.1.1 r.1.2.1 r.1.2.2 0 0 r.2.2.1 r.2.2.2 0 0 0 h1 h2
      fun y hy => ?_
    simp only [i1uRat, i1uQuad, h0, zpow_neg_one]
    rw [← div_eq_inv_mul, div_div]
    congr 1 <;> ring

/-- **Families of quotients.** -/
theorem i1u_family {T : MwordTable} {B s : ℝ} {r : ℕ → I1URat} {K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}
    (h0 : r 0 = ((0, 0, 0), (1, 0, 0)))
    (hpos : ∀ i < T.lead.length, 0 < i → ∀ y > 0, 0 < i1uQuad (r i).1 y ∧ 0 < i1uQuad (r i).2 y)
    (good : ∀ k, MwordGood K 0 B k)
    (gap : ∀ p ∈ T.gaps, ∀ y > 0, (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum *
      (i1uRat (r p.1) y - i1uRat (r p.2.1) y) = i1uRat' (r p.1) y - i1uRat' (r p.2.1) y)
    (lim_zero : Λ 0 = 0) (lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2)
    (lead : ∀ i < T.lead.length, 0 < i → I1ULead (r i) (T.leadOf i).1 (Λ (T.leadOf i).2))
    (atom : ∀ p ∈ T.atoms, mwordInf (p.1.map Λ) = p.2.value s Λ fun _ => 1) :
    MwordFamily T B s (fun i => i1uRat (r i)) (fun i => i1uRat' (r i)) K Λ where
  zero y := by simp [h0, i1uRat, i1uQuad]
  zero' y := by simp [h0, i1uRat', i1uQuad]
  pos i hi hl y hy := div_pos (hpos i hl hi y hy.1).1 (hpos i hl hi y hy.1).2
  deriv i hi hl y hy := i1uRat_hasDerivAt (hpos i hl hi y hy.1).2.ne'
  cont i hi hl := by
    unfold i1uRat' i1uQuad
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy =>
      pow_ne_zero 2 (hpos i hl hi y hy.1).2.ne'
  good := good
  gap p hp y hy := gap p hp y hy.1
  lim_zero := lim_zero
  lim_pos i hi hl := lim_pos i hl hi
  lead i hi hl := (lead i hl hi).lead
  atom := atom

/-- The letters in `p`. -/
noncomputable def i1uRatP (q t : ℝ) : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((0, 1, 0), (1, 0, 0))
  | 3 => ((0, 1, 0), (q, 0, 0))
  | 4 => ((1, 0, 0), (q + 1, 0, 0))
  | 5 => ((q, 0, 0), (q + 1, 0, 0))
  | 6 => ((0, q + 1, 0), (q, 0, 0))
  | 7 => ((0, t + 1, 0), (t, 0, 0))
  | 8 => (((q + 1)*(t + 1), 0, 0), (1, 0, 0))
  | 9 => ((t, 0, 0), (q*t + q + t, 0, 0))
  | 10 => ((q, q*(t + 1), 0), (t, 0, 0))
  | 11 => ((1, t + 1, 0), (t + 1, 0, 0))
  | 12 => ((q, (q + 1)*(t + 1), 0), (t, 0, 0))
  | 13 => ((q + 1, (q + 1)*(t + 1), 0), (t, 0, 0))
  | 14 => ((q, (q + 1)*(t + 1), 0), (q*(t + 1), 0, 0))
  | 15 => ((0, t + 1, 0), (q, (q + 1)*(t + 1), 0))
  | 16 => ((q, q*(t + 1), 0), (q, (q + 1)*(t + 1), 0))
  | 17 => ((0, (q + 1)*(t + 1), 0), (q, (q + 1)*(t + 1), 0))
  | 18 => ((q*t + q + t, (q + 1)*(t + 1)^2, 0), (1, 0, 0))
  | 19 => ((q*t + q + t, (t + 1)*(q*t + q + t), 0), (t*(t + 1), 0, 0))
  | 20 => ((0, t + 1, 0), (q*t + q + t, (q + 1)*(t + 1)^2, 0))
  | 21 => ((q*t + q + t, (q + 1)*(t + 1)^2, 0), (t*(q + 1)*(t + 1), 0, 0))
  | 22 => ((0, (q + 1)*(t + 1)^2, 0), (q*t + q + t, (q + 1)*(t + 1)^2, 0))
  | 23 => ((q*(t + 1), (q + 1)*(t + 1)^2, 0), (q*t + q + t, (q + 1)*(t + 1)^2, 0))
  | 24 => ((q*(q*t + q + t), (q + 1)*(t + 1)*(q*t + q + t), 0), (q*t*(q + 1)*(t + 1), 0, 0))
  | 25 => ((q^2*t + q^2 + 2*q*t + 2*q + t, (q + 1)^2*(t + 1)^2, 0), (t*(q + 1)*(t + 1), 0, 0))
  | 26 => ((q*(q*t + q + t), q*(q + 1)*(t + 1)^2, 0), (q*(q*t + q + t), (q + 1)*(t + 1)*(q*t + q
      + t), 0))
  | 27 => ((q*t + q + t, (q + 1)*(t + 1)^2, 0), (q^2*t + q^2 + 2*q*t + 2*q + t, (q + 1)^2*(t +
      1)^2, 0))
  | _ => ((0, 0, 0), (1, 0, 0))

/-- The letters in `q`. -/
noncomputable def i1uRatQ (t : ℝ) : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((1, 0, 0), (0, 1, 0))
  | 3 => ((0, 1, 0), (t, 0, 0))
  | 4 => ((1, 0, 0), (1, 1, 0))
  | 5 => ((1, 0, 0), (t + 1, 0, 0))
  | 6 => ((1, 1, 0), (0, 1, 0))
  | 7 => ((1, 1, 0), (t, 0, 0))
  | 8 => ((0, 1, 0), (1, 1, 0))
  | 9 => ((t + 1, 0, 0), (0, 1, 0))
  | 10 => ((t + 1, 0, 0), (t, 0, 0))
  | 11 => ((t, t + 1, 0), (1, 0, 0))
  | 12 => ((t + 1, t + 1, 0), (1, 0, 0))
  | 13 => ((t, 0, 0), (t, t + 1, 0))
  | 14 => ((t + 1, t + 1, 0), (0, 1, 0))
  | 15 => ((t + 1, 0, 0), (t, t + 1, 0))
  | 16 => ((t, t + 1, 0), (t*(t + 1), 0, 0))
  | 17 => ((0, t + 1, 0), (t, t + 1, 0))
  | 18 => ((t, t + 1, 0), (t*(t + 1), t*(t + 1), 0))
  | 19 => ((t, t + 1, 0), (t, 2*(t + 1), t + 1))
  | 20 => (((t + 1)^2, (t + 1)^2, 0), (t, t + 1, 0))
  | 21 => ((t, 2*(t + 1), t + 1), (t*(t + 1), t*(t + 1), 0))
  | _ => ((0, 0, 0), (1, 0, 0))

/-- The letters in `t`. -/
noncomputable def i1uRatT : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((0, 1, 0), (1, 0, 0))
  | 3 => ((1, 1, 0), (1, 0, 0))
  | 4 => ((1, 0, 0), (0, 1, 0))
  | 5 => ((1, 0, 0), (1, 1, 0))
  | 6 => ((1, 1, 0), (0, 1, 0))
  | 7 => ((1, 2, 1), (0, 1, 0))
  | _ => ((0, 0, 0), (1, 0, 0))

/-- The kernels in `p` are `1 / (p + i1uRootP q t k)`. -/
noncomputable def i1uRootP (q t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (t + 1)
  | 2 => q / ((q + 1) * (t + 1))
  | 3 => (q * t + q + t) / ((q + 1) * (t + 1) ^ 2)
  | 4 => (q * t + q + t) / ((q + 1) * (t + 1))
  | 5 => (q ^ 2 * t + q ^ 2 + 2 * q * t + 2 * q + t) / ((q + 1) ^ 2 * (t + 1) ^ 2)
  | _ => 1

/-- The kernels in `q`; kernel `3` belongs to a quadratic letter that cancels in the result. -/
noncomputable def i1uKerQ (t : ℝ) : ℕ → ℝ → ℝ
  | 0, y => (y + 0)⁻¹
  | 1, y => (y + 1)⁻¹
  | 2, y => (y + t / (t + 1))⁻¹
  | 3, y => (2 * (t + 1) * y + 2 * (t + 1)) / ((t + 1) * y ^ 2 + 2 * (t + 1) * y + t)
  | _, y => (y + 1)⁻¹

/-- The kernels in `t` are `1 / (t + i1uRootT k)`. -/
noncomputable def i1uRootT (k : ℕ) : ℝ := if k = 0 then 0 else 1

theorem i1uKerQ_good {t : ℝ} (ht : 0 < t) (B : ℝ) (k : ℕ) : MwordGood (i1uKerQ t) 0 B k := by
  have real (r : ℝ) (hr : 0 < r) (hk : ∀ y, i1uKerQ t k y = (y + r)⁻¹) (h0 : k ≠ 0) :
      MwordGood (i1uKerQ t) 0 B k := by
    have hg := mwordGood_real (B := B) (Or.inl hr.le)
    have e : i1uKerQ t k = mwordKernel r := funext hk
    exact ⟨fun h => absurd h h0, by rw [e]; exact hg.cont, fun _ b hb => by
      rw [e]; exact hg.bdd hr.ne' b hb⟩
  match k with
  | 0 => exact ⟨fun _ y => by simp [i1uKerQ], (mwordGood_real (B := B) (Or.inl le_rfl)).cont,
      fun h => absurd rfl h⟩
  | 1 => exact real 1 one_pos (fun _ => rfl) (by simp)
  | 2 => exact real (t / (t + 1)) (by positivity) (fun _ => rfl) (by simp)
  | 3 =>
    refine ⟨fun h => absurd h (by simp), ContinuousOn.div (by fun_prop) (by fun_prop)
      fun y hy => ?_, fun _ b _ => ⟨2 * (t + 1) * (|b| + 1) / t, fun y hy => ?_⟩⟩
    · have := hy.1
      positivity
    · have h0 := hy.1
      have h1 : y ≤ |b| := hy.2.trans (le_abs_self b)
      rw [i1uKerQ, abs_of_pos (by positivity)]
      refine div_le_div₀ (by positivity) ?_ ht ?_
      · nlinarith
      · have : 0 ≤ (t + 1) * y ^ 2 + 2 * (t + 1) * y := by positivity
        linarith
  | n + 4 => exact real 1 one_pos (fun _ => rfl) (by simp)

/-- Reduce a statement about letters to explicit fractions. -/
macro "i1u_unfold" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$ds,*, MwordTable.leadOf, List.getD_cons_succ, List.getD_cons_zero, i1uRat,
      i1uRat', i1uQuad, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, sub_zero,
      zero_sub, sub_self, div_one, one_pow, zero_div])

/-- Close a relation between fractions. -/
macro "i1u_frac" : tactic =>
  `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring))

/-- Find the leading term of a letter. -/
macro "i1u_lead" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold I1ULead
             first
               | (refine Or.inl ⟨rfl, ?_, ?_⟩ <;> i1u_unfold [$ds,*] <;>
                    first | positivity | i1u_frac)
               | (refine Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩) <;> i1u_unfold [$ds,*] <;>
                    first | positivity | i1u_frac)
               | (refine Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩) <;> i1u_unfold [$ds,*] <;>
                    first | positivity | i1u_frac)))

theorem i1uRootP_pos {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : ∀ k, 0 < i1uRootP q t (k + 1)
  | 0 | 1 | 2 | 3 | 4 => by simp only [i1uRootP]; positivity
  | _ + 5 => by simp [i1uRootP]

/-- The relation for one gap of a table. -/
def I1UGap (K : ℕ → ℝ → ℝ) (r : ℕ → I1URat) (y : ℝ) (p : ℕ × ℕ × List (ℕ × ℤ)) : Prop :=
  (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum * (i1uRat (r p.1) y - i1uRat (r p.2.1) y) =
    i1uRat' (r p.1) y - i1uRat' (r p.2.1) y

/-- Prove the relation for one gap. -/
macro "i1u_gap" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Int.cast_one, Int.cast_neg]
             i1u_unfold [$ds,*]
             try i1u_frac))

theorem i1u_gapsP₁ {q t : ℝ} (hq : 0 < q) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1uTabP.gaps.take 27, I1UGap (i7FibKernel (i1uRootP q t)) (i1uRatP q t) y p := by
  intro p hp
  simp only [i1uTabP, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    i1u_gap [i1uRatP, i7FibKernel, i1uRootP]

theorem i1u_gapsP₂ {q t : ℝ} (hq : 0 < q) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1uTabP.gaps.drop 27, I1UGap (i7FibKernel (i1uRootP q t)) (i1uRatP q t) y p := by
  intro p hp
  simp only [i1uTabP, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    i1u_gap [i1uRatP, i7FibKernel, i1uRootP]

theorem i1u_gapsP {q t : ℝ} (hq : 0 < q) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1uTabP.gaps, I1UGap (i7FibKernel (i1uRootP q t)) (i1uRatP q t) y p := by
  intro p hp
  have cut (L : List (ℕ × ℕ × List (ℕ × ℤ))) (h : p ∈ L) : p ∈ L.take 27 ∨ p ∈ L.drop 27 :=
    List.mem_append.1 (by rwa [List.take_append_drop])
  rcases cut _ hp with h | hp
  · exact i1u_gapsP₁ hq ht hy p h
  exact i1u_gapsP₂ hq ht hy p hp

theorem i1u_gapsQ {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1uTabQ.gaps, I1UGap (i1uKerQ t) (i1uRatQ t) y p := by
  simp only [i1uTabQ, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  and_intros <;> i1u_unfold [i1uRatQ, i1uKerQ] <;> i1u_frac

theorem i1u_gapsT {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1uTabT.gaps, I1UGap (i7FibKernel i1uRootT) i1uRatT y p := by
  simp only [i1uTabT, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  and_intros <;> i1u_unfold [i1uRatT, i7FibKernel, i1uRootT, ite_true, one_ne_zero, ite_false]
      <;> i1u_frac

/-- The family of the letters in `p`. -/
theorem i1u_familyP {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (B : ℝ) : MwordFamily i1uTabP B 0 (fun i
      => i1uRat (i1uRatP q t i))
    (fun i => i1uRat' (i1uRatP q t i)) (i7FibKernel (i1uRootP q t)) fun i => i1uRat (i1uRatQ t i)
      q := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_) (i7Fib_kernel_good rfl (i1uRootP_pos hq ht) B)
      (fun p hp y hy => i1u_gapsP hq ht hy p hp)
    (by simp [i1uRatQ, i1uRat, i1uQuad]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1uTabP, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uRatP] <;> constructor <;> positivity
  · simp only [i1uTabP, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uTabP, i1uRatQ] <;> positivity
  · simp only [i1uTabP, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1uTabP, i1uRatP, i1uRatQ]
  · simp [i1uTabP]

/-- The family of the letters in `q`. -/
theorem i1u_familyQ {t : ℝ} (ht : 0 < t) (B : ℝ) : MwordFamily i1uTabQ B 0 (fun i => i1uRat
      (i1uRatQ t i))
    (fun i => i1uRat' (i1uRatQ t i)) (i1uKerQ t) fun i => i1uRat (i1uRatT i) t := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_) (i1uKerQ_good ht B) (fun p hp y hy => i1u_gapsQ
      ht hy p hp)
    (by simp [i1uRatT, i1uRat, i1uQuad]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1uTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uRatQ] <;> constructor <;> positivity
  · simp only [i1uTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uTabQ, i1uRatT] <;> positivity
  · simp only [i1uTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1uTabQ, i1uRatQ, i1uRatT]
  · simp [i1uTabQ]

/-- The family of the letters in `t`. -/
theorem i1u_familyT (B : ℝ) : MwordFamily i1uTabT B 0 (fun i => i1uRat (i1uRatT i))
    (fun i => i1uRat' (i1uRatT i)) (i7FibKernel i1uRootT) i1uRootT := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_) (i7Fib_kernel_good (by simp [i1uRootT]) (by simp
      [i1uRootT]) B) (fun p hp y hy => i1u_gapsT hy p hp)
    (by simp [i1uRootT]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1uTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uRatT] <;> constructor <;> positivity
  · simp only [i1uTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1uTabT, i1uRootT, ite_true, one_ne_zero, ite_false] <;>
      positivity
  · simp only [i1uTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1uTabT, i1uRatT, i1uRootT, ite_true, one_ne_zero, ite_false]
  · have e1 := mwordInf_c1
    have e2 := mwordInf_c11
    have e3 := mwordInf_c10
    have h1 := mwordInf_mul [1] [1, 1] (by simp) (by simp)
    have h2 := mwordInf_mul [1] [0, 1] (by simp) (by simp)
    have h3 := mwordInf_mul [1] [1, 0] (by simp) (by simp)
    simp [HPL.shuffle, HPL.shuffleAux, e1, mwordInf_c011] at h1 h2 h3
    simp only [i1uTabT, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp [i1uRootT, MwordSum.keyValue, mwordInf_c01, mwordInf_c011, e1, e2, e3] <;>
      linarith

end QED.ThreeLoopE
