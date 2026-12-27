/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedRel
public import QED.FourLoop.SetOneD.Num.Rel.Slope
public import QED.FourLoop.SetOneD.Num.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The relations of the masters and the derivatives of the old labels

`newRel_zero`: the combinations of `newRel` vanish. `oldRel_deriv`: the combinations of `oldRel`,
divided by the denominators, are the derivatives of the values of the old labels. Both hold for all
dimensions of the statement and all `s > 0`, and both come from the kernel checks of the
certificates.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The labels of a combination are labels of the sectors, without numerators. -/
def Row.plain (E : Row) : Bool :=
  E.all fun p => decide (Rel.Proper Rel.sectors p.1) &&
    Nat.beq (Rel.deg (Rel.unpack Rel.sectors p.1)) 0

theorem Row.plain_iff {E : Row} (h : E.plain = true) :
    ∀ p ∈ E, Rel.Proper Rel.sectors p.1 ∧ Rel.deg (Rel.unpack Rel.sectors p.1) = 0 := by
  intro p hp
  have h1 := List.all_eq_true.1 h p hp
  rw [Bool.and_eq_true, decide_eq_true_iff, Nat.beq_eq] at h1
  exact h1

/-- A certificate gives a combination of values which vanishes. -/
theorem rel_zero {W D : ℕ} {T : T} {E : Row} {l : List (Stp Rel.prob)}
    (hc : check W D T E l = true) (hE : E.plain = true) {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    E.val d s (pval d s) = 0 := by
  have hE' := Row.plain_iff hE
  have h1 := Rel.relation_of_check (fun p hp => (hE' p hp).1) hc d hd s hs
  rw [Comb.val, Rel.combOf, List.map_map] at h1
  refine Eq.trans ?_ h1.symm
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, (hE' p hp).2, pow_zero, mul_one]
  rfl

/-- The factors without the large one do not vanish for the dimensions of the statement. -/
theorem fac₂_ne {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    ∀ i < 19, i ≠ 15 → pv (fac₂.getD i []) (d - 4) s ≠ 0 := by
  have h1 := hd.1
  have h2 := hd.2.1
  intro i hi h15
  have key : ∀ x : ℝ, x < 0 ∨ 0 < x → x ≠ 0 := fun x h => h.elim ne_of_lt ne_of_gt
  interval_cases i <;> try exact absurd rfl h15
  all_goals
    simp only [fac₂, fac, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, pv_cons, pv_nil, ev_cons, ev_nil, mul_zero, add_zero]
    push_cast
    apply key
    first | left; linarith | right; linarith

theorem mon_ne_of {F : List (List (List ℤ))} {t s : ℝ} : ∀ {x : List ℕ},
    (∀ i < F.length, x.getD i 0 ≠ 0 → pv (F.getD i []) t s ≠ 0) → mon F x t s ≠ 0 := by
  induction F with
  | nil => intro x _; exact one_ne_zero
  | cons f F ih =>
    intro x h
    cases x with
    | nil => exact one_ne_zero
    | cons k x =>
      have h1 := ih (x := x) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
      refine mul_ne_zero ?_ h1
      by_cases hk : k = 0
      · rw [hk, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (h 0 (Nat.succ_pos _) hk)

/-- The check that the polynomial `Q`, times `2 s`, is the denominator with the integer `c` and the
powers `x`. -/
noncomputable def denK (Q : List (ℕ × ℕ × ℤ)) (c : ℤ) (x : List ℕ) : Bool :=
  linK 80 20 (.lf 0 0 0) fac₂ [(⟨2, Q, [[0, 1]], []⟩, [(0, [(0, 0, 1)])]),
    (⟨Int.neg c, [(0, 0, 1)], [[1]], x⟩, [(0, [(0, 0, 1)])])]

theorem denK_ok {Q : List (ℕ × ℕ × ℤ)} {c : ℤ} {x : List ℕ} (h : denK Q c x = true) (d s : ℝ) :
    evL Q d s * (2 * s) = c * mon fac₂ x (d - 4) s := by
  have h1 := linK_ok h d s fun _ => 1
  have h2 : ((Int.neg c : ℤ) : ℝ) = -(c : ℝ) := Int.cast_neg c
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mt.val, Row.val, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, mon_nil, h2] at h1
  push_cast at h1
  linear_combination h1

/-- A checked derivative, with the factored denominator. -/
theorem old_hasDeriv {W D κ : ℕ} {T : T} {q : Slp} {Q : List (ℕ × ℕ × ℤ)} {E : Row}
    {l : List (Stp Rel.prob)} (h : checkD W D T q κ Q E l = true)
    (hq : (q.ok Rel.prob && q.ext) = true) (hF : Rel.prob.Fams q.k)
    (hE : Row.plain ((κ, []) :: E) = true) {c : ℤ} {x : List ℕ} (hQ : denK Q c x = true)
    (hc : c ≠ 0) (hx : x.getD 15 0 = 0) {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    HasDerivAt (fun s => pval d s κ) (E.val d s (pval d s) / (c * mon fac₂ x (d - 4) s)) s := by
  rw [Bool.and_eq_true] at hq
  have hE' := Row.plain_iff hE
  have hκ := hE' _ List.mem_cons_self
  have h0 : ∀ d ∈ Dims, ∀ s : ℝ, 0 < s → evL Q d s ≠ 0 := fun d hd s hs h0 => by
    have h1 := denK_ok hQ d s
    rw [h0, zero_mul] at h1
    refine mul_ne_zero (by exact_mod_cast hc) (mon_ne_of fun i hi hi' => ?_) h1.symm
    exact fac₂_ne hd hs i hi fun h15 => hi' (h15 ▸ hx)
  have h1 := slope_of_checkD (c := fun κ => 2 ^ Rel.deg (Rel.unpack Rel.sectors κ))
    (lb := Rel.unpack Rel.sectors) (fun _ hd _ hs => Rel.prob_good hd hs) hq.1 hF h h0
    (Rel.stands hκ.1) (fun p hp => Rel.stands (hE' p (List.mem_cons_of_mem _ hp)).1) d hd s hs
  refine h1.congr_deriv ?_
  have h2 : q.fac s = 2 * s := by rw [Slp.fac, hq.2]; rfl
  rw [← denK_ok hQ d s, Comb.val, slopeComb, List.map_map, Row.val, div_eq_mul_inv,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, (hE' p (List.mem_cons_of_mem _ hp)).2, hκ.2, pow_zero, mul_one,
    h2, div_eq_mul_inv]
  change _ = evL p.2 d s * Point.val _ d s * _
  ring

/-- **The combinations of the masters vanish.** -/
theorem newRel_zero {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    ∀ r ∈ newRel, r.E.val d s (pval d s) = 0 := by
  simp only [newRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rel_zero Rel.CL41x11111111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL20x111122 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL36x1111111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL36x1111112 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL37x1111111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL37x1112111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL21x111122 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL34x1111112 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL35x1111121 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL36x1112111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL36x1121111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL39x1111111 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL39x1111211 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL6x1222 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL7x1222 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL9x11212 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL9x11222 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL10x11212 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL10x11222 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL12x11222 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL15x11122 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL16x11122 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL19x11122 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL10x11213 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL16x11123 (by decide +kernel) hd hs
  · exact rel_zero Rel.CL16x11132 (by decide +kernel) hd hs
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The derivatives of the old labels.** -/
theorem oldRel_deriv {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    ∀ r ∈ oldRel, HasDerivAt (fun s => pval d s r.key)
      (r.E.val d s (pval d s) / (r.con * mon fac₂ r.x (d - 4) s)) s := by
  simp only [oldRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact old_hasDeriv Rel.CD2x1111 (by decide +kernel) Rel.fams2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD0x111 (by decide +kernel) Rel.fams0 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD6x1113 (by decide +kernel) Rel.fams6 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD6x1111 (by decide +kernel) Rel.fams6 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD6x1112 (by decide +kernel) Rel.fams6 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD1x1111 (by decide +kernel) Rel.fams1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD1x1112 (by decide +kernel) Rel.fams1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD1x1211 (by decide +kernel) Rel.fams1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD3x1111 (by decide +kernel) Rel.fams3 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD3x1112 (by decide +kernel) Rel.fams3 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD9x11112 (by decide +kernel) Rel.fams9 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD9x11111 (by decide +kernel) Rel.fams9 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD9x11121 (by decide +kernel) Rel.fams9 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD7x1111 (by decide +kernel) Rel.fams7 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD5x1111 (by decide +kernel) Rel.fams5 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD35x1111112 (by decide +kernel) Rel.fams35 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD12x11111 (by decide +kernel) Rel.fams12 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD12x11112 (by decide +kernel) Rel.fams12 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD18x11111 (by decide +kernel) Rel.fams18 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD8x11111 (by decide +kernel) Rel.fams8 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD20x111111 (by decide +kernel) Rel.fams20 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD24x111111 (by decide +kernel) Rel.fams24 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD35x1111111 (by decide +kernel) Rel.fams35 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD25x111112 (by decide +kernel) Rel.fams25 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD25x111211 (by decide +kernel) Rel.fams25 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD15x11112 (by decide +kernel) Rel.fams15 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD15x11111 (by decide +kernel) Rel.fams15 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD32x111112 (by decide +kernel) Rel.fams32 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD32x111111 (by decide +kernel) Rel.fams32 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD19x11111 (by decide +kernel) Rel.fams19 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD43x11111112 (by decide +kernel) Rel.fams43 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD29x111112 (by decide +kernel) Rel.fams29 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD29x111111 (by decide +kernel) Rel.fams29 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD25x111111 (by decide +kernel) Rel.fams25 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD43x11111111 (by decide +kernel) Rel.fams43 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs
  · exact old_hasDeriv Rel.CD33x111111 (by decide +kernel) Rel.fams33 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs

end QED.FourLoop.QuenchedLoop.Num.Red
