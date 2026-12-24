/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRChk
public import QED.ThreeLoopE.SetEThmRCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# (V) implies vanishing on the faces

Soundness of the polynomial arithmetic of the checker, and of (V) for one ray: if a class of terms
passes `Data.classOK` on the ray `R i`, then its sum vanishes at `z i = 0`, for all other
coordinates in their discs. The polynomial identities hold at complex points, so no identity theorem
is needed.
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

/-! ### Polynomial arithmetic -/

theorem evM_ladd (a : List ℕ) : ∀ (b : List ℕ) (x : ℕ → ℂ),
    evM (ladd a b) x = evM a x * evM b x := by
  induction a with
  | nil => intro b x; simp [ladd, evM]
  | cons a m ih =>
    intro b x
    cases b with
    | nil => simp [ladd, evM]
    | cons b v => simp only [ladd, evM, ih]; ring

theorem evC_cadd (a : List ℤ) : ∀ (b : List ℤ) (d : ℂ), evC (cadd a b) d = evC a d + evC b d := by
  induction a with
  | nil => intro b x; simp [cadd, evC]
  | cons a m ih =>
    intro b x
    cases b with
    | nil => simp [cadd, evC]
    | cons b v => simp only [cadd, evC, ih]; push_cast; ring

theorem ev_append (p q : Poly) (x : ℕ → ℂ) : ev (p ++ q) x = ev p x + ev q x := by simp [ev]

theorem ev_pneg (p : Poly) (x : ℕ → ℂ) : ev (pneg p) x = -ev p x := by
  induction p with
  | nil => simp [ev, pneg]
  | cons a p ih => simp only [ev, pneg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring

theorem ev_pmul (p q : Poly) (x : ℕ → ℂ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [ev, pmul]
  | cons a p ih =>
    have e : pmul (a :: p) q = (q.map fun b => (ladd a.1 b.1, a.2 * b.2)) ++ pmul p q := by
      simp [pmul]
    have e2 : ev (q.map fun b => (ladd a.1 b.1, a.2 * b.2)) x = (a.2 : ℂ) * evM a.1 x * ev q x := by
      rw [ev, ev, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp, evM_ladd]; push_cast; ring
    rw [e, ev_append, ih, e2]
    simp only [ev, List.map_cons, List.sum_cons]; ring

theorem ev_isZero {p : Poly} (h : isZero p = true) (x : ℕ → ℂ) : ev p x = 0 := by
  have h1 : ∀ m c (q : Poly), ev (ins m c q) x = c * evM m x + ev q x := by
    intro m c q
    induction q with
    | nil => simp [ins, ev]
    | cons a q ih =>
      rw [ins]
      split_ifs with e
      · simp only [ev, List.map_cons, List.sum_cons, e]; push_cast; ring
      · simp only [ev, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  have h2 : ∀ q : Poly, ev (q.foldr (fun a r => ins a.1 a.2 r) []) x = ev q x := by
    intro q
    induction q with
    | nil => rfl
    | cons a q ih => rw [List.foldr_cons, h1, ih]; simp [ev]
  rw [← h2, ev]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  have := List.all_eq_true.1 h a ha
  simp [eq_of_beq this]

theorem ev_peq {p q : Poly} (h : peq p q = true) (x : ℕ → ℂ) : ev p x = ev q x := by
  have := ev_isZero h x
  rw [ev_append, ev_pneg] at this
  linear_combination this

/-! ### Monomials in the atoms -/

theorem evM_addAt (i k : ℕ) : ∀ (l : List ℕ) (x : ℕ → ℂ),
    evM (addAt i k l) x = x i ^ k * evM l x := by
  induction i with
  | zero => intro l x; cases l <;> simp only [addAt, evM] <;> ring
  | succ i ih => intro l x; cases l <;> simp only [addAt, evM, ih] <;> ring

/-- The value of a collected sum. -/
@[expose] noncomputable def evL (l : List (List ℕ × List ℤ)) (w : ℕ → ℂ) (d : ℂ) : ℂ :=
  (l.map fun a => evC a.2 d * evM a.1 w).sum

theorem evL_insC (m : List ℕ) (c : List ℤ) (w : ℕ → ℂ) (d : ℂ) (p : List (List ℕ × List ℤ)) :
    evL (insC m c p) w d = evC c d * evM m w + evL p w d := by
  induction p with
  | nil => simp [insC, evL]
  | cons a q ih =>
    rw [insC]
    split_ifs with e
    · simp only [evL, List.map_cons, List.sum_cons, e, evC_cadd]; ring
    · simp only [evL, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem evC_zero {c : List ℤ} (h : c.all (fun x => x == 0) = true) (d : ℂ) : evC c d = 0 := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [evC, ih h.2, eq_of_beq h.1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Data} {R : ι → Ray} {ρ : ℝ} {z : ι → ℂ} {i : ι}

/-- The point where the leading parts are evaluated. -/
@[expose] noncomputable def xl (R : ι → Ray) (z : ι → ℂ) (i : ι) : ℕ → ℂ :=
  pt (fun j => (R j).v) (Function.update z i 1)

/-- The leading value of an atom. -/
@[expose] noncomputable def Data.al (S : Data) (R : ι → Ray) (z : ι → ℂ) (i : ι) (a : ℕ) : ℂ :=
  ev (S.lN (R i) a) (xl R z i) / ev (S.lP (R i) (S.at a).2) (xl R z i)

theorem ev_lP (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (k : ℕ) :
    ev (S.lP (R i) k) (xl R z i) = (∏ j, Function.update z i 1 j ^ (R j).oP.getD k 0) *
      S.rP R k (Function.update z i 0) :=
  red_lead hz (fun j => (R j).v) (fun j => (R j).oP.getD k 0) _ fun m hm => g.lo k m hm i

theorem ev_lN (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (a : ℕ) :
    ev (S.lN (R i) a) (xl R z i) = (∏ j, Function.update z i 1 j ^ (R j).oN.getD a 0) *
      S.rN R a (Function.update z i 0) :=
  red_lead hz (fun j => (R j).v) (fun j => (R j).oN.getD a 0) _ fun m hm => g.loN a m hm i

omit [Fintype ι] in
theorem upd_ne (hz : ∀ j, j ≠ i → z j ≠ 0) (j : ι) : Function.update z i 1 j ≠ 0 := by
  rcases eq_or_ne j i with rfl | e
  · simp
  · simpa [Function.update_of_ne e] using hz j e

theorem ev_lP_ne (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    {k : ℕ} (hk : k < S.P.length) : ev (S.lP (R i) k) (xl R z i) ≠ 0 := by
  rw [ev_lP g hz]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (upd_ne hz j))
    (g.ne hk (near_update hn (by simpa using g.h0)))

/-- Powers of the coordinates on the face. -/
theorem prod_face (e : ι → ℤ) : (∏ j, Function.update z i 0 j ^ e j) =
    if e i = 0 then ∏ j, Function.update z i 1 j ^ e j else 0 := by
  rw [prod_update, prod_update, one_zpow, one_mul]
  split_ifs with h
  · simp [h]
  · simp [zero_zpow _ h]

/-- The leading exponent. -/
theorem ex_face (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.2 < S.P.length) :
    ev (exFrac S (R i) l).2 (xl R z i) ≠ 0 ∧
      (l.map fun e => S.rex R e (Function.update z i 0)).sum =
        ev (exFrac S (R i) l).1 (xl R z i) / ev (exFrac S (R i) l).2 (xl R z i) := by
  induction l with
  | nil => simp [exFrac, ev, evM]
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := ih fun e he => hl e (by simp [he])
    have h3 := ev_lP_ne g hz hn (hl e (by simp))
    have e1 : exFrac S (R i) (e :: l) = if (R i).pc e = 0 then
      (pmul (exFrac S (R i) l).1 (S.lP (R i) e.2) ++ pmul (S.lP (R i) e.1) (exFrac S (R i) l).2,
        pmul (exFrac S (R i) l).2 (S.lP (R i) e.2)) else exFrac S (R i) l := rfl
    rw [e1, List.map_cons, List.sum_cons, h2, Data.rex, prod_face]
    split_ifs with h
    · simp only [ev_append, ev_pmul]
      refine ⟨mul_ne_zero h1 h3, ?_⟩
      have h4 : (∏ j, Function.update z i 1 j ^ (R j).pc e) *
          (S.rP R e.1 (Function.update z i 0) / S.rP R e.2 (Function.update z i 0)) =
          ev (S.lP (R i) e.1) (xl R z i) / ev (S.lP (R i) e.2) (xl R z i) := by
        rw [ev_lP g hz, ev_lP g hz, mul_div_mul_comm, ← prod_div_distrib]
        congr 1
        exact prod_congr rfl fun j _ => zpow_sub₀ (upd_ne hz j) _ _
      rw [h4]; field_simp; ring
    · simpa using h1

/-- The value of a representative is the value of the atom. -/
theorem rep_val (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    (l : List ℕ) : ∀ a, S.repOK (R i) a l = true → ∀ k < l.length,
      (S.at (a + k)).2 < S.P.length → (∀ b, l.getD k 0 = b + 1 → (S.at b).2 < S.P.length) →
      S.al R z i (a + k) = match l.getD k 0 with | 0 => 1 | b + 1 => S.al R z i b := by
  induction l with
  | nil => intro a _ k hk; simp at hk
  | cons c l ih =>
    intro a h k hk h1 h2
    cases k with
    | zero =>
      simp only [add_zero, List.getD_cons_zero] at h1 h2 ⊢
      have n1 := ev_lP_ne g hz hn h1
      cases c with
      | zero =>
        simp only [Data.repOK, Bool.and_eq_true] at h
        rw [Data.al, ev_peq h.1, div_self n1]
      | succ b =>
        simp only [Data.repOK, Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.1 with e | e
        · rw [eq_of_beq e]
        · have := ev_peq e (xl R z i)
          rw [ev_pmul, ev_pmul] at this
          simp only [Data.al]
          rw [div_eq_div_iff n1 (ev_lP_ne g hz hn (h2 b rfl)), this]
    | succ k =>
      simp only [List.getD_cons_succ] at h2 ⊢
      rw [show a + (k + 1) = a + 1 + k by ring] at h1 ⊢
      refine ih (a + 1) ?_ k (by simpa using hk) h1 h2
      cases c <;> simp only [Data.repOK, Bool.and_eq_true] at h <;> exact h.2

end QED.ThreeLoopE.ThmR
