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
  | cons a p ih =>
    simp only [ev, pneg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring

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
  | zero =>
    intro l x
    cases l with
    | nil => simp [addAt, evM]
    | cons a l => simp only [addAt, evM]; ring
  | succ i ih => intro l x; cases l <;> (simp only [addAt, evM, ih]; ring)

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Data} {R : ι → Ray}
  {σ : ι → ℕ} {ρ : ℝ} {z : ι → ℂ} {i : ι}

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
    (hA : ∀ a, (S.at a).2 < S.P.length) (l : List ℕ) :
    ∀ a, S.repOK (R i) a l = true → ∀ k < l.length,
      S.al R z i (a + k) = match l.getD k 0 with | 0 => 1 | b + 1 => S.al R z i b := by
  induction l with
  | nil => intro a _ k hk; simp at hk
  | cons c l ih =>
    intro a h k hk
    cases k with
    | zero =>
      simp only [add_zero, List.getD_cons_zero]
      have n1 := ev_lP_ne g hz hn (hA a)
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
          rw [div_eq_div_iff n1 (ev_lP_ne g hz hn (hA b)), this]
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [show a + (k + 1) = a + 1 + k by ring]
      refine ih (a + 1) ?_ k (by simpa using hk)
      cases c <;> simp only [Data.repOK, Bool.and_eq_true] at h <;> exact h.2

/-- The product of leading atoms, in the representatives. -/
theorem sym_val (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true)
    (m : List (ℕ × ℕ)) (h : ∀ p ∈ m, p.1 < (R i).rep.length) :
    (m.map fun p => S.al R z i p.1 ^ p.2).prod = evM (symM (R i) m) (S.al R z i) := by
  induction m with
  | nil => simp [symM, evM]
  | cons p m ih =>
    have h1 := rep_val g hz hn hA _ 0 hr p.1 (h p (by simp))
    rw [zero_add] at h1
    rw [List.map_cons, List.prod_cons, ih fun q hq => h q (by simp [hq]), h1]
    simp only [symM, List.foldr_cons]
    cases (R i).rep.getD p.1 0 with
    | zero => simp
    | succ b => simp only [evM_addAt]

/-- The numerator on the face: only the monomials of order `-σ i` remain. -/
theorem num_face (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true) (X : Term)
    (hX : ∀ m ∈ X.num, ∀ p ∈ m.2, p.1 < (R i).rep.length) (d : ℂ) :
    (X.num.map fun m => evC m.1 d * S.rmon R σ X m.2 (Function.update z i 0)).sum =
      (∏ j, Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * (R j).oP.getD X.u 0 + σ j)) *
        ((S.crit (R i) (σ i) X).map fun m => evC m.1 d * evM (symM (R i) m.2) (S.al R z i)).sum := by
  have one : ∀ m : List (ℕ × ℕ), (∀ p ∈ m, p.1 < (R i).rep.length) →
      S.rmon R σ X m (Function.update z i 0) = if S.oM (R i) X m + σ i = 0 then
        (∏ j, Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * (R j).oP.getD X.u 0 + σ j)) *
          evM (symM (R i) m) (S.al R z i) else 0 := by
    intro m hm
    rw [Data.rmon, prod_face fun j => S.oM (R j) X m + σ j]
    split_ifs with h
    · rw [prod_shift (upd_ne hz), prod_shift (upd_ne hz), mul_assoc, mul_assoc,
        mon_split (upd_ne hz) X m (fun a => S.rN R a _) fun k => S.rP R k _, ← sym_val g hz hn hA hr m hm]
      congr 3
      refine List.map_congr_left fun p _ => ?_
      rw [Data.al, ev_lP g hz, ev_lN g hz]
    · rw [zero_mul]
  rw [Data.crit]
  generalize X.num = l at hX
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons, List.sum_cons, ih fun m hm => hX m (by simp [hm]), one _ (hX m (by simp))]
    by_cases h : S.oM (R i) X m.2 + σ i = 0
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, ite_eq_left h]; ring
    · rw [List.filter_cons_of_neg (by simp [h]), ite_eq_right h]; ring

/-- The common factor of a class on the face. -/
theorem same_face (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    {X Y : Term} (h : S.sameExp (R i) X Y = true) (hX : ∀ e ∈ X.ex, e.2 < S.P.length)
    (hY : ∀ e ∈ Y.ex, e.2 < S.P.length)
    (hκ : ∀ j, (R j).oP.getD X.u 0 = (R j).oP.getD Y.u 0) :
    S.rP R X.u (Function.update z i 0) = S.rP R Y.u (Function.update z i 0) ∧
      (X.ex.map fun e => S.rex R e (Function.update z i 0)).sum =
        (Y.ex.map fun e => S.rex R e (Function.update z i 0)).sum := by
  simp only [Data.sameExp, Bool.and_eq_true] at h
  have h4 := ev_peq h.1 (xl R z i)
  rw [ev_lP g hz, ev_lP g hz] at h4
  simp only [hκ] at h4
  have h5 := ev_peq h.2 (xl R z i)
  rw [ev_pmul, ev_pmul] at h5
  obtain ⟨n1, e1⟩ := ex_face g hz hn _ hX
  obtain ⟨n2, e2⟩ := ex_face g hz hn _ hY
  exact ⟨mul_left_cancel₀ (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (upd_ne hz j)) h4,
    by rw [e1, e2, (div_eq_div_iff n1 n2).2 h5]⟩

/-- **(V) implies vanishing**, for one class. -/
theorem class_van (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)
    (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true) (c : List ℕ)
    (hc : S.classOK (R i) (σ i) c = true) (hw : ∀ k ∈ c, (∀ e ∈ (S.tm k).ex, e.2 < S.P.length) ∧
      ∀ m ∈ (S.tm k).num, ∀ p ∈ m.2, p.1 < (R i).rep.length)
    (κ : ι → ℤ) (hκ : ∀ k ∈ c, ∀ j, (R j).oP.getD (S.tm k).u 0 = κ j) (d : ℂ) :
    (c.map fun k => S.rtm R σ (S.tm k) d (Function.update z i 0)).sum = 0 := by
  set W := ∏ j, Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * κ j + σ j)
  set M : ℕ → ℂ := fun k => ((S.crit (R i) (σ i) (S.tm k)).map fun m =>
    evC m.1 d * evM (symM (R i) m.2) (S.al R z i)).sum
  have num : ∀ k ∈ c, ((S.tm k).num.map fun m =>
      evC m.1 d * S.rmon R σ (S.tm k) m.2 (Function.update z i 0)).sum = W * M k := fun k hk => by
    rw [num_face g hz hn hA hr _ (hw k hk).2]; simp only [hκ k hk, W, M]
  rw [Data.classOK, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with h | ⟨h1, h2⟩
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have h3 : M k = 0 := by simp [M, List.isEmpty_iff.1 (List.all_eq_true.1 h k hk)]
    rw [Data.rtm, num k hk, h3]; ring
  cases c with
  | nil => simp
  | cons k₀ c =>
    have k0 : k₀ ∈ k₀ :: c := by simp
    have same : ∀ k ∈ k₀ :: c, S.rtm R σ (S.tm k) d (Function.update z i 0) = W *
        S.rP R (S.tm k₀).u (Function.update z i 0) ^ (-d / 2) *
        Complex.exp (-((S.tm k₀).ex.map fun e => S.rex R e (Function.update z i 0)).sum) * M k := by
      intro k hk
      obtain ⟨e1, e2⟩ := same_face g hz hn (List.all_eq_true.1 h1 k hk) (hw k hk).1 (hw k₀ k0).1
        fun j => (hκ k hk j).trans (hκ k₀ k0 j).symm
      rw [Data.rtm, num k hk, e1, e2, List.headD_cons]; ring
    have fold : ∀ l : List (List ℤ × List (ℕ × ℕ)),
        evL (l.foldr (fun m p => insC (symM (R i) m.2) m.1 p) []) (S.al R z i) d =
          (l.map fun m => evC m.1 d * evM (symM (R i) m.2) (S.al R z i)).sum := by
      intro l
      induction l with
      | nil => simp [evL]
      | cons m l ih => rw [List.foldr_cons, evL_insC, ih]; simp
    have flat : ∀ l : List ℕ, (l.map M).sum = ((l.flatMap fun k => S.crit (R i) (σ i) (S.tm k)).map
        fun m => evC m.1 d * evM (symM (R i) m.2) (S.al R z i)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih => simp [ih, M]
    rw [List.map_congr_left same, List.sum_map_mul_left, flat, ← fold, evL]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun y hy => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    rw [evC_zero (List.all_eq_true.1 h2 a ha), zero_mul]

end QED.ThreeLoopE.ThmR
