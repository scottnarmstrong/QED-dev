/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRSound
public import QED.ThreeLoopE.SetEThmRA2
public import QED.ThreeLoopE.SetEThmRA2a
public import QED.ThreeLoopE.SetEThmRA2b
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The glued density of `a₂` from its two parts

`tval_ren`: the value of a term whose numerator is a renamed numerator of another term.
`dens_glue`: `A2.data` is `A2a.data` plus `(1 + α₅)⁻²` times `A2b.data` in the first four
parameters.
-/

public section

namespace QED.ThreeLoopE.ThmR

/-- **A renamed term.** The coefficients are changed by `g`, the monomials by `f`. -/
theorem tval_ren {S S' : Data} {X X' : Term} {x x' : ℕ → ℂ} {d c γ : ℂ} (g : List ℤ → List ℤ)
    (f : List (ℕ × ℕ) → List (ℕ × ℕ)) (hN : X'.num = X.num.map fun m => (g m.1, f m.2))
    (hg : ∀ a, evC (g a) d = γ * evC a d)
    (hA : ∀ m ∈ X.num, S'.evA (f m.2) x' = c * S.evA m.2 x)
    (hU : ev (S'.p X'.u) x' = ev (S.p X.u) x)
    (hE : (X'.ex.map fun e => ev (S'.p e.1) x' / ev (S'.p e.2) x') =
      X.ex.map fun e => ev (S.p e.1) x / ev (S.p e.2) x) :
    S'.tval X' d x' = γ * c * S.tval X d x := by
  have h : (X'.num.map fun m => evC m.1 d * S'.evA m.2 x').sum =
      γ * c * (X.num.map fun m => evC m.1 d * S.evA m.2 x).sum := by
    rw [hN, List.map_map, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun m hm => ?_)
    simp only [Function.comp_apply, hg, hA m hm]; ring
  rw [Data.tval, Data.tval, h, hU, hE]; ring

namespace A2

/-- The numbers of the polynomials of `A2b.data` in `A2.data`. -/
@[expose] def pP : List ℕ := [13, 14, 17, 18, 3, 4, 19, 5, 6]

/-- The numbers of the atoms of `A2b.data` in `A2.data`. -/
@[expose] def pA : List ℕ := [11, 12, 13, 14, 6, 15]

/-- Insertion of a power of an atom, ordered by the atoms. -/
@[expose] def sIns (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: l => if p.1 ≤ q.1 then p :: q :: l else q :: sIns p l

theorem sIns_perm (p : ℕ × ℕ) : ∀ l, (sIns p l).Perm (p :: l)
  | [] => .refl _
  | q :: l => by
    rw [sIns]; split_ifs
    · exact .refl _
    · exact ((sIns_perm p l).cons q).trans (.swap _ _ _)

/-- A monomial of `A2b.data` in `A2.data`; the last atom `1 / α₃` becomes `1 / α₅`. -/
@[expose] def ren (m : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let r := fun m : List (ℕ × ℕ) => m.map fun p => (pA.getD p.1 0, p.2)
  if m.getLast? = some (6, 1) then r m.dropLast ++ [(9, 2), (16, 1)] else r m ++ [(9, 2), (10, 1)]

theorem p_a : ∀ k < 13, data.p k = A2a.data.p k := by decide +kernel
theorem at_a : ∀ a < 9, data.at a = A2a.data.at a := by decide +kernel
theorem u_a : ∀ k < 3, (data.tm k).u = (A2a.data.tm k).u := by decide +kernel
theorem ex_a : ∀ k < 3, (data.tm k).ex = (A2a.data.tm k).ex := by decide +kernel
theorem num_a : ∀ k < 3, (data.tm k).num = (A2a.data.tm k).num := by decide +kernel
theorem den_a : ∀ a < 9, (A2a.data.at a).2 < 13 := by decide +kernel
theorem small_a : ∀ k < 3, (A2a.data.tm k).u < 13 ∧
    ((A2a.data.tm k).ex.all fun e => Nat.blt e.1 13 && Nat.blt e.2 13) = true ∧
    ((A2a.data.tm k).num.all fun m => m.2.all fun p => Nat.blt p.1 9) = true := by decide +kernel

/-- A polynomial in four variables as one in five variables. -/
@[expose] def up (p : Poly) : Poly := p.map fun m => (m.1 ++ [0], m.2)

theorem p_b : ∀ k < 9, data.p (pP.getD k 0) = up (A2b.data.p k) := by decide +kernel
theorem at_b : ∀ a < 6, data.at (pA.getD a 0) =
    (up (A2b.data.at a).1, pP.getD (A2b.data.at a).2 0) := by decide +kernel
theorem u_b : ∀ k < 7, (data.tm (3 + k)).u = pP.getD (A2b.data.tm k).u 0 := by decide +kernel
theorem ex_b : ∀ k < 7, (data.tm (3 + k)).ex =
    (A2b.data.tm k).ex.map fun e => (pP.getD e.1 0, pP.getD e.2 0) := by decide +kernel
theorem den_b : ∀ a < 6, (A2b.data.at a).2 < 9 := by decide +kernel
theorem small_b : ∀ k < 7, (A2b.data.tm k).u < 9 ∧
    ((A2b.data.tm k).ex.all fun e => Nat.blt e.1 9 && Nat.blt e.2 9) = true := by decide +kernel

/-- The numerators of the second part. -/
theorem num_b : ∀ k < 7, (data.tm (3 + k)).num =
    (A2b.data.tm k).num.map fun m => (m.1, (ren m.2).foldr sIns []) := by decide +kernel

/-- The atom `1 / α₃` occurs at most once, as last factor. -/
theorem last_b : ∀ k < 7, ((A2b.data.tm k).num.all fun m =>
    if m.2.getLast? = some (6, 1) then m.2.dropLast.all fun p => Nat.blt p.1 6
      else m.2.all fun p => Nat.blt p.1 6) = true := by decide +kernel

theorem ev_up {x y : ℕ → ℂ} (h : ∀ i < 4, x i = y i) {p : Poly}
    (hp : (p.all fun m => m.1.length == 4) = true) : ev (up p) x = ev p y := by
  simp only [ev, up, List.map_map]
  refine congrArg _ (List.map_congr_left fun m hm => ?_)
  have h1 := eq_of_beq (List.all_eq_true.1 hp m hm)
  obtain ⟨l, c⟩ := m
  match l, h1 with
  | [a, b, u, v], _ =>
    simp [evM, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

theorem len_p : ∀ k < 9, ((A2b.data.p k).all fun m => m.1.length == 4) = true := by decide +kernel
theorem len_at : ∀ a < 6, ((A2b.data.at a).1.all fun m => m.1.length == 4) = true := by
  decide +kernel

variable {α : Fin 5 → ℝ}

theorem tval_a (d : ℂ) (x : ℕ → ℂ) {k : ℕ} (hk : k < 3) :
    data.tval (data.tm k) d x = A2a.data.tval (A2a.data.tm k) d x := by
  obtain ⟨h1, h2, h3⟩ := small_a k hk
  simp only [List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at h2 h3
  have h := tval_ren (S := A2a.data) (S' := data) (x := x) (x' := x) (d := d) (c := 1) (γ := 1)
    id id (X := A2a.data.tm k) (X' := data.tm k) (by simp [num_a k hk]) (by simp)
    (fun m hm => ?_) (by rw [u_a k hk, p_a _ h1]) ?_
  · rw [h, one_mul, one_mul]
  · rw [one_mul]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    have h4 := h3 m hm p hp
    rw [at_a _ h4, p_a _ (den_a _ h4)]
  · rw [ex_a k hk]
    exact List.map_congr_left fun e he => by rw [p_a _ (h2 e he).1, p_a _ (h2 e he).2]

theorem tval_b (d : ℂ) (h : ∀ i, 0 < α i) {k : ℕ} (hk : k < 7) :
    data.tval (data.tm (3 + k)) d (ext α) = (α 2 / α 4 * (1 + (α 4 : ℂ))⁻¹ ^ 2 : ℂ) *
      A2b.data.tval (A2b.data.tm k) d (ext ![α 0, α 1, α 2, α 3]) := by
  obtain ⟨h1, h2⟩ := small_b k hk
  simp only [List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at h2
  set β : Fin 4 → ℝ := ![α 0, α 1, α 2, α 3]
  have hx : ∀ i < 4, ext α i = ext β i := fun i hi => by
    interval_cases i <;> simp [ext, β]
  have hp : ∀ k < 9, ev (data.p (pP.getD k 0)) (ext α) = ev (A2b.data.p k) (ext β) := fun k hk => by
    rw [p_b k hk, ev_up hx (len_p k hk)]
  have h0 : (α 2 : ℂ) ≠ 0 := mod_cast (h 2).ne'
  have h5 : (α 4 : ℂ) ≠ 0 := mod_cast (h 4).ne'
  have h6 : (1 + α 4 : ℂ) ≠ 0 := mod_cast (add_pos one_pos (h 4)).ne'
  have v9 : ev (data.at 9).1 (ext α) / ev (data.p (data.at 9).2) (ext α) = (1 + (α 4 : ℂ))⁻¹ := by
    simp [data, atms, polys, Data.at, Data.p, ev, evM, ext]
  have v10 : ev (data.at 10).1 (ext α) / ev (data.p (data.at 10).2) (ext α) = α 2 / α 4 := by
    simp [data, atms, polys, Data.at, Data.p, ev, evM, ext]
  have v16 : ev (data.at 16).1 (ext α) / ev (data.p (data.at 16).2) (ext α) = (α 4 : ℂ)⁻¹ := by
    simp [data, atms, polys, Data.at, Data.p, ev, evM, ext]
  have w6 : ev (A2b.data.at 6).1 (ext β) / ev (A2b.data.p (A2b.data.at 6).2) (ext β) =
      (α 2 : ℂ)⁻¹ := by
    simp [A2b.data, A2b.atms, A2b.polys, Data.at, Data.p, ev, evM, ext, β]
  have hr : ∀ m : List (ℕ × ℕ), (∀ p ∈ m, p.1 < 6) →
      data.evA (m.map fun p => (pA.getD p.1 0, p.2)) (ext α) = A2b.data.evA m (ext β) :=
    fun m hm => by
      rw [Data.evA, List.map_map]
      refine congrArg _ (List.map_congr_left fun p hq => ?_)
      have h7 := hm p hq
      simp only [Function.comp_apply]
      rw [at_b _ h7, hp _ (den_b _ h7), ev_up hx (len_at _ h7)]
  have happ : ∀ (S : Data) (l m : List (ℕ × ℕ)) (x : ℕ → ℂ),
      S.evA (l ++ m) x = S.evA l x * S.evA m x := fun S l m x => by simp [Data.evA]
  have hs : ∀ m, data.evA (m.foldr sIns []) (ext α) = data.evA m (ext α) := fun m => by
    have h7 : (m.foldr sIns []).Perm m := by
      induction m with
      | nil => exact .refl _
      | cons p m ih => exact (sIns_perm p _).trans (ih.cons p)
    exact (h7.map _).prod_eq
  have h := tval_ren (S := A2b.data) (S' := data) (x := ext β) (x' := ext α) (d := d) (γ := 1)
    (c := α 2 / α 4 * (1 + (α 4 : ℂ))⁻¹ ^ 2) id (fun m => (ren m).foldr sIns [])
    (num_b k hk) (by simp) (fun m hm => ?_) (by rw [u_b k hk, hp _ h1]) ?_
  · rw [h, one_mul]
  · have h7 := List.all_eq_true.1 (last_b k hk) m hm
    rw [hs, ren]
    split_ifs at h7 ⊢ with h8
    · simp only [List.all_eq_true, Nat.blt_eq] at h7
      have h9 : m.2 = m.2.dropLast ++ [(6, 1)] := (List.dropLast_append_getLast? _ h8).symm
      conv_rhs => rw [h9, happ]
      rw [happ, hr _ h7]
      simp only [Data.evA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, v9, v16, w6]
      field_simp
    · simp only [List.all_eq_true, Nat.blt_eq] at h7
      rw [happ, hr _ h7]
      simp only [Data.evA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, v9, v10]
      ring
  · rw [ex_b k hk, List.map_map]
    exact List.map_congr_left fun e he => by
      simp only [Function.comp_apply]; rw [hp _ (h2 e he).1, hp _ (h2 e he).2]

/-- **The glued density of `a₂`** is the density of f2a plus `(1 + α₅)⁻²` times the density of f2b
minus the product, in the first four parameters. -/
theorem dens_glue (d : ℂ) (h : ∀ i, 0 < α i) : data.dens d α =
    A2a.data.dens d α + (1 + (α 4 : ℂ))⁻¹ ^ 2 * A2b.data.dens d ![α 0, α 1, α 2, α 3] := by
  have t1 : data.terms = (List.range 3).map data.tm ++
      (List.range 7).map fun k => data.tm (3 + k) := rfl
  have t2 : A2a.data.terms = (List.range 3).map A2a.data.tm := rfl
  have t3 : A2b.data.terms = (List.range 7).map A2b.data.tm := rfl
  have h5 : (α 4 : ℂ) ≠ 0 := mod_cast (h 4).ne'
  rw [Data.dens, Data.dens, Data.dens, t1, t2, t3, List.map_append, List.sum_append, List.map_map,
    List.map_map, List.map_map, List.map_map, mul_add]
  have e1 : (List.range 3).map ((fun X => data.tval X d (ext α)) ∘ data.tm) =
      (List.range 3).map ((fun X => A2a.data.tval X d (ext α)) ∘ A2a.data.tm) :=
    List.map_congr_left fun k hk => tval_a d _ (List.mem_range.1 hk)
  have e2 : (List.range 7).map ((fun X => data.tval X d (ext α)) ∘ fun k => data.tm (3 + k)) =
      (List.range 7).map fun k => (α 2 / α 4 * (1 + (α 4 : ℂ))⁻¹ ^ 2 : ℂ) *
        ((fun X => A2b.data.tval X d (ext ![α 0, α 1, α 2, α 3])) ∘ A2b.data.tm) k :=
    List.map_congr_left fun k hk => tval_b d h (List.mem_range.1 hk)
  rw [e1, e2, List.sum_map_mul_left]
  refine congrArg₂ _ rfl ?_
  have e3 : (∏ i : Fin 5, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) * (α 2 / α 4) =
      ∏ i : Fin 4, ((![α 0, α 1, α 2, α 3] i : ℝ) : ℂ) ^ (A2b.data.nu.getD i 0 - 1) := by
    simp [Fin.prod_univ_succ, data, A2b.data]
    field_simp
  rw [← e3]; ring

end A2

end QED.ThreeLoopE.ThmR
