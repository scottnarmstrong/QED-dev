/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRDefs
public import QED.ThreeLoopE.SetEThmRSchwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials in the coordinates of a cone

On a cone with rays `v j` the parameters are `pt v z i = ∏ j, z j ^ (v j) i`. A polynomial is a
monomial in `z` times its reduced form `red`, a polynomial in `z`. If all coefficients are positive
and one monomial is minimal on all rays, the reduced form is close to a positive number.
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

variable {ι : Type*} [Fintype ι]

/-- The parameters as monomials in the coordinates of the cone. -/
@[expose] noncomputable def pt (v : ι → List ℤ) (z : ι → ℂ) (i : ℕ) : ℂ :=
  ∏ j, z j ^ (v j).getD i 0

/-- The reduced form of a polynomial; `o` are the orders on the rays. -/
@[expose] noncomputable def red (v : ι → List ℤ) (o : ι → ℤ) (p : Poly) (z : ι → ℂ) : ℂ :=
  (p.map fun m => (m.2 : ℂ) * ∏ j, z j ^ (idot m.1 (v j) - o j)).sum

/-- The sum of the absolute values of the coefficients. -/
@[expose] def cs (p : Poly) : ℝ := (p.map fun m => |(m.2 : ℝ)|).sum

theorem cs_nonneg (p : Poly) : 0 ≤ cs p :=
  List.sum_nonneg fun x hx => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _

theorem cs_cons (m : List ℕ × ℤ) (p : Poly) : cs (m :: p) = |(m.2 : ℝ)| + cs p := by simp [cs]

theorem idot_cons (a : ℕ) (m : List ℕ) (l : List ℤ) :
    idot (a :: m) l = a * l.getD 0 0 + idot m l.tail := by
  cases l with
  | nil => cases m <;> simp [idot]
  | cons b l => simp [idot]

theorem evM_pt {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) (m : List ℕ) :
    ∀ v : ι → List ℤ, evM m (pt v z) = ∏ j, z j ^ idot m (v j) := by
  induction m with
  | nil => intro v; simp [evM, idot]
  | cons a m ih =>
    intro v
    have e : (fun i => pt v z (i + 1)) = pt (fun j => (v j).tail) z := by
      funext i; simp only [pt]
      exact prod_congr rfl fun j _ => by cases v j <;> simp
    rw [evM, e, ih, pt, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [idot_cons, zpow_add₀ (hz j), mul_comm (a : ℤ), zpow_mul, zpow_natCast]

theorem ev_pt {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) (v : ι → List ℤ) (o : ι → ℤ) (p : Poly) :
    ev p (pt v z) = (∏ j, z j ^ o j) * red v o p z := by
  rw [ev, red, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [evM_pt hz, mul_left_comm, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ => by rw [← zpow_add₀ (hz j)]; congr 1; ring

section near

variable {ρ : ℝ} {h : ρ ≤ 1} {z : ι → ℂ} {v : ι → List ℤ} {o : ι → ℤ} {p : Poly}

theorem mon_near (hz : ∀ j, z j ∈ near ρ h) {e : ι → ℤ} (he : ∀ j, 0 ≤ e j) :
    ∏ j, z j ^ e j ∈ near ρ h := prod_mem fun j _ => near_zpow (hz j) (he j)

theorem norm_red_le (hz : ∀ j, z j ∈ near ρ h) (lo : ∀ m ∈ p, ∀ j, o j ≤ idot m.1 (v j)) :
    ‖red v o p z‖ ≤ cs p := by
  induction p with
  | nil => simp [red, cs]
  | cons m p ih =>
    have h1 := norm_le_of_near (mon_near hz (e := fun j => idot m.1 (v j) - o j)
      fun j => sub_nonneg.2 (lo m (by simp) j))
    have h2 := ih fun m hm => lo m (by simp [hm])
    rw [cs_cons, red, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ h2)
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem re_red_ge (h0 : 0 ≤ ρ) (hz : ∀ j, z j ∈ near ρ h)
    (lo : ∀ m ∈ p, ∀ j, o j ≤ idot m.1 (v j)) (pos : ∀ m ∈ p, 0 < m.2) :
    -(ρ * cs p) ≤ (red v o p z).re ∧ |(red v o p z).im| ≤ ρ * cs p := by
  induction p with
  | nil => simp [red, cs]
  | cons m p ih =>
    obtain ⟨h1, h2⟩ := re_of_near h0 (mon_near hz (e := fun j => idot m.1 (v j) - o j)
      fun j => sub_nonneg.2 (lo m (by simp) j))
    obtain ⟨h3, h4⟩ := ih (fun m hm => lo m (by simp [hm])) fun m hm => pos m (by simp [hm])
    have hm : (0 : ℝ) < m.2 := by exact_mod_cast pos m (by simp)
    rw [cs_cons, abs_of_pos hm, red, List.map_cons, List.sum_cons, ← red]
    set w := ∏ j, z j ^ (idot m.1 (v j) - o j)
    have e1 : ((m.2 : ℂ) * w).re = m.2 * w.re := by
      rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    have e2 : ((m.2 : ℂ) * w).im = m.2 * w.im := by
      rw [← Complex.ofReal_intCast, Complex.im_ofReal_mul]
    rw [Complex.add_re, Complex.add_im, e1, e2]
    refine ⟨by nlinarith, (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_of_pos hm]
    nlinarith

theorem red_append (p q : Poly) : red v o (p ++ q) z = red v o p z + red v o q z := by simp [red]

/-- **The reduced form is a unit.** -/
theorem red_unit (h0 : 0 ≤ ρ) (hz : ∀ j, z j ∈ near ρ h)
    (lo : ∀ m ∈ p, ∀ j, o j ≤ idot m.1 (v j)) (pos : ∀ m ∈ p, 0 < m.2)
    (mn : ∃ m ∈ p, ∀ j, idot m.1 (v j) = o j) (hρ : ρ * cs p ≤ 1 / 4) :
    3 / 4 ≤ (red v o p z).re ∧ |(red v o p z).im| ≤ 1 / 4 := by
  refine ⟨?_, (re_red_ge h0 hz lo pos).2.trans hρ⟩
  obtain ⟨m, hm, e⟩ := mn
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  have ha := (re_red_ge h0 hz (fun m hm => lo m (by simp [hm])) fun m hm => pos m (by simp [hm]) :
    -(ρ * cs a) ≤ (red v o a z).re ∧ _).1
  have hb := (re_red_ge h0 hz (fun m hm => lo m (by simp [hm])) fun m hm => pos m (by simp [hm]) :
    -(ρ * cs b) ≤ (red v o b z).re ∧ _).1
  have e1 : cs (a ++ m :: b) = cs a + (|(m.2 : ℝ)| + cs b) := by simp [cs]
  have e2 : red v o (m :: b) z = (m.2 : ℂ) + red v o b z := by simp [red, e]
  have e3 : (1 : ℝ) ≤ m.2 := by exact_mod_cast pos m (by simp)
  rw [e1] at hρ
  rw [red_append, e2, Complex.add_re, Complex.add_re, Complex.intCast_re]
  nlinarith [mul_nonneg h0 (abs_nonneg (m.2 : ℝ))]

end near

variable [DecidableEq ι]

theorem prod_update {z : ι → ℂ} {i : ι} {w : ℂ} (e : ι → ℤ) :
    ∏ j, Function.update z i w j ^ e j = w ^ e i * ∏ j ∈ univ.erase i, z j ^ e j := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem diff_mon {z : ι → ℂ} {i : ι} {e : ι → ℤ} (he : 0 ≤ e i) :
    Differentiable ℂ fun w => ∏ j, Function.update z i w j ^ e j := by
  simp_rw [prod_update]
  exact fun w => ((differentiableAt_zpow.2 (Or.inr he)).mul_const _)

theorem diff_red {z : ι → ℂ} {i : ι} {v : ι → List ℤ} {o : ι → ℤ} {p : Poly}
    (lo : ∀ m ∈ p, o i ≤ idot m.1 (v i)) :
    Differentiable ℂ fun w => red v o p (Function.update z i w) := by
  induction p with
  | nil => simp [red]
  | cons m p ih =>
    simp only [red, List.map_cons, List.sum_cons]
    exact ((diff_mon (e := fun j => idot m.1 (v j) - o j)
      (sub_nonneg.2 (lo m (by simp)))).const_mul _).add (ih fun m hm => lo m (by simp [hm]))

/-- **The leading part.** At `z i = 0` the reduced form is the leading part on the ray `i`. -/
theorem red_lead {z : ι → ℂ} {i : ι} (hz : ∀ j ≠ i, z j ≠ 0) (v : ι → List ℤ) (o : ι → ℤ)
    (p : Poly) (lo : ∀ m ∈ p, o i ≤ idot m.1 (v i)) :
    ev (lead (v i) (o i) p) (pt v (Function.update z i 1)) =
      (∏ j, Function.update z i 1 j ^ o j) * red v o p (Function.update z i 0) := by
  have h1 : ∀ j, Function.update z i 1 j ≠ 0 := fun j => by
    rcases eq_or_ne j i with rfl | e
    · simp
    · simpa [Function.update_of_ne e] using hz j e
  rw [ev_pt h1 v o]
  congr 1
  induction p with
  | nil => simp [lead, red]
  | cons m p ih =>
    have ih := ih fun m hm => lo m (by simp [hm])
    have h2 := lo m (by simp)
    simp only [red, lead, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    rcases h2.eq_or_lt with e | e
    · rw [List.filter_cons_of_pos (by simp [e]), List.map_cons, List.sum_cons, prod_update,
        prod_update, ← e]
      simp
    · rw [List.filter_cons_of_neg (by simp [e.ne']), prod_update,
        zero_zpow _ (sub_pos.2 e).ne']
      simp

end QED.ThreeLoopE.ThmR
