/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedMatrix
public import QED.FourLoop.SetOneD.Num.Statement
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Functions which are regular at `d = 4`

`Reg f`: the function `f d s` is analytic near `(4, s)` for all `s > 0`. The class is closed under
the operations of a field, if the denominators do not vanish at `d = 4`, and under derivatives in
`s`. The factors in the denominators of the reduction do not vanish at `d = 4`, `s > 0`.
-/

@[expose] public section

open Filter Set Topology
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- **The function is analytic near `d = 4`**, for all `s > 0`. -/
def Reg (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s₀, 0 < s₀ → AnalyticAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (4, s₀)

section Reg

variable {f g : ℝ → ℝ → ℝ}

theorem Reg.const (c : ℝ) : Reg fun _ _ => c := fun _ _ => analyticAt_const

theorem Reg.fst : Reg fun d _ => d := fun _ _ => analyticAt_fst

theorem Reg.snd : Reg fun _ s => s := fun _ _ => analyticAt_snd

theorem Reg.add (hf : Reg f) (hg : Reg g) : Reg fun d s => f d s + g d s :=
  fun s h => (hf s h).fun_add (hg s h)

theorem Reg.sub (hf : Reg f) (hg : Reg g) : Reg fun d s => f d s - g d s :=
  fun s h => (hf s h).fun_sub (hg s h)

theorem Reg.mul (hf : Reg f) (hg : Reg g) : Reg fun d s => f d s * g d s :=
  fun s h => (hf s h).fun_mul (hg s h)

theorem Reg.pow (hf : Reg f) (n : ℕ) : Reg fun d s => f d s ^ n :=
  fun s h => (hf s h).fun_pow n

theorem Reg.div (hf : Reg f) (hg : Reg g) (h0 : ∀ s, 0 < s → g 4 s ≠ 0) :
    Reg fun d s => f d s / g d s :=
  fun s h => (hf s h).fun_div (hg s h) (h0 s h)

theorem Reg.sum {ι : Type} (S : Finset ι) {f : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ S, Reg (f i)) :
    Reg fun d s => ∑ i ∈ S, f i d s :=
  fun s hs => Finset.analyticAt_fun_sum S fun i hi => h i hi s hs

/-- Near `d = 4` in the sense of the limit is near the point `(4, s)`. -/
theorem prod_le (s₀ : ℝ) : toFour ×ˢ 𝓝 s₀ ≤ 𝓝 ((4, s₀) : ℝ × ℝ) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono (toFour_le.trans nhdsWithin_le_nhds) le_rfl

theorem Reg.tendsto (hf : Reg f) {s₀ : ℝ} (h : 0 < s₀) :
    Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (toFour ×ˢ 𝓝 s₀) (𝓝 (f 4 s₀)) :=
  (hf s₀ h).continuousAt.tendsto.mono_left (prod_le s₀)

theorem Reg.ne (hf : Reg f) (h0 : ∀ s, 0 < s → f 4 s ≠ 0) : Near fun d s => f d s ≠ 0 :=
  fun s₀ h => (hf.tendsto h).eventually_ne (h0 s₀ h)

theorem near_dims : Near fun d s => d ∈ Dims ∧ 0 < s := Near.of_forall fun _ h _ h' => ⟨h, h'⟩

theorem near_ne : Near fun d _ => d - 4 ≠ 0 :=
  near_dims.mono fun _ _ h => by have := h.1.2.1; linarith

theorem Reg.near_analytic (hf : Reg f) :
    Near fun d s => AnalyticAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (d, s) :=
  fun s₀ h => (prod_le s₀) ((hf s₀ h).eventually_analyticAt)

theorem hasDerivAt_snd {d s : ℝ} (h : AnalyticAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (d, s)) :
    HasDerivAt (f d) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (d, s) (0, 1)) s := by
  have h1 : HasDerivAt (fun u : ℝ => ((d, u) : ℝ × ℝ)) (0, 1) s :=
    (hasDerivAt_const s d).prodMk (hasDerivAt_id s)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt s h1

theorem Reg.differentiable (hf : Reg f) : Near fun d s => DifferentiableAt ℝ (f d) s :=
  hf.near_analytic.mono fun _ _ h => (hasDerivAt_snd h).differentiableAt

/-- The derivative with respect to `s`. -/
theorem Reg.deriv (hf : Reg f) : Reg fun d s => deriv (f d) s := by
  intro s₀ h
  have h1 := (hf s₀ h).fderiv
  have h2 : AnalyticAt ℝ (fun p => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p (0, 1)) (4, s₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp h1
  refine h2.congr ?_
  filter_upwards [(hf s₀ h).eventually_analyticAt] with p hp
  exact (hasDerivAt_snd (f := f) (d := p.1) (s := p.2) hp).deriv.symm

end Reg

/-! ### The polynomials -/

theorem reg_ev (r : List ℤ) : Reg fun _ s => ev r s := by
  induction r with
  | nil => exact Reg.const 0
  | cons c r ih => exact (Reg.const (c : ℝ)).add (Reg.snd.mul ih)

theorem reg_pv (p : List (List ℤ)) : Reg fun d s => pv p (d - 4) s := by
  induction p with
  | nil => exact Reg.const 0
  | cons r p ih => exact (reg_ev r).add ((Reg.fst.sub (Reg.const 4)).mul ih)

theorem reg_mon (F : List (List (List ℤ))) (e : List ℕ) : Reg fun d s => mon F e (d - 4) s := by
  induction F generalizing e with
  | nil => exact Reg.const 1
  | cons f F ih =>
    cases e with
    | nil => exact Reg.const 1
    | cons k e => exact ((reg_pv f).pow k).mul (ih e)

theorem reg_evL (l : List (ℕ × ℕ × ℤ)) :
    Reg fun d s => QED.DimReg.GaussCert.evL l (s - 1) (d - 4) := by
  induction l with
  | nil => exact Reg.const 0
  | cons u l ih =>
    exact (((Reg.const (u.2.2 : ℝ)).mul ((Reg.snd.sub (Reg.const 1)).pow _)).mul
      ((Reg.fst.sub (Reg.const 4)).pow _)).add ih

theorem hasDerivAt_ev (r : List ℤ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => s ^ (k + 1) * ev r s) (s ^ k * ev (dFrom (k + 1) r) s) s := by
  induction r generalizing k with
  | nil => simpa [dFrom, ev_nil] using hasDerivAt_const s (0 : ℝ)
  | cons c r ih =>
    have h1 := ((hasDerivAt_pow (k + 1) s).mul_const (c : ℝ)).add (ih (k + 1))
    convert h1 using 1
    · funext s; simp only [ev_cons, Pi.add_apply]; ring
    · simp only [dFrom, ev_cons, Nat.add_sub_cancel]
      push_cast
      ring

theorem hasDerivAt_pv (p : List (List ℤ)) (t s : ℝ) :
    HasDerivAt (pv p t) (pv (dS p) t s) s := by
  induction p with
  | nil => exact hasDerivAt_const s (0 : ℝ)
  | cons r p ih =>
    have h1 : HasDerivAt (ev r) (ev (dFrom 1 r.tail) s) s := by
      cases r with
      | nil => exact hasDerivAt_const s (0 : ℝ)
      | cons c r =>
        have h2 := (hasDerivAt_ev r 0 s).const_add (c : ℝ)
        convert h2 using 1
        · funext s; simp [ev_cons]
        · simp
    exact h1.add (ih.const_mul t)

/-! ### The factors -/

theorem fac_ne {f : List (List ℤ)} (hf : f ∈ fac.tail) {s : ℝ} (hs : 0 < s) : pv f 0 s ≠ 0 := by
  simp only [fac, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h2 := pow_pos hs 2
  have h3 := pow_pos hs 3
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  simp only [pv_cons, pv_nil, ev_cons, ev_nil, zero_mul, add_zero, mul_zero] <;>
  push_cast <;> first | positivity | (intro h; nlinarith)

theorem mon_ne {F : List (List (List ℤ))} {t s : ℝ} (h : ∀ f ∈ F, pv f t s ≠ 0) (e : List ℕ) :
    mon F e t s ≠ 0 := by
  induction F generalizing e with
  | nil => exact one_ne_zero
  | cons f F ih =>
    rw [List.forall_mem_cons] at h
    cases e with
    | nil => exact one_ne_zero
    | cons k e => exact mul_ne_zero (pow_ne_zero _ h.1) (ih h.2 e)

theorem fac_cons : fac = [[], [1]] :: fac.tail := rfl

theorem mon_fac (k : ℕ) (e : List ℕ) (t s : ℝ) :
    mon fac (k :: e) t s = t ^ k * mon fac (0 :: e) t s := by
  rw [fac_cons]
  simp [mon, pv_cons, ev_cons, ev_nil]

theorem mon_fac_ne (e : List ℕ) {s : ℝ} (hs : 0 < s) : mon fac (0 :: e) 0 s ≠ 0 := by
  rw [fac_cons]
  change _ ^ 0 * mon fac.tail e 0 s ≠ 0
  rw [pow_zero, one_mul]
  exact mon_ne (fun f hf => fac_ne hf hs) e

/-- The entry has no power of `t` in the denominator. -/
def Ent.plain (E : Ent) : Bool := E.exp.headD 0 == 0 && E.con != 0

theorem Ent.reg {E : Ent} (h : E.plain = true) : Reg fun d s => E.val fac (d - 4) s := by
  obtain ⟨n, c, e⟩ := E
  simp only [Ent.plain, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have h0 : (c : ℝ) ≠ 0 := by exact_mod_cast h.2
  refine (reg_pv n).div ((Reg.const (c : ℝ)).mul (reg_mon fac e)) fun s hs => mul_ne_zero h0 ?_
  rw [sub_self]
  rcases e with _ | ⟨k, e⟩
  · rw [mon_nil]; exact one_ne_zero
  · obtain rfl : k = 0 := h.1
    exact mon_fac_ne e hs

end QED.FourLoop.QuenchedLoop.Num.Red
