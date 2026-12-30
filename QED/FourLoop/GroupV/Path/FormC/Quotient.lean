/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Denominator
public import QED.FourLoop.GroupV.Path.Change
public import QED.FourLoop.SetThree.Num.Statement
public import QED.FourLoop.GroupV.Path.MatrixCoefficients
import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# Limits of row terms

For a good denominator, its dimension factors account for its full generic pole.
The fifth power of the dimension shift cancels an error times a supported integral.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Pol2 ev py)
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

noncomputable section

/-- A complex-valued function of the dimension and path parameter. -/
abbrev Fn := ℝ → ℝ → ℂ

def shift (d : ℝ) : ℂ := (d : ℂ) - 4

def atDZ (p : Pol2) : Fn := fun d z => ev (z : ℂ) (shift d) p

/-- The integral with the given packed label in the path problem. -/
def integral (k : ℕ) : Fn := fun d z => prob.packVal 14 d z k

/-- Check the sector and the three label digits used for the integral pole bound. -/
def safe (k : ℕ) : Bool :=
  k / 16 ^ 14 < 17 && (List.range 3).all fun i => dgt k (11 + i) ≤ 6

/-- For path parameters in `(0, 1)` outside a finite set, the difference tends to zero. -/
def Near (f g : Fn) : Prop :=
  GenZ fun z => Tendsto (fun d => f d z - g d z) toFour (𝓝 0)

/-- Check a positive integer and a nonzero value at `d = 4`, `z = 2 ^ 17` for every
factor other than index 20. -/
def Den.good (A : Bank) (D : Den) : Bool :=
  0 < D.k && D.ids.all fun i => i == 20 || factorValueAt A.f 17 i != 0

def ratio (A : Bank) (p : Pol2) (D : Den) : Fn :=
  fun d z => atDZ p d z / atDZ (D.pol A) d z

theorem times_good {A : Bank} {D E : Den} (hD : D.good A = true) (hE : E.good A = true) :
    (D.times E).good A = true := by
  simp only [Den.good, Bool.and_eq_true, decide_eq_true_eq, Den.times, List.all_append] at *
  exact ⟨decide_eq_true (Nat.mul_pos hD.1 hE.1), hD.2, hE.2⟩

theorem split_scale {A : Bank} {D : Den} (hd : D.good A = true) :
    ∃ R : Pol2, D.pol A = py ^ D.pole * R ∧ R.coeff 0 ≠ 0 := by
  obtain ⟨k, L⟩ := D
  induction L with
  | nil =>
    have h : 0 < k := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).1
    refine ⟨k, by simp [Den.pol, Den.pole], ?_⟩
    simp [h.ne']
  | cons i L ih =>
    simp only [Den.good, List.all_cons, Bool.and_eq_true] at hd
    obtain ⟨R, hR, hr⟩ := ih (Bool.and_eq_true_iff.mpr ⟨hd.1, hd.2.2⟩)
    have he : (Den.mk k (i :: L)).pol A = (A.f i).pol * (Den.mk k L).pol A := by
      simp only [Den.pol, List.map_cons, List.prod_cons]
      ac_rfl
    rw [he, hR]
    by_cases hi : i = 20
    · subst i
      exact ⟨R, by simp [Den.pole, A.dim, pow_succ', mul_assoc], hr⟩
    · have hn : (A.f i).pol.coeff 0 ≠ 0 := by
        have hv := hd.2.1
        simp [hi, factorValueAt_eq] at hv
        intro h
        simp [h] at hv
      refine ⟨(A.f i).pol * R, ?_, by
        change Polynomial.constantCoeff ((A.f i).pol * R) ≠ 0
        rw [map_mul]
        exact mul_ne_zero hn hr⟩
      simp [Den.pole, hi, mul_left_comm]

theorem tends (p : Pol2) (z : ℝ) :
    Tendsto (fun d => atDZ p d z) toFour (𝓝 ((p.coeff 0).aeval (z : ℂ))) := by
  rw [← ev_zero]
  have h : Tendsto shift (𝓝 4) (𝓝 0) :=
    Continuous.tendsto' (by unfold shift; fun_prop) _ _ (by simp [shift])
  exact ((ev_continuous (z : ℂ) p).tendsto 0).comp (h.mono_left toFour_nhds)

/-- At generic path parameters, a good denominator is a power of the shift times
a function with a nonzero limit. -/
theorem den_regular {A : Bank} {D : Den} (hd : D.good A = true) :
    GenZ fun z => ∃ r : ℝ → ℂ, ∃ c ≠ 0, Tendsto r toFour (𝓝 c) ∧
      ∀ d, atDZ (D.pol A) d z = shift d ^ D.pole * r d := by
  obtain ⟨R, hR, hr⟩ := split_scale hd
  refine (genZ_ne hr).mono fun z _ _ hz =>
    ⟨fun d => atDZ R d z, _, hz, tends R z, fun d => ?_⟩
  simp only [atDZ, hR, map_mul, map_pow, Algebra.RowCert.ev_py]

theorem shift_ne : ∀ᶠ d in toFour, shift d ≠ 0 := by
  filter_upwards [toFour_irr_real] with d hd
  apply sub_ne_zero.mpr
  intro e
  exact hd 4 (by exact_mod_cast e)

theorem den_ne {A : Bank} {D : Den} (hd : D.good A = true) :
    Gen toFour fun d z => atDZ (D.pol A) d z ≠ 0 := by
  apply (den_regular hd).mono
  rintro z _ _ ⟨r, c, hc, ht, he⟩
  filter_upwards [shift_ne, ht.eventually_ne hc] with d h₁ h₂
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ h₁) h₂

/-- After paying for the denominator pole, the quotient is eventually the requested
power of the shift times a convergent function at generic path parameters. -/
theorem error_order {A : Bank} {D : Den} {p : Pol2} {q k : ℕ}
    (hd : D.good A = true) (hq : k + D.pole ≤ q) (hp : py ^ q ∣ p) :
    GenZ fun z => ∃ r : ℝ → ℂ, (∃ c, Tendsto r toFour (𝓝 c)) ∧
      ∀ᶠ d in toFour, ratio A p D d z = shift d ^ k * r d := by
  obtain ⟨R, hR⟩ := dvd_trans (pow_dvd_pow py hq) hp
  refine (den_regular hd).mono ?_
  rintro z _ _ ⟨r, c, hc, ht, he⟩
  refine ⟨fun d => atDZ R d z / r d, ⟨_, (tends R z).div ht hc⟩, ?_⟩
  filter_upwards [shift_ne] with d h
  rw [ratio, he, hR]
  simp only [atDZ, map_mul, map_pow, Algebra.RowCert.ev_py, pow_add]
  rw [mul_right_comm, mul_comm _ (r d), mul_div_mul_right _ _ (pow_ne_zero _ h),
    mul_div_assoc]

/-- A safe integral multiplied by the fifth power of the dimension shift tends to zero. -/
theorem fifth {k : ℕ} (hk : safe k = true) {z : ℝ} (hz : z < 1) :
    Tendsto (fun d => shift d ^ 5 * integral k d z) toFour (𝓝 0) := by
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  have h := tendsto_rem toFour_nhds toFour_irr_real hk.1 (fun a ha hb => by
    simpa only [show 11 + (a - 11) = a by omega] using hk.2 (a - 11) (by omega))
    [(0, 0, 1)] hz
  simpa [Path.pv, Algebra.RowCert.Poly.eval, shift, integral] using h

theorem vanish {A : Bank} {D : Den} {x y : Pol2} {k q : ℕ} (hk : safe k = true)
    (hd : D.good A = true) (hq : 5 + D.pole ≤ q) (h : py ^ q ∣ x - y) :
    Near (ratio A x D * integral k) (ratio A y D * integral k) := by
  refine (error_order hd hq h).mono ?_
  rintro z _ hz ⟨r, ⟨c, hr⟩, he⟩
  have h₁ := hr.mul (fifth hk hz)
  rw [mul_zero] at h₁
  apply h₁.congr'
  filter_upwards [he] with d he
  simp only [Pi.mul_apply, ← sub_mul]
  rw [show ratio A x D d z - ratio A y D d z = ratio A (x - y) D d z by
    simp only [ratio, atDZ, map_sub, sub_div], he]
  ring

end

end QED.FourLoop.GroupV.Path.FormC

end
