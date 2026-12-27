/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement
public import QED.FourLoop.SetOneD.Num.RedReg
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functions that are continuous at `d = 4`

`RegOn S f`: the function `f d T` is continuous at `(4, T)` for all `T > 0` outside `S`. Polynomials
are; a quotient is, if the denominator has no zero at `d = 4` outside `S`.

* `RegOn.small`: a power of `d - 4` times such a function is small also after division by a lower
  power.
* `RegOn.bigO`: a function of this kind divided by a power of `d - 4` has a pole of this order.
-/

@[expose] public section

open Filter Topology
open QED.Quadrature.ListPoly (ev)
open QED.DimReg.GaussCert (evL)
open QED.FourLoop.QuenchedLoop.Num.Red (pv mon)

namespace QED.FourLoop.SetThree.Num

/-- **The function is continuous at `d = 4`** for all `T > 0` outside `S`. -/
def RegOn (S : Finset ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ T₀, 0 < T₀ → T₀ ∉ S → ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (4, T₀)

theorem near_four (T₀ : ℝ) : toFour ×ˢ 𝓝 T₀ ≤ 𝓝 ((4, T₀) : ℝ × ℝ) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

theorem near_ne (S : Finset ℝ) : Near S fun d _ => d - 4 ≠ 0 :=
  fun T₀ _ _ => (toFour_pos T₀).mono fun _ h => h.ne'

section RegOn

variable {S : Finset ℝ} {f g : ℝ → ℝ → ℝ}

theorem RegOn.of_continuous (h : Continuous fun p : ℝ × ℝ => f p.1 p.2) : RegOn S f :=
  fun _ _ _ => h.continuousAt

theorem RegOn.add (hf : RegOn S f) (hg : RegOn S g) : RegOn S fun d T => f d T + g d T :=
  fun T h h' => (hf T h h').add (hg T h h')

theorem RegOn.mul (hf : RegOn S f) (hg : RegOn S g) : RegOn S fun d T => f d T * g d T :=
  fun T h h' => (hf T h h').mul (hg T h h')

theorem RegOn.pow (hf : RegOn S f) (n : ℕ) : RegOn S fun d T => f d T ^ n :=
  fun T h h' => (hf T h h').pow n

theorem RegOn.div (hf : RegOn S f) (hg : RegOn S g) (h0 : ∀ T, 0 < T → T ∉ S → g 4 T ≠ 0) :
    RegOn S fun d T => f d T / g d T :=
  fun T h h' => (hf T h h').div₀ (hg T h h') (h0 T h h')

theorem RegOn.tendsto (hf : RegOn S f) {T₀ : ℝ} (h : 0 < T₀) (h' : T₀ ∉ S) :
    Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 (f 4 T₀)) :=
  (hf T₀ h h').tendsto.mono_left (near_four T₀)

theorem RegOn.ne (hf : RegOn S f) (h0 : ∀ T, 0 < T → T ∉ S → f 4 T ≠ 0) :
    Near S fun d T => f d T ≠ 0 :=
  fun T₀ h h' => (hf.tendsto h h').eventually_ne (h0 T₀ h h')

/-- The bound for a pole. -/
theorem RegOn.bigO (hg : RegOn S g) {k : ℕ}
    (h : Near S fun d T => f d T = ((d - 4) ^ k)⁻¹ * g d T) : BigO S (-(k : ℤ)) f := by
  intro T₀ h0 h1
  refine ⟨|g 4 T₀| + 1, ?_⟩
  filter_upwards [h T₀ h0 h1, toFour_pos T₀,
    (hg.tendsto h0 h1).abs.eventually_lt_const (lt_add_one _)] with p e1 e2 e3
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 (pow_pos e2 k)), zpow_neg, zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right e3.le (inv_pos.2 (pow_pos e2 k)).le

/-- A coefficient that vanishes at `d = 4` to a higher order than `k`. -/
theorem RegOn.small (hg : RegOn S g) {k : ℕ}
    (h : Near S fun d T => f d T = (d - 4) ^ (k + 1) * g d T) :
    Small S fun d T => f d T * (d - 4) ^ (-(k : ℤ)) := by
  intro T₀ h0 h1
  have h2 := (tendsto_sub_four T₀).mul (hg.tendsto h0 h1)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [h T₀ h0 h1, toFour_pos T₀] with p e1 e2
  rw [e1, zpow_neg, zpow_natCast, pow_succ]
  have := (pow_pos e2 k).ne'
  field_simp

end RegOn

/-! ### Polynomials -/

theorem continuous_ev (r : List ℤ) : Continuous (ev r) := by
  induction r with
  | nil => exact continuous_const
  | cons c r ih => exact continuous_const.add (continuous_id.mul ih)

theorem continuous_pv (p : List (List ℤ)) : Continuous fun x : ℝ × ℝ => pv p x.1 x.2 := by
  induction p with
  | nil => exact continuous_const
  | cons r p ih => exact ((continuous_ev r).comp continuous_snd).add (continuous_fst.mul ih)

theorem continuous_mon (F : List (List (List ℤ))) (e : List ℕ) :
    Continuous fun x : ℝ × ℝ => mon F e x.1 x.2 := by
  induction F generalizing e with
  | nil => exact continuous_const
  | cons f F ih =>
    cases e with
    | nil => exact continuous_const
    | cons k e => exact ((continuous_pv f).pow k).mul (ih e)

theorem continuous_evL (l : List (ℕ × ℕ × ℤ)) :
    Continuous fun x : ℝ × ℝ => evL l (x.2 - 1) x.1 := by
  induction l with
  | nil => exact continuous_const
  | cons u l ih =>
    exact (((continuous_const (y := (u.2.2 : ℝ))).mul
      ((continuous_snd.sub continuous_const).pow u.1)).mul (continuous_fst.pow u.2.1)).add ih

private theorem shift : Continuous fun p : ℝ × ℝ => ((p.1 - 4, p.2) : ℝ × ℝ) := by fun_prop

theorem regOn_pv (S : Finset ℝ) (p : List (List ℤ)) : RegOn S fun d T => pv p (d - 4) T :=
  .of_continuous ((continuous_pv p).comp shift)

theorem regOn_mon (S : Finset ℝ) (F : List (List (List ℤ))) (e : List ℕ) :
    RegOn S fun d T => mon F e (d - 4) T := .of_continuous ((continuous_mon F e).comp shift)

theorem regOn_evL (S : Finset ℝ) (l : List (ℕ × ℕ × ℤ)) :
    RegOn S fun d T => evL l (T - 1) (d - 4) := .of_continuous ((continuous_evL l).comp shift)

theorem regOn_const (S : Finset ℝ) (c : ℝ) : RegOn S fun _ _ => c := .of_continuous continuous_const

/-- The first factor is `t`. -/
def tee : List (List ℤ) := [[], [1]]

theorem mon_tee (F : List (List (List ℤ))) (k : ℕ) (e : List ℕ) (t s : ℝ) :
    mon (tee :: F) (k :: e) t s = t ^ k * mon F e t s := by
  simp [mon, tee, QED.FourLoop.QuenchedLoop.Num.Red.pv_cons, QED.Quadrature.ListPoly.ev_cons,
    QED.Quadrature.ListPoly.ev_nil]

end QED.FourLoop.SetThree.Num
end
