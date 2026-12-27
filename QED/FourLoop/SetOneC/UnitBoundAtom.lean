/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.UnitBoundTail

/-!
# The building blocks of the two-loop density at a point of the parameter space

A point has a parameter `r ∈ (0, 1)`, a length `Y ∈ (0, 1]` and two one-loop denominators
`a s, A s ≥ 1`. With `p = 1 - r`:

* `denQ`: `q = r² a + p u`, the denominator of the inner loop;
* `denR`: `R = q / (r p)`; `denS`: `S = A + R Y`; `denL`: `L = log (1 + R Y / A)`.

`Node.atom₁` to `Node.atom₉`: nine nonnegative products of powers of `q`, `S`, `L` and `u` are at
most `4 p ^ (-3/4) u ^ (-3/2)`, together with `u` times their derivatives in `u`, and uniformly in
`a` and `A`. The derivative in `s` of the density is a combination of them with bounded
coefficients, after its leading term is removed.
-/

@[expose] public section

open Set

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-- The denominator `q = r² a + (1 - r) u` of the inner loop. -/
def denQ (r : ℝ) (a : ℝ → ℝ) (s u : ℝ) : ℝ := r ^ 2 * a s + (1 - r) * u

/-- The slope `R = q / (r (1 - r))` of the outer denominator. -/
def denR (r : ℝ) (a : ℝ → ℝ) (s u : ℝ) : ℝ := denQ r a s u / (r * (1 - r))

/-- The outer denominator `S = A + R Y` at the end of its range. -/
def denS (r Y : ℝ) (a A : ℝ → ℝ) (s u : ℝ) : ℝ := A s + denR r a s u * Y

/-- The logarithm `L = log (1 + R Y / A)`. -/
def denL (r Y : ℝ) (a A : ℝ → ℝ) (s u : ℝ) : ℝ := Real.log (1 + denR r a s u * Y / A s)

/-- The conditions on the data of a point. -/
structure Node (r Y : ℝ) (a A : ℝ → ℝ) : Prop where
  mem : r ∈ Ioo (0 : ℝ) 1
  pos : 0 < Y
  le : Y ≤ 1
  cont : ContinuousOn a (Ici 0)
  cont' : ContinuousOn A (Ici 0)
  one : ∀ s, 0 ≤ s → 1 ≤ a s
  one' : ∀ s, 0 ≤ s → 1 ≤ A s

namespace Node

variable {r Y : ℝ} {a A : ℝ → ℝ} (n : Node r Y a A)
include n

theorem p_pos : 0 < 1 - r := by linarith [n.mem.2]

theorem rp_pos : 0 < r * (1 - r) := mul_pos n.mem.1 n.p_pos

section Point

variable {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
include hs

theorem q_ge : r ^ 2 + (1 - r) * u ≤ denQ r a s u := by
  have := mul_le_mul_of_nonneg_left (n.one s hs) (sq_nonneg r)
  unfold denQ
  linarith

include hu

theorem q_pos : 0 < denQ r a s u := by
  have := n.q_ge (u := u) hs
  have := mul_pos n.p_pos hu
  nlinarith [sq_nonneg r]

omit hs in
theorem q_ge_a : r ^ 2 * a s ≤ denQ r a s u := by
  have := mul_pos n.p_pos hu
  unfold denQ
  linarith

theorem q_ge_r : r ^ 2 ≤ denQ r a s u := by
  have := n.q_ge (u := u) hs
  have := mul_pos n.p_pos hu
  linarith

theorem R_pos : 0 < denR r a s u := div_pos (n.q_pos hs hu) n.rp_pos

theorem S_pos : 0 < denS r Y a A s u := by
  have := n.one' s hs
  have := mul_pos (n.R_pos hs hu) n.pos
  unfold denS
  linarith

/-- `Y / S ≤ 1 / R`. -/
theorem Y_div_S : Y / denS r Y a A s u ≤ r * (1 - r) / denQ r a s u := by
  have hR := n.R_pos hs hu
  have h1 := n.one' s hs
  have e : r * (1 - r) / denQ r a s u = 1 / denR r a s u := by rw [denR, one_div_div]
  rw [e, div_le_div_iff₀ (n.S_pos hs hu) hR, denS]
  linarith

theorem L_nonneg : 0 ≤ denL r Y a A s u := by
  have := n.one' s hs
  have := n.R_pos hs hu
  have := n.pos
  exact Real.log_nonneg (by have : 0 ≤ denR r a s u * Y / A s := by positivity
                            linarith)

theorem L_le : denL r Y a A s u ≤ 4 * denR r a s u ^ (1 / 4 : ℝ) := by
  have h1 := n.one' s hs
  have hR := n.R_pos hs hu
  have hY := n.pos
  refine le_trans (Real.log_le_log ?_ ?_) (log_le_quarter hR.le)
  · have : 0 ≤ denR r a s u * Y / A s := by positivity
    linarith
  · have : denR r a s u * Y / A s ≤ denR r a s u := by
      rw [div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (n.le.trans h1) hR.le
    linarith

/-- The first of the two basic weights. -/
theorem base : r * (1 - r) / denQ r a s u ^ 2 ≤ edge r * u ^ (-1 - 1 / 2 : ℝ) :=
  envelope_sq n.mem hu (n.q_ge hs)

theorem base_log : r * (1 - r) * denL r Y a A s u / denQ r a s u ^ 2 ≤
    4 * edge r * u ^ (-1 - 1 / 2 : ℝ) := by
  have h := envelope_log n.mem hu (n.q_ge (u := u) hs)
  have hL := n.L_le hs hu
  have h0 : 0 ≤ r * (1 - r) / denQ r a s u ^ 2 :=
    div_nonneg n.rp_pos.le (pow_nonneg (n.q_pos hs hu).le 2)
  calc _ = r * (1 - r) / denQ r a s u ^ 2 * denL r Y a A s u := by ring
    _ ≤ r * (1 - r) / denQ r a s u ^ 2 * (4 * denR r a s u ^ (1 / 4 : ℝ)) := by gcongr
    _ = 4 * (r * (1 - r) / denQ r a s u ^ 2 *
        (denQ r a s u / (r * (1 - r))) ^ (1 / 4 : ℝ)) := by rw [denR]; ring
    _ ≤ 4 * (edge r * u ^ (-1 - 1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem base_mix : Y / (denQ r a s u * denS r Y a A s u) ≤ r * (1 - r) / denQ r a s u ^ 2 := by
  have hq := n.q_pos hs hu
  calc _ = 1 / denQ r a s u * (Y / denS r Y a A s u) := by rw [div_mul_div_comm, one_mul]
    _ ≤ 1 / denQ r a s u * (r * (1 - r) / denQ r a s u) :=
        mul_le_mul_of_nonneg_left (n.Y_div_S hs hu) (by positivity)
    _ = _ := by rw [div_mul_div_comm, one_mul, sq]

end Point

/-! ### The factors are tame -/

theorem tame_q : Tame 1 (denQ r a) := by
  have h1 : Tame 1 fun s _ => r ^ 2 * a s :=
    (Tame.coef (continuousOn_const.mul n.cont) fun s hs =>
      mul_nonneg (sq_nonneg r) (zero_le_one.trans (n.one s hs))).mono zero_le_one
  have h2 : Tame 1 fun _ u => (1 - r) * u := by
    simpa using (Tame.const n.p_pos.le).mul Tame.var
  exact h1.add h2

theorem tame_R : Tame 1 (denR r a) := by
  have h := n.tame_q.div (Tame.const n.rp_pos.le) fun _ _ _ _ => n.rp_pos
  rw [add_zero] at h
  exact h

theorem tame_S : Tame 1 (denS r Y a A) := by
  have h2 : Tame 1 fun s u => denR r a s u * Y := by
    simpa using n.tame_R.mul (Tame.const n.pos.le)
  exact ((Tame.coef n.cont' fun s hs => zero_le_one.trans (n.one' s hs)).mono zero_le_one).add h2

theorem tame_L : Tame 1 (denL r Y a A) := by
  have h2 : Tame 1 fun s u => denR r a s u * Y := by
    simpa using n.tame_R.mul (Tame.const n.pos.le)
  have h3 : Tame 1 fun s u => denR r a s u * Y / A s := by
    simpa using h2.div (Tame.coef n.cont' fun s hs => zero_le_one.trans (n.one' s hs))
      fun s _ hs _ => zero_lt_one.trans_le (n.one' s hs)
  exact h3.log zero_le_one

/-! ### The nine products -/

theorem atom₁ : Tail (edge r) fun s u => Y ^ 2 / (r * (1 - r) * denS r Y a A s u ^ 2) := by
  have h := (Tame.const (sq_nonneg Y)).div ((Tame.const n.rp_pos.le).mul (n.tame_S.pow 2))
    fun s u hs hu => mul_pos n.rp_pos (pow_pos (n.S_pos hs hu) 2)
  refine h.tail (by norm_num) fun s u hs hu => ?_
  refine le_trans ?_ (n.base hs hu)
  have h1 := n.Y_div_S hs hu
  have h0 : 0 ≤ Y / denS r Y a A s u := div_nonneg n.pos.le (n.S_pos hs hu).le
  have hrp := n.rp_pos
  calc _ = 1 / (r * (1 - r)) * (Y / denS r Y a A s u) ^ 2 := by rw [div_pow, div_mul_div_comm,
        one_mul]
    _ ≤ 1 / (r * (1 - r)) * (r * (1 - r) / denQ r a s u) ^ 2 := by gcongr
    _ = _ := by field_simp

theorem atom₂ : Tail (4 * edge r) fun s u =>
    r * (1 - r) * denL r Y a A s u / denQ r a s u ^ 2 := by
  have h := ((Tame.const n.rp_pos.le).mul n.tame_L).div (n.tame_q.pow 2)
    fun s u hs hu => pow_pos (n.q_pos hs hu) 2
  exact h.tail (by norm_num) fun s u hs hu => n.base_log hs hu

theorem atom₃ : Tail (edge r) fun s u => Y / (denQ r a s u * denS r Y a A s u) := by
  have h := (Tame.const n.pos.le).div (n.tame_q.mul n.tame_S)
    fun s u hs hu => mul_pos (n.q_pos hs hu) (n.S_pos hs hu)
  exact h.tail (by norm_num) fun s u hs hu => (n.base_mix hs hu).trans (n.base hs hu)

theorem atom₄ : Tail (edge r) fun s u => r ^ 2 / (u * denQ r a s u) := by
  have h := (Tame.const (sq_nonneg r)).div (Tame.var.mul n.tame_q)
    fun s u hs hu => mul_pos hu (n.q_pos hs hu)
  refine h.tail (by norm_num) fun s u hs hu => ?_
  refine le_trans ?_ (envelope_lin n.mem hu (n.q_ge hs))
  have := n.q_pos hs hu
  have h0 := n.mem.1
  gcongr
  nlinarith [n.mem.2]

theorem atom₅ {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ Y) : Tail (edge r) fun s u =>
    r * (1 - r) * c / (denQ r a s u * denS r Y a A s u) := by
  have h := (Tame.const (mul_nonneg n.rp_pos.le h0)).div (n.tame_q.mul n.tame_S)
    fun s u hs hu => mul_pos (n.q_pos hs hu) (n.S_pos hs hu)
  refine h.tail (by norm_num) fun s u hs hu => ?_
  refine le_trans ?_ ((n.base_mix hs hu).trans (n.base hs hu))
  have := n.q_pos hs hu
  have := n.S_pos hs hu
  have h1 : r * (1 - r) ≤ 1 := by nlinarith [n.mem.1, n.mem.2]
  gcongr
  calc r * (1 - r) * c ≤ 1 * c := by gcongr
    _ ≤ Y := by linarith

theorem atom₆ : Tail (4 * edge r) fun s u =>
    a s * (r ^ 3 * (1 - r) * denL r Y a A s u) / denQ r a s u ^ 3 := by
  have h3 : 0 ≤ r ^ 3 * (1 - r) := mul_nonneg (pow_nonneg n.mem.1.le 3) n.p_pos.le
  have h := ((Tame.coef n.cont fun s hs => zero_le_one.trans (n.one s hs)).mul
    ((Tame.const h3).mul n.tame_L)).div (n.tame_q.pow 3) fun s u hs hu => pow_pos (n.q_pos hs hu) 3
  refine h.tail (by norm_num) fun s u hs hu => (le_trans ?_ (n.base_log hs hu))
  have hq := n.q_pos hs hu
  have hL := n.L_nonneg hs hu
  have hrp := n.rp_pos
  calc _ = r * (1 - r) * denL r Y a A s u / denQ r a s u ^ 3 * (r ^ 2 * a s) := by ring
    _ ≤ r * (1 - r) * denL r Y a A s u / denQ r a s u ^ 3 * denQ r a s u := by
        gcongr
        exact n.q_ge_a hu
    _ = _ := by field_simp

theorem atom₇ : Tail (edge r) fun s u =>
    a s * (r ^ 2 * Y) / (denQ r a s u ^ 2 * denS r Y a A s u) := by
  have h := ((Tame.coef n.cont fun s hs => zero_le_one.trans (n.one s hs)).mul
    (Tame.const (mul_nonneg (sq_nonneg r) n.pos.le))).div ((n.tame_q.pow 2).mul n.tame_S)
    fun s u hs hu => mul_pos (pow_pos (n.q_pos hs hu) 2) (n.S_pos hs hu)
  refine h.tail (by norm_num) fun s u hs hu =>
    (le_trans ?_ ((n.base_mix hs hu).trans (n.base hs hu)))
  have hq := n.q_pos hs hu
  have hS := n.S_pos hs hu
  have hY := n.pos
  calc _ = Y / (denQ r a s u ^ 2 * denS r Y a A s u) * (r ^ 2 * a s) := by ring
    _ ≤ Y / (denQ r a s u ^ 2 * denS r Y a A s u) * denQ r a s u := by
        gcongr
        exact n.q_ge_a hu
    _ = _ := by field_simp

theorem atom₈ : Tail (edge r) fun s u =>
    r * Y ^ 2 / ((1 - r) * denQ r a s u * denS r Y a A s u ^ 2) := by
  have h := (Tame.const (mul_nonneg n.mem.1.le (sq_nonneg Y))).div
    (((Tame.const n.p_pos.le).mul n.tame_q).mul (n.tame_S.pow 2)) fun s u hs hu =>
      mul_pos (mul_pos n.p_pos (n.q_pos hs hu)) (pow_pos (n.S_pos hs hu) 2)
  refine h.tail (by norm_num) fun s u hs hu => (le_trans ?_ (n.base hs hu))
  have hq := n.q_pos hs hu
  have hS := n.S_pos hs hu
  have hp := n.p_pos
  have hr := n.mem.1
  have hY := n.pos
  calc _ = r / ((1 - r) * denQ r a s u) * (Y / denS r Y a A s u) ^ 2 := by
        rw [div_pow, div_mul_div_comm]
    _ ≤ r / ((1 - r) * denQ r a s u) * (r * (1 - r) / denQ r a s u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (n.Y_div_S hs hu) 2)
          (by positivity)
    _ = r * (1 - r) / denQ r a s u ^ 3 * r ^ 2 := by field_simp
    _ ≤ r * (1 - r) / denQ r a s u ^ 3 * denQ r a s u := by
        gcongr
        exact n.q_ge_r hs hu
    _ = _ := by field_simp

theorem atom₉ : Tail (edge r) fun s u => r * (1 - r) * Y / denQ r a s u ^ 2 := by
  have h := (Tame.const (mul_nonneg n.rp_pos.le n.pos.le)).div (n.tame_q.pow 2)
    fun s u hs hu => pow_pos (n.q_pos hs hu) 2
  refine h.tail (by norm_num) fun s u hs hu => (le_trans ?_ (n.base hs hu))
  have hq := n.q_pos hs hu
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right n.rp_pos.le n.le) (by positivity)

end Node

end

end QED.FourLoop.DressedLoop.UnitBound

end
