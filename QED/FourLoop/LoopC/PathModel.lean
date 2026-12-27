/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BaseMean
public import QED.DimReg.LineCheck
public import QED.FourLoop.LoopB.ModelWeights
public import QED.FourLoop.LoopC.SmallWeight

/-!
# Group IV(c): products of powers in a dimension above four

The products of group IV(c) converge on the path for `0 < ε = d - 4 ≤ 1 / 12`, but not uniformly.
The exponents of a mean of bases therefore depend on `ε`: they are on the segment between exponents
`x / 4` for `ε = 0`, where the conditions hold with `≤`, and exponents `y / 56` for `ε = 1 / 12`,
where they hold with `<`.

* `Wt`: the kinds of factors of a momentum; `Wt.fac ε`: the factor;
* `Wt.Ok x y`: the conditions on the numerators of the exponents, which are decidable;
* `expo ε x y`: the exponent;
* `integrable_cert`: **a product of factors with a certificate is integrable**. A certificate is a
  list of `(x, y, b)`: the base `b` has the weight `x / 4` for `ε = 0` and `y / 56` for
  `ε = 1 / 12`.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopC.Path

open QED.FourLoop.LoopB.Link (integrable_split)

/-- The kinds of factors of a momentum `v`: the constant `1`; the indicator of `‖v‖ < 1`; there the
powers `a` of `1 / ‖v‖`, `p` of the electron weight and `s - c ε` of the inverse of the spatial
length; the power `m - c ε` of `1 / (1 + ‖v‖)`. -/
inductive Wt where
  /-- No factor. -/
  | one
  /-- Small momenta without a power. -/
  | ball
  /-- Small momenta with powers. -/
  | small (a p s c : ℕ)
  /-- A decay for large momenta. -/
  | large (m c : ℕ)
  deriving DecidableEq

/-- The factor. -/
noncomputable def Wt.fac (ε : ℝ) : Wt → (Fin 4 → ℝ) → ℝ
  | .one => fun _ => 1
  | .ball => {v | ‖v‖ < 1}.indicator fun _ => 1
  | .small a p s c => {v | ‖v‖ < 1}.indicator (smallFac a p (s - c * ε))
  | .large m c => fun v => (1 + ‖v‖) ^ (-(m - c * ε))

/-- The conditions on the exponents. -/
def Wt.Ok : Wt → ℕ → ℕ → Prop
  | .one, x, y => x = 0 ∧ y = 0
  | .ball, _, _ => True
  | .small a p s c, x, y => 0 < y ∧ a + p + s ≤ x ∧ 4 * (a + 2 * p + 2 * s) ≤ 7 * x ∧
      4 * s ≤ 3 * x ∧ 84 * (a + p + s) < 6 * y + 7 * c ∧
        24 * (a + 2 * p + 2 * s) < 3 * y + 4 * c ∧ 168 * s < 9 * y + 14 * c
  | .large m c, x, y => x ≤ m ∧ 6 * y + 7 * c < 84 * m

instance (w : Wt) (x y : ℕ) : Decidable (w.Ok x y) := by
  cases w <;> unfold Wt.Ok <;> infer_instance

/-- The exponent between those for `ε = 0` and `ε = 1 / 12`. -/
noncomputable def expo (ε : ℝ) (x y : ℕ) : ℝ := (1 - 12 * ε) * (x / 4) + 12 * ε * (y / 56)

theorem expo_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) (x y : ℕ) : 0 ≤ expo ε x y := by
  unfold expo
  have : 0 ≤ 1 - 12 * ε := by linarith
  positivity

theorem expo_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) (x : ℕ) {y : ℕ} (hy : 0 < y) :
    0 < expo ε x y := by
  unfold expo
  have h2 : 0 ≤ (1 - 12 * ε) * (x / 4 : ℝ) := mul_nonneg (by linarith) (by positivity)
  have h3 : (0 : ℝ) < y := by exact_mod_cast hy
  have : 0 < 12 * ε * (y / 56 : ℝ) := by positivity
  linarith

/-- A condition that holds with `≤` for `ε = 0` and with `<` for `ε = 1 / 12` holds with `<`
between. -/
theorem between {ε u v : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) (hu : 0 ≤ u) (hv : 0 < v) :
    0 < (1 - 12 * ε) * u + 12 * ε * v := by
  have h2 : 0 ≤ (1 - 12 * ε) * u := mul_nonneg (by linarith) hu
  have : 0 < 12 * ε * v := by positivity
  linarith

variable {ε : ℝ} {w : Wt} {x y : ℕ}

theorem Wt.measurable_fac (ε : ℝ) (w : Wt) : Measurable (w.fac ε) := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  cases w with
  | one => exact measurable_const
  | ball => exact measurable_const.indicator hm
  | small a p s c => exact (measurable_smallFac _ _ _).indicator hm
  | large m c =>
    unfold Wt.fac
    fun_prop

theorem Wt.fac_nonneg (ε : ℝ) (w : Wt) (v : Fin 4 → ℝ) : 0 ≤ w.fac ε v := by
  cases w with
  | one => exact zero_le_one
  | ball => exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  | small a p s c => exact Set.indicator_nonneg (fun _ _ => smallFac_nonneg _ _ _ _) _
  | large m c =>
    unfold Wt.fac
    positivity

/-- A power of a function that is zero outside of the unit ball. -/
theorem indicator_rpow {f : (Fin 4 → ℝ) → ℝ} {θ : ℝ} (hθ : θ ≠ 0) (v : Fin 4 → ℝ) :
    ({v | ‖v‖ < 1}.indicator f v) ^ θ = {v | ‖v‖ < 1}.indicator (fun v => f v ^ θ) v := by
  by_cases hv : v ∈ {v : Fin 4 → ℝ | ‖v‖ < 1}
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, Real.zero_rpow hθ]

/-- **The powers of a factor are integrable.** -/
theorem Wt.Ok.integrable (h : w.Ok x y) (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) (hθ : 0 < expo ε x y) :
    Integrable fun v => w.fac ε v ^ (expo ε x y)⁻¹ := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  cases w with
  | one =>
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := h
    simp [expo] at hθ
  | ball =>
    simp only [Wt.fac, indicator_rpow (inv_ne_zero hθ.ne'), Real.one_rpow]
    refine (integrable_indicator_iff hm).2 (integrableOn_const ?_)
    have hb : {v : Fin 4 → ℝ | ‖v‖ < 1} = Metric.ball 0 1 := by
      ext v
      simp
    rw [hb]
    exact measure_ball_lt_top.ne
  | small a p s c =>
    obtain ⟨-, a1, a2, a3, b1, b2, b3⟩ := h
    simp only [Wt.fac, indicator_rpow (inv_ne_zero hθ.ne')]
    rw [integrable_indicator_iff hm]
    have a1' : (a + p + s : ℝ) ≤ x := by exact_mod_cast a1
    have a2' : (4 * (a + 2 * p + 2 * s) : ℝ) ≤ 7 * x := by exact_mod_cast a2
    have a3' : (4 * s : ℝ) ≤ 3 * x := by exact_mod_cast a3
    have b1' : (84 * (a + p + s) : ℝ) < 6 * y + 7 * c := by exact_mod_cast b1
    have b2' : (24 * (a + 2 * p + 2 * s) : ℝ) < 3 * y + 4 * c := by exact_mod_cast b2
    have b3' : (168 * s : ℝ) < 9 * y + 14 * c := by exact_mod_cast b3
    refine integrableOn_small (Nat.cast_nonneg _) (Nat.cast_nonneg _) hθ ?_ ?_ ?_
    · have := between h0 h1 (u := x - (a + p + s)) (v := y / 14 + c / 12 - (a + p + s))
        (by linarith) (by linarith)
      unfold expo
      nlinarith
    · have := between h0 h1 (u := 7 * x / 4 - (a + 2 * p + 2 * s))
        (v := y / 8 + c / 6 - (a + 2 * p + 2 * s)) (by linarith) (by linarith)
      unfold expo
      nlinarith
    · have := between h0 h1 (u := 3 * x / 4 - s) (v := 3 * y / 56 + c / 12 - s)
        (by linarith) (by linarith)
      unfold expo
      nlinarith
  | large m c =>
    obtain ⟨a1, b1⟩ := h
    have a1' : (x : ℝ) ≤ m := by exact_mod_cast a1
    have b1' : (6 * y + 7 * c : ℝ) < 84 * m := by exact_mod_cast b1
    have h4 : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < (m - c * ε) * (expo ε x y)⁻¹ := by
      rw [Module.finrank_fin_fun, ← div_eq_mul_inv, lt_div_iff₀ hθ]
      have := between h0 h1 (u := m - x) (v := m - c / 12 - y / 14) (by linarith) (by linarith)
      unfold expo
      push_cast
      nlinarith
    refine (integrable_one_add_norm (μ := volume) h4).congr (.of_forall fun v => ?_)
    simp only [Wt.fac]
    rw [← Real.rpow_mul (by positivity), neg_mul]

/-- With the exponent zero the factor is at most `1`. -/
theorem Wt.Ok.le_one (h : w.Ok x y) (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) (hθ : expo ε x y = 0)
    (v : Fin 4 → ℝ) : w.fac ε v ≤ 1 := by
  cases w with
  | one => exact le_rfl
  | ball =>
    refine Set.indicator_le_self' (fun _ _ => zero_le_one) v |>.trans le_rfl
  | small a p s c => exact absurd hθ (expo_pos h0 h1 x h.1).ne'
  | large m c =>
    obtain ⟨a1, b1⟩ := h
    have a1' : (x : ℝ) ≤ m := by exact_mod_cast a1
    have b1' : (6 * y + 7 * c : ℝ) < 84 * m := by exact_mod_cast b1
    have h4 := between h0 h1 (u := m) (v := m - c / 12) (by positivity)
      (by linarith [(Nat.cast_nonneg y : (0 : ℝ) ≤ y)])
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) (by linarith)

/-! ### Certificates -/

/-- The nine momenta: `k₁`, `k₃ - k₁`, `k₃`, `r`, `k₁ + r`, `k₃ + r`, `l`, `l + k₁`, `l + k₃`. -/
def formVec : Fin 9 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![-1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1],
  ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]]

/-- The momentum with these coefficients. -/
noncomputable def formMom (i : Fin 9) (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ j, (formVec i j : ℝ) • k j

/-- An entry of a certificate: the weights and a base. -/
structure Entry where
  /-- The weight for `ε = 0`, times `4`. -/
  x : ℕ
  /-- The weight for `ε = 1 / 12`, times `56`. -/
  y : ℕ
  /-- The base. -/
  b : Fin 4 → Fin 9

/-- Whether a base contains a momentum. -/
def Entry.has (e : Entry) (i : Fin 9) : Bool := e.b 0 = i ∨ e.b 1 = i ∨ e.b 2 = i ∨ e.b 3 = i

/-- The weight of the bases that contain a momentum, for `ε = 0`. -/
def countX (l : List Entry) (i : Fin 9) : ℕ := (l.map fun e => if e.has i then e.x else 0).sum

/-- The weight of the bases that contain a momentum, for `ε = 1 / 12`. -/
def countY (l : List Entry) (i : Fin 9) : ℕ := (l.map fun e => if e.has i then e.y else 0).sum

/-- The momenta of an entry are independent. -/
def Entry.Base (e : Entry) : Prop :=
  LineCone.detL 4 (List.ofFn fun i => List.ofFn fun j : Fin 4 => formVec (e.b i) j) ≠ 0

instance (e : Entry) : Decidable e.Base := by unfold Entry.Base; infer_instance

theorem Entry.Base.isBase {e : Entry} (h : e.Base) :
    LineCone.IsBase (fun i (j : Fin 4) => (formVec i j : ℝ)) e.b := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => formVec (e.b i) j
  have h1 : A.det ≠ 0 := fun h2 => h ((LineCone.detL_eq 4 A).trans h2)
  have h2 : ((A.det : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
  rw [Int.cast_det] at h2
  exact h2

theorem expo_sum {α : Type*} (ε : ℝ) (f g : α → ℕ) (l : List α) :
    expo ε (l.map f).sum (l.map g).sum = (l.map fun e => expo ε (f e) (g e)).sum := by
  induction l with
  | nil => simp [expo]
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ← ih]
    simp only [expo]
    push_cast
    ring

theorem expo_count (l : List Entry) (hl : ∀ e ∈ l, Function.Injective e.b) (i : Fin 9) :
    expo ε (countX l i) (countY l i) =
      ∑ j : Fin l.length, ∑ a, if (l.get j).b a = i then expo ε (l.get j).x (l.get j).y else 0 := by
  have h1 (e) (he : e ∈ l) :
      expo ε (if e.has i then e.x else 0) (if e.has i then e.y else 0) =
        ∑ a, if e.b a = i then expo ε e.x e.y else 0 := by
    by_cases h2 : ∃ a, e.b a = i
    · obtain ⟨a, ha⟩ := h2
      have h3 : e.has i = true := by
        simp only [Entry.has, decide_eq_true_eq]
        fin_cases a <;> simp_all
      rw [ite_eq_left h3, ite_eq_left h3, Finset.sum_eq_single a (fun b _ hb => ite_eq_right
        fun h4 => hb (hl e he (h4.trans ha.symm))) (by simp), ite_eq_left ha]
    · push Not at h2
      have h3 : e.has i = false := by simp [Entry.has, h2]
      simp [h2, h3, expo]
  have h2 := Fin.sum_univ_fun_getElem l fun e => ∑ a, if e.b a = i then expo ε e.x e.y else 0
  refine Eq.trans ?_ h2.symm
  rw [countX, countY, expo_sum]
  exact congrArg List.sum (List.map_congr_left h1)

/-- A valid certificate for the exponents `X i / 4` and `Y i / 56`. -/
def Cert (l : List Entry) (X Y : Fin 9 → ℕ) : Prop :=
  (∀ e ∈ l, e.Base) ∧ (l.map Entry.x).sum = 4 ∧ (l.map Entry.y).sum = 56 ∧
    ∀ i, countX l i = X i ∧ countY l i = Y i

instance (l : List Entry) (X Y : Fin 9 → ℕ) : Decidable (Cert l X Y) := by
  unfold Cert
  infer_instance

/-- **A product of factors with a certificate is integrable.** -/
theorem integrable_cert {l : List Entry} {X Y : Fin 9 → ℕ} (hl : Cert l X Y) {w : Fin 9 → Wt}
    (hw : ∀ i, (w i).Ok (X i) (Y i)) (h0 : 0 < ε) (h1 : ε ≤ 1 / 12) :
    Integrable fun k => ∏ i, (w i).fac ε (formMom i k) := by
  obtain ⟨hb, hx, hy, hc⟩ := hl
  have hinj : ∀ e ∈ l, Function.Injective e.b := fun e he a a' ha => by
    by_contra hne
    exact (hb e he).isBase (Matrix.det_zero_of_row_eq hne (by funext i; simp [ha]))
  have hθ (i) : expo ε (X i) (Y i) = expo ε (countX l i) (countY l i) := by
    rw [(hc i).1, (hc i).2]
  refine integrable_prod_of_bases (fun i (j : Fin 4) => (formVec i j : ℝ))
    (fun j : Fin l.length => (l.get j).b) (fun j => (hb _ (l.get_mem j)).isBase)
    (fun j => expo ε (l.get j).x (l.get j).y) (fun j => expo_nonneg h0 h1 _ _) ?_
    (g := fun i => (w i).fac ε) (fun i => (w i).measurable_fac ε) (fun i => (w i).fac_nonneg ε)
    (θ := fun i => expo ε (X i) (Y i)) (fun i => (hθ i).trans (expo_count l hinj i))
    (fun i h2 => (hw i).integrable h0 h1 h2) fun i h2 => (hw i).le_one h0 h1 h2
  refine (Fin.sum_univ_fun_getElem l fun e => expo ε e.x e.y).trans ?_
  rw [← expo_sum ε Entry.x Entry.y, hx, hy]
  norm_num [expo]

end QED.FourLoop.LoopC.Path

end
