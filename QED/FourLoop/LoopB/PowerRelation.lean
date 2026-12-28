/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.DerivedForms

/-!
# Further relations between functions: a power with a fraction, and a double zero at `x = 1`

Two more ways to show that a combination `f` of the functions is zero at `d = 4`.

* `powForm`, `Form.Vanishes.of_decay_pow`: the equation `(x ^ (m / n) * P / D * f)' = 0` with a
  fraction `m / n` as the power, and **the decay of the functions**;
* `RelationData.okPow`, `RelationData.vanishes_pow`: the same from tables;
* `Form.Vanishes.of_double`: the equation `(P / D * f)' = 0` where `D` has a simple zero at a point,
  and an equation `u * f + h = 0` where **all coefficients of `h` have a double zero** there;
* `RelationData.okDouble`, `RelationData.vanishes_double`: the same from tables, for `x = 1`.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (toFour)
open QED.FourLoop.LoopB.Families (seedsOk convLab)
open QED.FourLoop.LoopB.NumberB (one sideVal_one)

variable {K : ℕ} {bad : Finset ℝ}

/-- The limits of the first `K` columns and of their derivatives, as functions of the column. -/
def colLim (K : ℕ) (g : ℕ → ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  if n < K then g n x else deriv (g (n - K)) x

/-- **The limits of the functions** at `d = 4` are analytic, and a form in the functions and their
derivatives that vanishes outside a finite set is an equation for the limits at every `x > 0`. -/
theorem exists_limits {label : Fin K → ℕ} (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, AnalyticOnNhd ℝ (g n) (Ioi 0)) ∧
      (∀ x₀ : ℝ, 0 < x₀ → ∀ n < K + K,
        Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 n)
          (toFour ×ˢ 𝓝 x₀) (𝓝 (colLim K g x₀ n))) ∧
      ∀ (f : Form) (bad : Finset ℝ), f.Vanishes bad (extVal (fun j => one (label j)) K) →
        (∀ q ∈ f, q.1 < K + K) → ∀ x : ℝ, 0 < x →
          f.sum (fun l => evp l x) (colLim K g x) = 0 := by
  classical
  choose G hG hlim using fun j => exists_limit_label (conv j) (seeds j)
  set g : ℕ → ℝ → ℝ := fun n => if h : n < K then G ⟨n, h⟩ else fun _ => 0 with hg
  have g_eq {n : ℕ} (h : n < K) : g n = G ⟨n, h⟩ := dite_eq_left h
  have hl (x₀ : ℝ) (h0 : 0 < x₀) (n : ℕ) (hn : n < K + K) :
      Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 n)
        (toFour ×ˢ 𝓝 x₀) (𝓝 (colLim K g x₀ n)) := by
    by_cases h1 : n < K
    · rw [colLim, ite_eq_left h1, g_eq h1]
      refine (hlim ⟨n, h1⟩ x₀ h0).1.congr fun p => ?_
      rw [extVal_fun (fun j => one (label j)) p.1 p.2 ⟨n, h1⟩]
      simp [fam]
    · have h2 : n - K < K := by omega
      have h4 : K + (n - K) = n := by omega
      rw [colLim, ite_eq_right h1, g_eq h2]
      refine (hlim ⟨n - K, h2⟩ x₀ h0).2.congr fun p => ?_
      have h5 := extVal_slope (N := K) (fun j => one (label j)) le_rfl p.1 p.2 ⟨n - K, h2⟩
      simp only [h4] at h5
      exact h5.symm
  refine ⟨g, fun n => ?_, hl, fun f bad hf hc x hx => ?_⟩
  · by_cases h1 : n < K
    · rw [g_eq h1]
      exact hG _
    · rw [show g n = fun _ => 0 from dite_eq_right h1]
      exact analyticOnNhd_const
  · exact tendsto_nhds_unique (tendsto_formSum fun q hq => hl x hx q.1 (hc q hq))
      (Form.Vanishes.everywhere hf hc conv seeds x hx (Finset.notMem_empty _))

/-! ### A power with a fraction -/

/-- **The equation of a form** `f` for the factor `x ^ (m / n) * P / D`: it is `n * x` times
`gapForm`, and `m * P * D * f`. -/
def powForm (K m n : ℕ) (P D : List ℤ) (f : Form) : Form :=
  f.flatMap fun q => [(K + q.1, mulL [0, (n : ℤ)] (mulL (mulL P D) q.2)),
    (q.1, addL (mulL [0, (n : ℤ)]
      (addL (mulL (addL (mulL (Leg.derL P) D) (scaleL (-1) (mulL P (Leg.derL D)))) q.2)
        (mulL (mulL P D) (Leg.derL q.2)))) (scaleL (m : ℤ) (mulL (mulL P D) q.2)))]

/-- **The test of the degrees** for the factor `x ^ (m / n) * P / D`. -/
def powTest (K m n : ℕ) (dec : ℕ → ℕ × ℕ) (P D : List ℤ) (f : Form) : Bool :=
  and (Nat.blt 0 n)
    (and (decayTest K (fun j => (n * (dec j).1 - m * (dec j).2, n * (dec j).2)) P D f)
      (f.all fun q => and (Nat.blt 0 (dec q.1).2) (Nat.ble (m * (dec q.1).2) (n * (dec q.1).1))))

theorem powForm_sum (m n : ℕ) (P D : List ℤ) (V : ℕ → ℝ) (x : ℝ) : ∀ f : Form,
    (powForm K m n P D f).sum (fun l => evp l x) V =
      n * x * (gapForm K P D f).sum (fun l => evp l x) V +
        m * (evp P x * evp D x) * f.sum (fun l => evp l x) V
  | [] => by simp [powForm, gapForm, Form.sum]
  | q :: f => by
    have h := powForm_sum m n P D V x f
    have h1 : evp [0, (n : ℤ)] x = n * x := by simp [evp_cons, mul_comm]
    simp only [powForm, gapForm, Form.sum, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evp_mulL, evp_addL,
      evp_scaleL, h1] at h ⊢
    rw [h]
    push_cast
    ring

/-- **A relation from the decay of the functions**, with a fraction as the power: the function
`x ^ (m / n) * P / D * f` is constant, and it tends to zero for `x → ∞`. -/
theorem Form.Vanishes.of_decay_pow {label : Fin K → ℕ} {dec : ℕ → ℕ × ℕ} {m n : ℕ} {P D : List ℤ}
    {f : Form} (h : (powForm K m n P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (test : powTest K m n dec P D f = true) (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true)
    (decay : ∀ j : Fin K, ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour,
      |(lab d x (label j)).re| ≤ C * x ^ (-(((dec j).1 : ℝ) / (dec j).2))) :
    f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨hn, test⟩ := (Bool.and_eq_true _ _).mp test
  obtain ⟨test, htop⟩ := (Bool.and_eq_true _ _).mp test
  have hn : 0 < n := Nat.le_of_ble_eq_true hn
  simp only [decayTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at test
  obtain ⟨⟨⟨a, ha, ha0⟩, hD⟩, hf⟩ := test
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  have hP : P.getD k 0 ≠ 0 := by rwa [List.getD_eq_getElem _ _ hk]
  have hK {q : ℕ × List ℤ} (hq : q ∈ f) : q.1 < K := Nat.le_of_ble_eq_true (hf q hq).1.1
  obtain ⟨g, hg, hlim, heq⟩ := exists_limits conv seeds
  have hval (x : ℝ) : f.sum (fun l => evp l x) (colLim K g x) = formVal f g x :=
    congrArg List.sum (List.map_congr_left fun q hq => by simp [colLim, hK hq])
  set F : ℝ → ℝ := formVal f g with hF
  set F' : ℝ → ℝ := fun x =>
    (f.map fun q => evp (Leg.derL q.2) x * g q.1 x + evp q.2 x * deriv (g q.1) x).sum with hF'
  have dF {x : ℝ} (hx : 0 < x) : HasDerivAt F (F' x) x :=
    hasDerivAt_formSum fun q _ => (hg q.1 x hx).differentiableAt.hasDerivAt
  -- the equation at `d = 4`
  have eqn {x : ℝ} (hx : 0 < x) : n * x * (evp P x * evp D x * F' x +
      (evp (Leg.derL P) x * evp D x - evp P x * evp (Leg.derL D) x) * F x) +
        m * (evp P x * evp D x) * F x = 0 := by
    have h1 := heq _ bad h (by
      intro r hr
      obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
      have := hK hq
      rw [List.mem_pair] at hr
      obtain rfl | rfl := hr <;> simp only <;> omega) x hx
    rw [powForm_sum, gapForm_sum, hval] at h1
    have h5 : F' x = (f.map fun q => evp (Leg.derL q.2) x * colLim K g x q.1 +
        evp q.2 x * colLim K g x (K + q.1)).sum :=
      congrArg List.sum (List.map_congr_left fun q hq => by simp [colLim, hK hq])
    rw [h5]
    exact h1
  set s : ℝ := (m : ℝ) / n with hs
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, M ≤ x → 1 ≤ x ∧ evp D x ≠ 0 ∧ evp P x ≠ 0 :=
    eventually_atTop.1 ((eventually_ge_atTop 1).and
      ((evp_ne_atTop hD).and (evp_ne_atTop hP)))
  set H : ℝ → ℝ := fun x => x ^ s * (evp P x / evp D x * F x) with hH
  have dH {x : ℝ} (hx : M ≤ x) : HasDerivAt H 0 x := by
    obtain ⟨h1, h2, -⟩ := hM x hx
    have h0 := zero_lt_one.trans_le h1
    refine ((Real.hasDerivAt_rpow_const (p := s) (.inl h0.ne')).mul
      (((Leg.hasDerivAt_evp P x).div (Leg.hasDerivAt_evp D x) h2).mul (dF h0))).congr_deriv ?_
    have h4 := eqn h0
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have h5 : x ^ (s - 1) = x ^ s / x := by rw [Real.rpow_sub h0, Real.rpow_one]
    rw [h5]
    simp only [Pi.div_apply, Pi.mul_apply, hs]
    field_simp
    linear_combination x ^ ((m : ℝ) / n) * h4
  have hc {x : ℝ} (hx : M ≤ x) : H x = H M :=
    constant_of_has_deriv_right_zero (fun y hy => (dH hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (dH hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  -- the limit at infinity
  have hdec {q : ℕ × List ℤ} (hq : q ∈ f) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |x ^ s * g q.1 x| ≤
      C * x ^ (-(((n * (dec q.1).1 - m * (dec q.1).2 : ℕ) : ℝ) / (n * (dec q.1).2 : ℕ))) := by
    obtain ⟨C, hC⟩ := decay ⟨q.1, hK hq⟩
    refine ⟨C, fun x hx => ?_⟩
    have h0 := zero_lt_one.trans_le hx
    have h3 : |g q.1 x| ≤ C * x ^ (-(((dec q.1).1 : ℝ) / (dec q.1).2)) := by
      have h1 := ((hlim x h0 q.1 ((hK hq).trans_le (Nat.le_add_right _ _))).comp
        (tendsto_single (y := x))).abs
      rw [show colLim K g x q.1 = g q.1 x from ite_eq_left (hK hq)] at h1
      refine le_of_tendsto h1 ?_
      filter_upwards [hC x hx] with d hd
      have h2 : extVal (fun j => one (label j)) K d x q.1 = (lab d x (label ⟨q.1, hK hq⟩)).re := by
        rw [extVal_fun (fun j => one (label j)) d x ⟨q.1, hK hq⟩]
        simp [fam, sideVal_one]
      simpa only [Function.comp_apply, h2] using hd
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 htop q hq)
    have h4 : (0 : ℝ) < (dec q.1).2 := Nat.cast_pos.2 (Nat.le_of_ble_eq_true h4)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 s), Nat.cast_sub (Nat.le_of_ble_eq_true h5)]
    refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos h0 s).le).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add h0]
    congr 2
    push_cast
    rw [hs]
    field_simp
    ring
  have hlim0 : Tendsto H atTop (𝓝 0) := by
    have h1 : ∀ l : Form, (∀ q ∈ l, q ∈ f) → Tendsto (fun x => x ^ s * (evp P x / evp D x *
        l.sum (fun l => evp l x) fun j => g j x)) atTop (𝓝 0) := by
      intro l
      induction l with
      | nil => exact fun _ => by simp [Form.sum]
      | cons q l ih =>
        intro hl
        have hq := hl q List.mem_cons_self
        obtain ⟨C, hC⟩ := hdec hq
        obtain ⟨⟨-, h2⟩, h3⟩ := hf q hq
        have h4 := (tendsto_term (Nat.le_of_ble_eq_true h2) hD (Nat.le_of_ble_eq_true h3) hC).add
          (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
        rw [add_zero] at h4
        refine h4.congr fun x => ?_
        simp only [Form.sum, List.map_cons, List.sum_cons]
        ring
    exact h1 f fun _ => id
  have hc0 : H M = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim0
    filter_upwards [eventually_ge_atTop M] with x hx
    exact (hc hx).symm
  have hF0 : EqOn F 0 (Ioi 0) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (analyticOnNhd_formSum fun q _ => hg q.1) isPreconnected_Ioi (z₀ := M + 1)
      (by have := (hM M le_rfl).1; simp only [mem_Ioi]; linarith) ?_
    filter_upwards [lt_mem_nhds (lt_add_one M)] with x hx
    obtain ⟨h1, h2, h3⟩ := hM x hx.le
    have h4 : H x = 0 := (hc hx.le).trans hc0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) s).ne')).resolve_left (div_ne_zero h3 h2)
  refine .of_const (g := g) hP (fun q _ => hg q.1) (fun x₀ h0 q hq => ?_) fun x hx => by
    rw [show formVal f g x = 0 from hF0 hx, mul_zero]
  have h1 := hlim x₀ h0 q.1 ((hK hq).trans_le (Nat.le_add_right _ _))
  rwa [show colLim K g x₀ q.1 = g q.1 x₀ from ite_eq_left (hK hq)] at h1

/-! ### A double zero -/

/-- All coefficients of a form are multiplied by `u`. -/
def mulForm (u : List ℤ) (f : Form) : Form := f.map fun q => (q.1, mulL u q.2)

theorem mulForm_sum (u : List ℤ) (V : ℕ → ℝ) (x : ℝ) : ∀ f : Form,
    (mulForm u f).sum (fun l => evp l x) V = evp u x * f.sum (fun l => evp l x) V
  | [] => by simp [mulForm, Form.sum]
  | q :: f => by
    have h := mulForm_sum u V x f
    simp only [mulForm, Form.sum, List.map_cons, List.sum_cons, evp_mulL] at h ⊢
    rw [h]
    ring

/-- **A relation from a double zero** at a point `x₀ > 0`: there `D` has a simple zero, and `P` and
`u` have none. In the equation `u * f + h = 0` all coefficients of `h` have a double zero at `x₀`;
so the derivative of `f` vanishes there, and with it the constant in `P * f = c * D`. -/
theorem Form.Vanishes.of_double {label : Fin K → ℕ} {P D u : List ℤ}
    {f h : Form} (hgap : (gapForm K P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (test : pointTest K P D f = true) (heq : (mulForm u f ++ h).Vanishes bad
      (extVal (fun j => one (label j)) K)) (hh : ∀ q ∈ h, q.1 < K + K)
    (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true) {x₀ : ℝ} (h0 : 0 < x₀) (hP0 : evp P x₀ ≠ 0)
    (hu0 : evp u x₀ ≠ 0) (hD0 : evp D x₀ = 0) (hD' : evp (Leg.derL D) x₀ ≠ 0)
    (hz : ∀ q ∈ h, evp q.2 x₀ = 0)
    (hz' : ∀ q ∈ h, evp (Leg.derL q.2) x₀ = 0) :
    f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨⟨_, hP⟩, ⟨_, hD1⟩, hf⟩ := pointTest_spec test
  obtain ⟨g₁, hg₁, hlim₁, c, hc⟩ := exists_const_of_gap hgap hf hD1 conv seeds
  obtain ⟨g, hg, hlim, hW⟩ := exists_limits conv seeds
  -- the limits of the functions of `f` are the same
  have hgg {x : ℝ} (hx : 0 < x) : formVal f g₁ x = f.sum (fun l => evp l x) (colLim K g x) :=
    tendsto_nhds_unique
      (tendsto_formSum (W := fun j => g₁ j x) fun q hq => (hlim₁ x hx q hq).1)
      (tendsto_formSum fun q hq => hlim x hx q.1 ((hf q hq).trans_le (Nat.le_add_right _ _)))
  have hsum {x : ℝ} (hx : 0 < x) : evp u x * formVal f g₁ x =
      -(h.map fun q => evp q.2 x * colLim K g x q.1).sum := by
    have h1 := hW (mulForm u f ++ h) bad heq (fun q hq => (List.mem_append.1 hq).elim
      (fun hq => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact (hf r hr).trans_le (Nat.le_add_right _ _)) (hh q)) x hx
    have h2 := mulForm_sum u (colLim K g x) x f
    simp only [Form.sum, List.map_append, List.sum_append] at h1 h2
    rw [hgg hx, Form.sum, ← h2]
    linarith
  have hcol (n : ℕ) : DifferentiableAt ℝ (fun x => colLim K g x n) x₀ := by
    by_cases h1 : n < K
    · simpa only [colLim, h1, ite_true] using (hg n x₀ h0).differentiableAt
    · simpa only [colLim, h1, ite_false] using ((hg (n - K)).deriv x₀ h0).differentiableAt
  have hder : HasDerivAt (fun x => (h.map fun q => evp q.2 x * colLim K g x q.1).sum) 0 x₀ := by
    clear hsum hh heq
    induction h with
    | nil => simpa using hasDerivAt_const x₀ (0 : ℝ)
    | cons q h ih =>
      have h2 := ((Leg.hasDerivAt_evp q.2 x₀).mul (hcol q.1).hasDerivAt).add
        (ih (fun r hr => hz r (List.mem_cons_of_mem _ hr))
          fun r hr => hz' r (List.mem_cons_of_mem _ hr))
      rw [hz q List.mem_cons_self, hz' q List.mem_cons_self, zero_mul, zero_mul, add_zero,
        add_zero] at h2
      exact h2
  have h2 : HasDerivAt (fun x => evp u x * formVal f g₁ x) 0 x₀ := by
    have h3 := hder.neg
    rw [neg_zero] at h3
    exact h3.congr_of_eventuallyEq ((lt_mem_nhds h0).mono fun x hx => hsum hx)
  have h3 : formVal f g₁ x₀ = 0 := by
    have h3 := hc x₀ h0
    rw [hD0, mul_zero, mul_eq_zero] at h3
    exact h3.resolve_left hP0
  have h2 : HasDerivAt (formVal f g₁) 0 x₀ := by
    have h4 : HasDerivAt (formVal f g₁) (deriv (formVal f g₁) x₀) x₀ :=
      (analyticOnNhd_formSum hg₁ x₀ h0).differentiableAt.hasDerivAt
    have h5 := ((Leg.hasDerivAt_evp u x₀).mul h4).unique h2
    rw [h3, mul_zero, zero_add, mul_eq_zero, or_iff_right hu0] at h5
    rwa [h5] at h4
  have h4 := (Leg.hasDerivAt_evp P x₀).mul h2
  rw [h3, mul_zero, mul_zero, add_zero] at h4
  have h5 : HasDerivAt (fun x => evp P x * formVal f g₁ x) (c * evp (Leg.derL D) x₀) x₀ :=
    ((Leg.hasDerivAt_evp D x₀).const_mul c).congr_of_eventuallyEq
      ((lt_mem_nhds h0).mono fun x hx => hc x hx)
  have h6 := h4.unique h5
  rw [eq_comm, mul_eq_zero, or_iff_left hD'] at h6
  exact .of_const hP hg₁ (fun x₀ h0 q hq => (hlim₁ x₀ h0 q hq).1) fun x hx => by
    rw [hc x hx, h6, zero_mul]

end QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

open Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.Passage.Leg.Stored (badSet)
open QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.Families
open QED.FourLoop.SetThree.Num (toFour)

variable {K : ℕ} {bad : Finset ℝ}

/-- **The test of a relation from the decay**, with the factor `x ^ (m / n) * P / D`. -/
def RelationData.okPow (B D K m n : ℕ) (pts : List (ℕ × ℕ)) (dec : ℕ → ℕ × ℕ)
    (T : List (ℕ × Form)) (r : RelationData) : Bool :=
  and (powTest K m n dec r.P r.D r.f)
    ((⟨powForm K m n r.P r.D r.f, r.g, r.fac, r.mul⟩ : DerivedData).ok B D (Nat.add K K) pts T)

/-- **A relation from the decay of its functions**, with a fraction as the power, for every
`x > 0`. -/
theorem RelationData.vanishes_pow {label : Fin K → ℕ} {dec : ℕ → ℕ × ℕ} {B D m n : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.okPow B D K m n pts dec T = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true)
    (decay : ∀ j : Fin K, ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour,
      |(lab d x (label j)).re| ≤ C * x ^ (-(((dec j).1 : ℝ) / (dec j).2))) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact Form.Vanishes.of_decay_pow (DerivedData.vanishes h2 hb hT) h1 conv seeds decay

/-- **The test of a relation from a double zero at `x = 1`.** The forms of the list give the
equation of the relation, and an equation `u * f + h = 0` where all coefficients of `h = s.f` have a
double zero at `x = 1`. There `D` has a simple zero, and `P` and `u` are not zero. -/
def RelationData.okDouble (B D K : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form))
    (r : RelationData) (u : List ℤ) (s : DerivedData) : Bool :=
  and (and (pointTest K r.P r.D r.f) (and (and (decide (r.D.sum = 0))
    (and (!decide ((Leg.derL r.D).sum = 0)) (and (!decide (r.P.sum = 0)) (!decide (u.sum = 0)))))
      (s.f.all fun q => and (Nat.blt q.1 (Nat.add K K))
        (and (decide (q.2.sum = 0)) (decide ((Leg.derL q.2).sum = 0))))))
      (and ((r.gap K).ok B D (Nat.add K K) pts T)
        ((⟨mulForm u r.f ++ s.f, s.g, s.fac, s.mul⟩ : DerivedData).ok B D (Nat.add K K) pts T))

/-- **A relation from a double zero at `x = 1`**, for every `x > 0`. No value of a function is
needed. -/
theorem RelationData.vanishes_double {label : Fin K → ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData} {u : List ℤ}
    {s : DerivedData} (h : r.okDouble B D K pts T u s = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [RelationData.okDouble, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, ⟨h2, h3, h4, h8⟩, h5⟩, h6, h7⟩ := h
  have e {l : List ℤ} (h : l.sum = 0) : evp l 1 = 0 := by rw [evp_one, h, Int.cast_zero]
  exact Form.Vanishes.of_double (DerivedData.vanishes h6 hb hT) h1 (DerivedData.vanishes h7 hb hT)
    (fun q hq => Nat.le_of_ble_eq_true (h5 q hq).1) conv seeds one_pos
    (by rw [evp_one]; exact_mod_cast h4)
    (by rw [evp_one]; exact_mod_cast h8) (e h2) (by rw [evp_one]; exact_mod_cast h3)
    (fun q hq => e (h5 q hq).2.1) fun q hq => e (h5 q hq).2.2

end QED.FourLoop.LoopB.NumberB

end

end
