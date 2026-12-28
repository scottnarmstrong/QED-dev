/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowExpand
public import QED.FourLoop.Passage.RowTestCore
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The meaning of the digits

The functions `g n j` are analytic at the point `p = a / b`, and near the point they satisfy the
system with the leading coefficients `e` and the entries `ent`, for the orders `n < O` in a
parameter.

* `useS p b c l h`: the sum of the uses `l` in the identity `c`, applied to the function `h`;
* `rd_cell`: the digits of one cell for the identity `c`;
* `cells_sound`: if the digits of all cells vanish, then in every identity the sum of the further
  rows, applied to a solution, vanishes.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

open Filter Topology Polynomial QED.Quadrature.ComplexPanel

/-- The coefficient of the order `k` in powers of `b x - a`. -/
noncomputable def tb (p : ℝ) (b k : ℕ) (h : ℝ → ℝ) : ℝ := tcoef p k h / (b : ℝ) ^ k

/-- **The uses of a relation** in the identity `c`, applied to the function `h`. -/
noncomputable def useS (p : ℝ) (b c : ℕ) (l : List Use) (h : ℝ → ℝ) : ℝ :=
  (l.map fun u => if u.c = c then (u.v : ℝ) * tb p b u.k h else 0).sum

/-- The value of an integer polynomial at a real number. -/
noncomputable def pv (F : ℤ[X]) (u : ℝ) : ℝ := (F.map (Int.castRingHom ℝ)).eval u

variable {p : ℝ} {a : ℤ} {b : ℕ} {M L c₀ : ℕ} {f g h : ℝ → ℝ}

/-! ### The uses are linear -/

theorem tb_add (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (k : ℕ) :
    tb p b k (fun x => f x + g x) = tb p b k f + tb p b k g := by
  rw [tb, tcoef_add hf hg, add_div]; rfl

theorem tb_const_mul (c : ℝ) (k : ℕ) : tb p b k (fun x => c * f x) = c * tb p b k f := by
  rw [tb, tb, tcoef, tcoef, iteratedDeriv_const_mul_field, mul_div_assoc, mul_div_assoc]

theorem useS_congr (h : f =ᶠ[𝓝 p] g) (l : List Use) : useS p b c₀ l f = useS p b c₀ l g := by
  have h1 (k : ℕ) : tb p b k f = tb p b k g := by rw [tb, tb, tcoef, tcoef, h.iteratedDeriv_eq k]
  simp only [useS, h1]

theorem useS_nil : useS p b c₀ [] f = 0 := rfl

theorem useS_zero (l : List Use) : useS p b c₀ l (fun _ => 0) = 0 := by
  have h1 (k : ℕ) : tb p b k (fun _ => 0) = 0 := by simp [tb, tcoef_const]
  simp [useS, h1]

theorem useS_add (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (l : List Use) :
    useS p b c₀ l (fun x => f x + g x) = useS p b c₀ l f + useS p b c₀ l g := by
  induction l with
  | nil => simp [useS]
  | cons u l ih =>
    simp only [useS, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, tb_add hf hg]
    split_ifs <;> ring

theorem useS_const_mul (c : ℝ) (l : List Use) :
    useS p b c₀ l (fun x => c * f x) = c * useS p b c₀ l f := by
  induction l with
  | nil => simp [useS]
  | cons u l ih =>
    simp only [useS, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, tb_const_mul]
    split_ifs <;> ring

theorem useS_sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → ℝ} (hF : ∀ i ∈ s, AnalyticAt ℝ (F i) p)
    (l : List Use) : useS p b c₀ l (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, useS p b c₀ l (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using useS_zero l
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [useS_add (hF i (Finset.mem_insert_self _ _)) (Finset.analyticAt_fun_sum _ fun j hj =>
      hF j (Finset.mem_insert_of_mem hj)), ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

/-! ### Polynomials in `b x - a` -/

theorem pv_add (F H : ℤ[X]) (u : ℝ) : pv (F + H) u = pv F u + pv H u := by simp [pv]

theorem analyticAt_pv (F : ℤ[X]) : AnalyticAt ℝ (fun x => pv F ((b : ℝ) * x - a)) p := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => (b : ℝ) * x - a) p :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (F.map (Int.castRingHom ℝ)) _
    (Set.mem_univ _)).comp h1

theorem tb_pow (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p) (l : ℕ) : ∀ k,
    tb p b k (fun x => ((b : ℝ) * x - a) ^ l * g x) = if l ≤ k then tb p b (k - l) g else 0 := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have h1 : AnalyticAt ℝ (fun x : ℝ => (b : ℝ) * x - a) p :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  induction l with
  | zero => intro k; simp
  | succ l ih =>
    intro k
    have h2 : (fun x => ((b : ℝ) * x - a) ^ (l + 1) * g x) =
        fun x => ((b : ℝ) * x - a) * (((b : ℝ) * x - a) ^ l * g x) := by funext x; ring
    rw [h2, tb, tcoef_mul (g := fun x => ((b : ℝ) * x - a) ^ l * g x) h1 ((h1.pow l).mul hg)]
    simp only [tcoef_line hp]
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_eq_single_of_mem k (by simp) fun n hn hk => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hn; omega), zero_mul]]
      have h3 := ih k
      simp only [Nat.add_sub_cancel_left, ite_true, Nat.add_le_add_iff_right,
        Nat.add_sub_add_right]
      rw [← h3, tb, pow_succ]
      field_simp

/-- The product of a polynomial and a function. -/
theorem tb_pv (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p) (F : ℤ[X]) (k : ℕ) :
    tb p b k (fun x => pv F ((b : ℝ) * x - a) * g x) =
      ∑ l ∈ Finset.range (k + 1), (F.coeff l : ℝ) * tb p b (k - l) g := by
  induction F using Polynomial.induction_on' with
  | add F H hF hH =>
    simp only [pv_add, add_mul, coeff_add, Int.cast_add, Finset.sum_add_distrib]
    rw [tb_add (f := fun x => pv F ((b : ℝ) * x - a) * g x)
      (g := fun x => pv H ((b : ℝ) * x - a) * g x) ((analyticAt_pv F).mul hg)
      ((analyticAt_pv H).mul hg), hF, hH]
  | monomial l c =>
    have h1 : (fun x => pv (monomial l c) ((b : ℝ) * x - a) * g x) =
        fun x => (c : ℝ) * (((b : ℝ) * x - a) ^ l * g x) := by
      funext x; simp [pv, mul_assoc]
    rw [h1, tb_const_mul, tb_pow hb hp hg]
    simp only [coeff_monomial]
    by_cases h2 : l ≤ k
    · rw [ite_eq_left h2, Finset.sum_eq_single_of_mem l (by simp; omega) fun n _ hn => by
        rw [ite_eq_right hn.symm]; simp]
      simp
    · rw [ite_eq_right h2, mul_zero]
      refine (Finset.sum_eq_zero fun n hn => ?_).symm
      rw [ite_eq_right (by have := Finset.mem_range.1 hn; omega)]; simp

/-! ### The functional -/

section Functional

variable (g) (p b M L c₀)

/-- The number for the monomial `n`, for the identity `c₀`. -/
noncomputable def wt (n : ℕ) : ℝ :=
  if n % M = c₀ ∧ n / M ≤ L then tb p b (L - n / M) g else 0

/-- The functional which reads the identity `c₀`. -/
noncomputable def rd : ℤ[X] →+ ℝ where
  toFun P := P.sum fun n c => (c : ℝ) * wt p b M L c₀ g n
  map_zero' := by simp
  map_add' P Q := sum_add_index P Q _ (by simp) (fun _ _ _ => by push_cast; ring)

variable {g p b M L c₀}

theorem rd_mono (n : ℕ) (c : ℤ) : rd p b M L c₀ g (X ^ n * C c) = c * wt p b M L c₀ g n := by
  change (X ^ n * Polynomial.C c).sum (fun n c => (c : ℝ) * wt p b M L c₀ g n) = _
  rw [mul_comm, C_mul_X_pow_eq_monomial, sum_monomial_index _ _ (by simp)]

theorem rd_int_mul (c : ℤ) (P : ℤ[X]) : rd p b M L c₀ g (Polynomial.C c * P) =
    c * rd p b M L c₀ g P := by
  rw [← smul_eq_C_mul, map_zsmul, zsmul_eq_mul]

/-- The digits above the range have no meaning. -/
theorem rd_eq_zero (hM : 0 < M) {P : ℤ[X]} (hP : ∀ k < M * (L + 1), P.coeff k = 0) :
    rd p b M L c₀ g P = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : k < M * (L + 1)
  · change ((P.coeff k : ℤ) : ℝ) * _ = 0
    rw [hP k h1]; simp
  · have h2 : wt p b M L c₀ g k = 0 := by
      refine ite_eq_right fun h2 => ?_
      have := (Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_of_le h2.2)
      rw [mul_comm] at this
      exact h1 this
    change _ * wt p b M L c₀ g k = 0
    rw [h2, mul_zero]

/-- **The value of a polynomial at `B ^ M`, at the place of a use.** -/
theorem rd_shift (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p) (F : ℤ[X]) {c k : ℕ}
    (hc : c < M) (hk : k ≤ L) : rd p b M L c₀ g (X ^ (c + M * (L - k)) * F.comp (X ^ M)) =
      if c = c₀ then tb p b k (fun x => pv F ((b : ℝ) * x - a) * g x) else 0 := by
  rw [tb_pv hb hp hg]
  induction F using Polynomial.induction_on' with
  | add F H hF hH =>
    rw [add_comp, mul_add, map_add, hF, hH]
    simp only [coeff_add, Int.cast_add, add_mul, Finset.sum_add_distrib]
    split_ifs <;> simp
  | monomial l z =>
    have h1 : X ^ (c + M * (L - k)) * (monomial l z).comp (X ^ M) =
        X ^ (c + M * (L - k + l)) * Polynomial.C z := by
      rw [monomial_comp, ← pow_mul, mul_add, ← add_assoc, pow_add _ (c + _)]; ring
    have h2 : (c + M * (L - k + l)) % M = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have h3 : (c + M * (L - k + l)) / M = L - k + l := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
    rw [h1, rd_mono, wt, h2, h3]
    by_cases h4 : c = c₀
    · simp only [h4, true_and, ite_true, coeff_monomial]
      by_cases h5 : l ≤ k
      · rw [ite_eq_left (by omega), Finset.sum_eq_single_of_mem l (by simp; omega) fun n _ hn => by
          rw [ite_eq_right hn.symm]; simp, ite_eq_left rfl]
        congr 2; omega
      · rw [ite_eq_right (by omega), mul_zero]
        refine (Finset.sum_eq_zero fun n hn => ?_).symm
        rw [ite_eq_right (by have := Finset.mem_range.1 hn; omega)]; simp
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.1, mul_zero]

theorem rd_useP (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p) (F : ℤ[X])
    {l : List Use} (hl : ∀ u ∈ l, u.c < M ∧ u.k ≤ L) :
    rd p b M L c₀ g (F.comp (X ^ M) * useP pOps M L l) =
      useS p b c₀ l (fun x => pv F ((b : ℝ) * x - a) * g x) := by
  induction l with
  | nil =>
    change rd p b M L c₀ g (F.comp (X ^ M) * Polynomial.C 0) = 0
    simp
  | cons u l ih =>
    have h1 := hl u List.mem_cons_self
    change rd p b M L c₀ g (F.comp (X ^ M) * (X ^ (u.c + M * (L - u.k)) * Polynomial.C u.v +
      useP pOps M L l)) = _
    rw [mul_add, map_add, ih fun v hv => hl v (List.mem_cons_of_mem _ hv),
      show F.comp (X ^ M) * (X ^ (u.c + M * (L - u.k)) * Polynomial.C u.v) =
        Polynomial.C u.v * (X ^ (u.c + M * (L - u.k)) * F.comp (X ^ M)) by ring, rd_int_mul,
      rd_shift hb hp hg F h1.1 h1.2]
    simp only [useS, List.map_cons, List.sum_cons]
    split_ifs <;> simp

/-- The derivative of a product with a polynomial. -/
theorem tb_deriv (hb : 0 < b) (hg : AnalyticAt ℝ g p) (F : ℤ[X]) (k : ℕ) :
    (b : ℝ) * ((k + 1 : ℕ) * tb p b (k + 1) (fun x => pv F ((b : ℝ) * x - a) * g x)) =
      b * tb p b k (fun x => pv (derivative F) ((b : ℝ) * x - a) * g x) +
        tb p b k (fun x => pv F ((b : ℝ) * x - a) * deriv g x) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have h1 : deriv (fun x => pv F ((b : ℝ) * x - a) * g x) =ᶠ[𝓝 p] fun x =>
      (b : ℝ) * (pv (derivative F) ((b : ℝ) * x - a) * g x) +
        pv F ((b : ℝ) * x - a) * deriv g x := by
    filter_upwards [hg.eventually_analyticAt] with x hx
    have h2 : HasDerivAt (fun x : ℝ => (b : ℝ) * x - a) (b : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (b : ℝ)).sub_const (a : ℝ)
    have h3 : HasDerivAt (fun x => pv F ((b : ℝ) * x - a))
        (pv (derivative F) ((b : ℝ) * x - a) * b) x := by
      have := ((F.map (Int.castRingHom ℝ)).hasDerivAt ((b : ℝ) * x - a)).comp x h2
      rwa [derivative_map] at this
    refine (h3.mul hx.differentiableAt.hasDerivAt).deriv.trans ?_
    ring
  have h2 := (analyticAt_pv (b := b) (a := a) (derivative F)).mul hg
  have h3 : AnalyticAt ℝ (fun x => (b : ℝ) * (pv (derivative F) ((b : ℝ) * x - a) * g x)) p :=
    analyticAt_const.mul h2
  rw [← tb_const_mul (b : ℝ) k, ← tb_add (g := fun x => pv F ((b : ℝ) * x - a) * deriv g x) h3
    ((analyticAt_pv F).mul hg.deriv)]
  have h4 : tb p b k (deriv fun x => pv F ((b : ℝ) * x - a) * g x) = tb p b k fun x =>
      (b : ℝ) * (pv (derivative F) ((b : ℝ) * x - a) * g x) +
        pv F ((b : ℝ) * x - a) * deriv g x := by
    rw [tb, tb, tcoef, tcoef, h1.iteratedDeriv_eq k]
  rw [← h4, tb, tb, tcoef_deriv, pow_succ]
  field_simp

theorem rd_useD (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p) (F : ℤ[X])
    {l : List Use} (hl : ∀ u ∈ l, u.c < M ∧ u.k < L) :
    b * rd p b M L c₀ g (F.comp (X ^ M) * useD pOps M L l) =
      b * useS p b c₀ l (fun x => pv (derivative F) ((b : ℝ) * x - a) * g x) +
        useS p b c₀ l (fun x => pv F ((b : ℝ) * x - a) * deriv g x) := by
  induction l with
  | nil =>
    change _ * rd p b M L c₀ g (F.comp (X ^ M) * Polynomial.C 0) = _
    simp [useS]
  | cons u l ih =>
    have h1 := hl u List.mem_cons_self
    change _ * rd p b M L c₀ g (F.comp (X ^ M) * (X ^ (u.c + M * (L - (u.k + 1))) *
      Polynomial.C (u.v * ((u.k + 1 : ℕ) : ℤ)) + useD pOps M L l)) = _
    rw [mul_add, map_add, mul_add, ih fun v hv => hl v (List.mem_cons_of_mem _ hv),
      show F.comp (X ^ M) * (X ^ (u.c + M * (L - (u.k + 1))) *
        Polynomial.C (u.v * ((u.k + 1 : ℕ) : ℤ))) = Polynomial.C (u.v * ((u.k + 1 : ℕ) : ℤ)) *
          (X ^ (u.c + M * (L - (u.k + 1))) * F.comp (X ^ M)) by ring, rd_int_mul,
      rd_shift hb hp hg F h1.1 h1.2]
    have h2 := tb_deriv (a := a) hb hg F u.k
    simp only [useS, List.map_cons, List.sum_cons]
    split_ifs
    · push_cast at h2 ⊢
      linear_combination (u.v : ℝ) * h2
    · ring

end Functional

/-! ### The polynomials of the program -/

theorem horn_comp (t : ℤ[X]) (b : ℕ) (l : List ℤ) (Y : ℤ[X]) :
    horn pOps (t.comp Y) b l = (horn pOps t b l).comp Y := by
  induction l with
  | nil => exact C_comp.symm
  | cons c l ih =>
    change C _ + t.comp Y * horn pOps (t.comp Y) b l = (C _ + t * horn pOps t b l).comp Y
    rw [ih, add_comp, mul_comp, C_comp]

theorem hornD_comp (t : ℤ[X]) (b : ℕ) (l : List ℤ) (Y : ℤ[X]) :
    hornD pOps (t.comp Y) b l = (hornD pOps t b l).comp Y := by
  induction l with
  | nil => exact C_comp.symm
  | cons c l ih =>
    change horn pOps (t.comp Y) b l + t.comp Y * hornD pOps (t.comp Y) b l =
      (horn pOps t b l + t * hornD pOps t b l).comp Y
    rw [ih, horn_comp, add_comp, mul_comp]

theorem derivative_horn (b : ℕ) (l : List ℤ) :
    derivative (horn pOps (Polynomial.C a + X) b l) = hornD pOps (Polynomial.C a + X) b l := by
  induction l with
  | nil => exact derivative_C.trans Polynomial.C_0.symm
  | cons c l ih =>
    change derivative (Polynomial.C _ + (Polynomial.C a + X) * horn pOps _ b l) = _
    rw [derivative_add, derivative_C, derivative_mul, ih, derivative_add, derivative_C,
      derivative_X, zero_add, zero_add, one_mul]
    rfl

theorem pv_horn (l : List ℤ) (x : ℝ) : (b : ℝ) * pv (horn pOps (C a + X) b l) ((b : ℝ) * x - a) =
    (b : ℝ) ^ l.length * evp l x := by
  induction l with
  | nil =>
    change (b : ℝ) * pv (C 0) _ = _
    simp [pv, evp]
  | cons c l ih =>
    have h1 : pv (horn pOps (C a + X) b (c :: l)) ((b : ℝ) * x - a) = c * (b : ℝ) ^ l.length +
        (b : ℝ) * x * pv (horn pOps (C a + X) b l) ((b : ℝ) * x - a) := by
      change pv (C (c * ((b ^ l.length : ℕ) : ℤ)) + (C a + X) * horn pOps (C a + X) b l) _ = _
      simp [pv]
    rw [h1, evp_cons, List.length_cons, pow_succ]
    linear_combination (b : ℝ) * x * ih

/-- The polynomial for an entry. -/
noncomputable def pol (a : ℤ) (b D : ℕ) (l : List ℤ) : ℤ[X] := poly' pOps b D (C a + X) l

theorem pv_pol (hb : 0 < b) {D : ℕ} {l : List ℤ} (hl : l.length ≤ D + 1) (x : ℝ) :
    pv (pol a b D l) ((b : ℝ) * x - a) = (b : ℝ) ^ D * evp l x := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hb.ne' : (b : ℝ) ≠ 0) ?_
  have h1 : pv (pol a b D l) ((b : ℝ) * x - a) = (b : ℝ) ^ (D + 1 - l.length) *
      pv (horn pOps (C a + X) b l) ((b : ℝ) * x - a) := by
    change pv (C ((b ^ (D + 1 - l.length) : ℕ) : ℤ) * horn pOps (C a + X) b l) _ = _
    simp [pv]
  rw [h1, mul_left_comm, pv_horn, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_succ']
  congr 2; omega

theorem poly'_eq (b D : ℕ) (l : List ℤ) :
    poly' pOps b D (C a + X ^ M) l = (pol a b D l).comp (X ^ M) := by
  have h1 : (Polynomial.C a + X ^ M : ℤ[X]) = (Polynomial.C a + X).comp (X ^ M) := by simp
  change Polynomial.C _ * horn pOps _ b l = (Polynomial.C _ * horn pOps _ b l).comp _
  rw [h1, horn_comp, mul_comp, C_comp]

theorem polyD_eq (b D : ℕ) (l : List ℤ) :
    polyD pOps b D (C a + X ^ M) l = (derivative (pol a b D l)).comp (X ^ M) := by
  have h1 : (Polynomial.C a + X ^ M : ℤ[X]) = (Polynomial.C a + X).comp (X ^ M) := by simp
  change Polynomial.C _ * hornD pOps _ b l = (derivative (Polynomial.C _ * horn pOps _ b l)).comp _
  rw [derivative_C_mul, derivative_horn, h1, hornD_comp, mul_comp, C_comp]

theorem horn_one (l : List ℤ) (u : ℝ) : pv (horn pOps X 1 l) u = evp l u := by
  induction l with
  | nil => change pv (Polynomial.C 0) u = 0; simp [pv]
  | cons c l ih =>
    rw [evp_cons, ← ih]
    change pv (Polynomial.C (c * ((1 ^ l.length : ℕ) : ℤ)) + X * horn pOps X 1 l) u = _
    simp [pv]

/-! ### The digits of one cell -/

/-- The sum over two lists, for a second list that is not longer than `R`. -/
theorem zipS_eq {δ ε ε' : Type} (Λ : ℤ[X] →+ ℝ) {f : δ → ε' → ℤ[X]} {φ : δ → ε → ℝ} {w : ε → ε'}
    (dx : δ) (dy : ε) (h1 : ∀ y, φ dx y = 0) (h2 : ∀ x, φ x dy = 0) (l : List δ) :
    ∀ (t : List ε) (R : ℕ), (∀ x ∈ l, ∀ y ∈ t, Λ (f x (w y)) = φ x y) → t.length ≤ R →
      Λ (zipS pOps f l (t.map w)) = ∑ c ∈ Finset.range R, φ (l.getD c dx) (t.getD c dy) := by
  have h0 : Λ (Polynomial.C 0) = 0 := by rw [Polynomial.C_0, map_zero]
  induction l with
  | nil => intro t R _ _; exact h0.trans (by simp [h1])
  | cons x l ih =>
    intro t R h hR
    cases t with
    | nil => exact h0.trans (by simp [h2])
    | cons y t =>
      obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by simp at hR; omega⟩
      change Λ (f x (w y) + zipS pOps f l (t.map w)) = _
      rw [map_add, h x List.mem_cons_self y List.mem_cons_self,
        ih t R (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          (by simpa using hR), Finset.sum_range_succ', add_comm]
      simp

/-- The uses of the equation `i` in the order `n`. -/
def usesOf (K : ℕ) (ms : List (List (List (List Use)))) (n i : ℕ) : List Use :=
  look [] K (at' [] ms n) i

theorem look_nil {γ : Type} (d : γ) (K i : ℕ) : look d K [] i = d := rfl

variable {D K O : ℕ} {ms : List (List (List (List Use)))} {us : List (List Use)}

theorem useS_eq_zero (l : List Use) {h : ℝ → ℝ} (h0 : ∀ x, h x = 0) : useS p b c₀ l h = 0 := by
  rw [funext h0, useS_zero]

/-- **The digits of one cell** for the identity `c₀`. -/
theorem rd_cell (hb : 0 < b) (hp : (b : ℝ) * p = a) (hg : AnalyticAt ℝ g p)
    {e : List (List ℤ)} {ent : List (ℕ × List (List ℤ))} {n j : ℕ} {q : List (List ℤ)}
    (hm : ∀ n i, ∀ u ∈ usesOf K ms n i, u.c < M ∧ u.k < L)
    (hu : ∀ l ∈ us, ∀ u ∈ l, u.c < M ∧ u.k ≤ L) (hO : ms.length ≤ O)
    (he : ∀ l ∈ e, l.length ≤ D + 1) (hent : ∀ x ∈ ent, ∀ l ∈ x.2, l.length ≤ D + 1) :
    rd p b M L c₀ g (cell pOps b D K (envOf pOps a M L ms us) e ent n q j) =
      (∑ r ∈ Finset.range us.length, useS p b c₀ (us.getD r []) fun x =>
        evp (q.getD r []) ((b : ℝ) * x - a) * g x) +
      ((∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) j) fun x =>
          (b : ℝ) ^ D * evp (e.getD c []) x * deriv g x) -
        (ent.map fun x => ∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) x.1)
          fun y => (b : ℝ) ^ D * evp (x.2.getD c []) y * g y).sum) := by
  have hdrop : (ms.drop n).length ≤ O - n := by rw [List.length_drop]; omega
  have hget (c : ℕ) : (ms.drop n).getD c [] = at' [] ms (n + c) := by
    rw [at'_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
  have hms (y : List (List (List Use))) (hy : y ∈ ms) (i : ℕ) :
      ∀ u ∈ look [] K y i, u.c < M ∧ u.k < L := by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hy
    have h1 := hm n i
    rwa [usesOf, at'_eq, List.getD_eq_getElem _ _ hn] at h1
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hpol : pol a b D [] = 0 := by
    change Polynomial.C _ * Polynomial.C 0 = (0 : ℤ[X])
    simp
  have hdr (y : List (List (List Use))) (hy : y ∈ ms.drop n) : y ∈ ms := List.mem_of_mem_drop hy
  have hrow : rd p b M L c₀ g (zipS pOps (fun l h => horn pOps (X ^ M) 1 l * h) q
      (us.map (useP pOps M L))) = ∑ r ∈ Finset.range us.length, useS p b c₀ (us.getD r [])
        fun x => evp (q.getD r []) ((b : ℝ) * x - a) * g x := by
    refine zipS_eq (φ := fun l u => useS p b c₀ u fun x => evp l ((b : ℝ) * x - a) * g x) _ [] []
      (fun u => useS_eq_zero _ fun x => zero_mul _) (fun _ => useS_nil) q us _ ?_ le_rfl
    intro l _ u hu'
    have h1 : horn pOps (X ^ M) 1 l = (horn pOps X 1 l).comp (X ^ M) := by
      rw [← horn_comp, X_comp]
    rw [h1, rd_useP hb hp hg _ (hu u hu')]
    simp only [horn_one]
  have hP (i : ℕ) (F : ℤ[X]) (y : List (List (List Use))) (hy : y ∈ ms) :
      rd p b M L c₀ g (F.comp (X ^ M) * look (Polynomial.C 0) K
        (y.map (List.map (useP pOps M L))) i) =
          useS p b c₀ (look [] K y i) fun x => pv F ((b : ℝ) * x - a) * g x := by
    have h1 := look_map (useP pOps M L) [] K y i
    rw [show Polynomial.C 0 = useP pOps M L [] from rfl, h1]
    exact rd_useP hb hp hg F fun u hu => ⟨(hms y hy i u hu).1, (hms y hy i u hu).2.le⟩
  have hent' : rd p b M L c₀ g (entS pOps b D K (Polynomial.C a + X ^ M)
      ((ms.map (List.map (List.map (useP pOps M L)))).drop n) ent) =
        (ent.map fun x => ∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) x.1)
          fun y => (b : ℝ) ^ D * evp (x.2.getD c []) y * g y).sum := by
    rw [← List.map_drop]
    induction ent with
    | nil => change rd p b M L c₀ g (Polynomial.C 0) = 0; simp
    | cons x l ih =>
      change rd p b M L c₀ g (zipS pOps _ x.2 _ + entS pOps b D K _ _ l) = _
      rw [map_add, ih fun x hx => hent x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons]
      congr 1
      refine (zipS_eq (φ := fun l y => useS p b c₀ (look [] K y x.1) fun x =>
        (b : ℝ) ^ D * evp l x * g x) _ [] [] (fun u => useS_eq_zero _ fun x => by simp [evp])
        (fun _ => useS_nil) x.2 _ (O - n) ?_ hdrop).trans ?_
      · intro l hl y hy
        change rd p b M L c₀ g (poly' pOps b D (Polynomial.C a + X ^ M) l * _) = _
        rw [poly'_eq]
        refine (hP x.1 _ y (hdr y hy)).trans ?_
        simp only [pv_pol hb (hent x List.mem_cons_self l hl)]
      · exact Finset.sum_congr rfl fun c _ => by rw [hget]; rfl
  have hder : b * rd p b M L c₀ g (zipS pOps (fun q T => poly' pOps b D (Polynomial.C a + X ^ M) q *
        look (Polynomial.C 0) K T j) e ((ms.map (List.map (List.map (useD pOps M L)))).drop n)) -
      b * rd p b M L c₀ g (zipS pOps (fun q T => polyD pOps b D (Polynomial.C a + X ^ M) q *
        look (Polynomial.C 0) K T j) e ((ms.map (List.map (List.map (useP pOps M L)))).drop n)) =
      ∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) j) fun x =>
          (b : ℝ) ^ D * evp (e.getD c []) x * deriv g x := by
    rw [← List.map_drop, ← List.map_drop]
    rw [zipS_eq (φ := fun l y => useS p b c₀ (look [] K y j) (fun x =>
        pv (derivative (pol a b D l)) ((b : ℝ) * x - a) * g x) + (b : ℝ)⁻¹ *
          useS p b c₀ (look [] K y j) fun x => (b : ℝ) ^ D * evp l x * deriv g x) _ [] []
        (fun u => by
          rw [useS_eq_zero _ fun x => by simp [hpol, pv], useS_eq_zero _ fun x => by simp [evp]]
          simp)
        (fun _ => by rw [look_nil, useS_nil, useS_nil]; simp) e _ (O - n) ?_ hdrop,
      zipS_eq (φ := fun l y => useS p b c₀ (look [] K y j) fun x =>
        pv (derivative (pol a b D l)) ((b : ℝ) * x - a) * g x) _ [] []
        (fun u => useS_eq_zero _ fun x => by simp [hpol, pv]) (fun _ => useS_nil) e _ (O - n)
        (fun l _ y hy => by rw [polyD_eq]; exact hP j _ y (hdr y hy)) hdrop,
      ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [add_sub_cancel_left, mul_inv_cancel_left₀ hb', hget]; rfl
    · intro l hl y hy
      have h1 := look_map (useD pOps M L) [] K y j
      refine mul_left_cancel₀ hb' ?_
      rw [poly'_eq, show Polynomial.C 0 = useD pOps M L [] from rfl, h1,
        rd_useD hb hp hg _ (hms y (hdr y hy) j), mul_add, mul_inv_cancel_left₀ hb']
      simp only [pv_pol hb (he l hl)]
  rw [← hrow, ← hder, ← hent']
  change rd p b M L c₀ g (_ + (Polynomial.C ((b : ℕ) : ℤ) * (_ + Polynomial.C (-1) * _) +
    Polynomial.C (-1) * _)) = _
  rw [map_add, map_add, rd_int_mul, rd_int_mul, map_add, rd_int_mul]
  have key (A B E F : ℝ) : A + ((b : ℤ) * (B + (-1 : ℤ) * E) + (-1 : ℤ) * F) =
      A + (b * B - b * E - F) := by push_cast; ring
  exact key _ _ _ _

/-! ### All cells -/

/-- The entries of the row `r` in the table `Q`, which has the entries by functions and orders. -/
noncomputable def rowQ {N : ℕ} {o : Fin N → ℕ} (Q : List (List (List (List ℤ)))) (r : ℕ) (x : ℝ)
    (i : Ord o) : ℝ := evp (((Q.getD i.1 []).getD i.2 []).getD r []) x

theorem sum_diag (O : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.range O, ∑ c ∈ Finset.range (O - n), F (n + c) c n =
      ∑ m ∈ Finset.range O, ∑ c ∈ Finset.range (m + 1), F m c (m - c) := by
  rw [← Finset.sum_range_diag_flip O fun n c => F (n + c) c n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h1 : c ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  rw [Nat.sub_sub_self h1, Nat.sub_add_cancel h1]

section Cells

variable {N : ℕ} {o : Fin N → ℕ}

/-- A row, applied to a vector, order by order. -/
theorem sum_ordFun (A : ℕ → ℕ → ℝ) (v : Ord o → ℝ) (hO : ∀ i, o i < O) :
    ∑ n ∈ Finset.range O, ∑ j : Fin N, A n j * ordFun o v n j =
      ∑ i : Ord o, A i.2 i.1 * v i := by
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 (n : Fin (o j + 1)) : A n j * v ⟨j, n⟩ = A n j * ordFun o v n j := by
    have h2 : ∃ hj : (j : ℕ) < N, (n : ℕ) < o ⟨j, hj⟩ + 1 := ⟨j.2, n.2⟩
    rw [ordFun, dite_eq_left h2]
  rw [Finset.sum_congr rfl fun n _ => h1 n,
    Fin.sum_univ_eq_sum_range (fun n => A n j * ordFun o v n j) (o j + 1)]
  refine (Finset.sum_subset (Finset.range_mono (hO j)) fun n _ hn => ?_).symm
  rw [ordFun, dite_eq_right fun h => hn (Finset.mem_range.2 h.2), mul_zero]

theorem ordFun_eq (G : ℝ → Ord o → ℝ) (n j : ℕ) :
    (∃ i, ∀ x, ordFun o (G x) n j = G x i) ∨ ∀ x, ordFun o (G x) n j = 0 := by
  by_cases h : ∃ hj : j < N, n < o ⟨j, hj⟩ + 1
  · exact .inl ⟨_, fun x => dite_eq_left h⟩
  · exact .inr fun x => dite_eq_right h

theorem analyticAt_ordFun {G : ℝ → Ord o → ℝ} (hG : AnalyticAt ℝ G p) (n j : ℕ) :
    AnalyticAt ℝ (fun x => ordFun o (G x) n j) p := by
  rcases ordFun_eq G n j with ⟨i, h⟩ | h
  · simp only [h]; exact analyticAt_pi_iff.1 hG i
  · simp only [h]; exact analyticAt_const

theorem deriv_ordFun {G : ℝ → Ord o → ℝ} (hG : AnalyticAt ℝ G p) (n j : ℕ) :
    deriv (fun x => ordFun o (G x) n j) =ᶠ[𝓝 p] fun x => ordFun o (deriv G x) n j := by
  filter_upwards [hG.eventually_analyticAt] with x hx
  by_cases h : ∃ hj : j < N, n < o ⟨j, hj⟩ + 1
  · simp only [ordFun, dite_eq_left h]
    rw [deriv_pi fun i => (analyticAt_pi_iff.1 hx i).differentiableAt]
  · simp only [ordFun, dite_eq_right h, deriv_const]

theorem analyticAt_evp' (l : List ℤ) : AnalyticAt ℝ (evp l) p := by
  simpa using analyticAt_evp (p := p) (a := 0) (b := 1) l

/-- The entries of a column, sorted by their equations. -/
theorem sum_ent {S : List Col} {j : ℕ} (hG : AnalyticAt ℝ g p) (U : ℕ → List Use) (c : ℕ) (z : ℝ)
    (h : ∀ x ∈ (S.getD j default).ent, x.1 < N) :
    ((S.getD j default).ent.map fun x => useS p b c₀ (U x.1) fun y =>
      z * evp (x.2.getD c []) y * g y).sum =
        ∑ i : Fin N, useS p b c₀ (U i) fun y => z * (coeff S c i j y * g y) := by
  simp only [coeff]
  generalize (S.getD j default).ent = l at h
  have hA (l : List (ℕ × List (List ℤ))) (i : ℕ) : AnalyticAt ℝ (fun y =>
      z * ((l.map fun p => if p.1 = i then evp (p.2.getD c []) y else 0).sum * g y)) p := by
    refine analyticAt_const.mul (AnalyticAt.mul ?_ hG)
    induction l with
    | nil => exact analyticAt_const
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine AnalyticAt.add ?_ ih
      split_ifs
      · exact analyticAt_evp' _
      · exact analyticAt_const
  induction l with
  | nil => simp [useS_zero]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have h1 (i : Fin N) : (useS p b c₀ (U i) fun y => z * (((x :: l).map fun p =>
        if p.1 = (i : ℕ) then evp (p.2.getD c []) y else 0).sum * g y)) =
        (if x.1 = i then useS p b c₀ (U i) (fun y => z * evp (x.2.getD c []) y * g y) else 0) +
          useS p b c₀ (U i) fun y => z * ((l.map fun p =>
            if p.1 = (i : ℕ) then evp (p.2.getD c []) y else 0).sum * g y) := by
      split_ifs with h2
      · rw [← useS_add (f := fun y => z * evp (x.2.getD c []) y * g y)
          ((analyticAt_const.mul (analyticAt_evp' _)).mul hG) (hA l i)]
        congr 1; funext y
        simp only [List.map_cons, List.sum_cons, ite_eq_left h2]; ring
      · simp only [List.map_cons, List.sum_cons, ite_eq_right h2, zero_add]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
    congr 1
    have h2 : x.1 < N := h x List.mem_cons_self
    rw [Finset.sum_eq_single (⟨x.1, h2⟩ : Fin N) (fun i _ hi => ?_) (by simp)]
    · simp
    · exact ite_eq_right fun h3 => hi (Fin.ext h3.symm)

/-- **The meaning of the cells.** The equations of the system hold near `p` for the orders up to
`o i`, only these equations are used, and the digits of all cells vanish. Then in the identity `c₀`
the sum of the further rows, applied to the solution, vanishes. -/
theorem cells_sound {G : ℝ → Ord o → ℝ} {S : List Col} {Q : List (List (List (List ℤ)))}
    (hb : 0 < b) (hp : (b : ℝ) * p = a) (hG : AnalyticAt ℝ G p) (hM : 0 < M)
    (heq : ∀ (i : Fin N) (n : Fin (o i + 1)), ∀ᶠ x in 𝓝 p,
      ∑ c ∈ Finset.range (n + 1), lead S c i x * ordFun o (deriv G x) (n - c) i =
        ∑ c ∈ Finset.range (n + 1), ∑ j : Fin N, coeff S c i j x * ordFun o (G x) (n - c) j)
    (hm : ∀ n i, ∀ u ∈ usesOf K ms n i, u.c < M ∧ u.k < L)
    (ho : ∀ n (i : Fin N), usesOf K ms n i = [] ∨ n ≤ o i)
    (hu : ∀ l ∈ us, ∀ u ∈ l, u.c < M ∧ u.k ≤ L)
    (hdeg : ∀ j : Fin N, (∀ l ∈ (S.getD j default).e, l.length ≤ D + 1) ∧
      ∀ x ∈ (S.getD j default).ent, x.1 < N ∧ ∀ l ∈ x.2, l.length ≤ D + 1)
    (hc : ∀ (j : Fin N), ∀ n ≤ o j, ∀ k < M * (L + 1),
      (cell pOps b D K (envOf pOps a M L ms us) (S.getD j default).e (S.getD j default).ent n
        ((Q.getD j []).getD n []) j).coeff k = 0) :
    ∑ r ∈ Finset.range us.length, useS p b c₀ (us.getD r [])
      (fun x => ∑ i, rowQ Q r ((b : ℝ) * x - a) i * G x i) = 0 := by
  obtain ⟨O, hO, hO'⟩ : ∃ O, ms.length ≤ O ∧ ∀ i, o i < O :=
    ⟨max ms.length (Finset.univ.sup o + 1), le_max_left _ _, fun i =>
      lt_max_of_lt_right (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  have hg := analyticAt_ordFun (p := p) hG
  -- the sum of the values of all cells
  have h1 (n : ℕ) (j : Fin N) := rd_cell (c₀ := c₀) (a := a) (us := us)
    (q := (Q.getD j []).getD n []) (n := n) (j := j) hb hp (hg n j) hm hu hO (hdeg j).1
    fun x hx => ((hdeg j).2 x hx).2
  have h2 (n : ℕ) (j : Fin N) : rd p b M L c₀ (fun x => ordFun o (G x) n j)
      (cell pOps b D K (envOf pOps a M L ms us) (S.getD j default).e (S.getD j default).ent n
        ((Q.getD j []).getD n []) j) = 0 := by
    by_cases h3 : n ≤ o j
    · exact rd_eq_zero hM (hc j n h3)
    · have h4 : (fun x => ordFun o (G x) n j) = fun _ => 0 := funext fun x =>
        dite_eq_right fun h => h3 (Nat.lt_succ_iff.1 h.2)
      rw [h4]
      refine Finset.sum_eq_zero fun k _ => ?_
      change _ * wt p b M L c₀ (fun _ => 0) k = 0
      simp [wt, tb, tcoef_const]
  have h3 := Finset.sum_eq_zero (s := Finset.range O) fun n _ =>
    Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin N))) fun j _ => (h1 n j).symm.trans (h2 n j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h3
  -- the rows
  have h4 : ∑ n ∈ Finset.range O, ∑ j : Fin N, ∑ r ∈ Finset.range us.length,
      (useS p b c₀ (us.getD r []) fun x => evp (((Q.getD j []).getD n []).getD r [])
        ((b : ℝ) * x - a) * ordFun o (G x) n j) =
      ∑ r ∈ Finset.range us.length, useS p b c₀ (us.getD r [])
        (fun x => ∑ i, rowQ Q r ((b : ℝ) * x - a) i * G x i) := by
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h5 (n : ℕ) (j : Fin N) : AnalyticAt ℝ (fun x => evp (((Q.getD j []).getD n []).getD r [])
        ((b : ℝ) * x - a) * ordFun o (G x) n j) p := (analyticAt_evp _).mul (hg n j)
    rw [Finset.sum_congr rfl fun n _ => (useS_sum _ (fun j _ => h5 n j) _).symm,
      ← useS_sum _ fun n _ => Finset.analyticAt_fun_sum _ fun j _ => h5 n j]
    congr 1; funext x
    exact sum_ordFun (fun n j => evp (((Q.getD j []).getD n []).getD r []) ((b : ℝ) * x - a)) (G x)
      hO'
  rw [h4] at h3
  -- the equations
  have h5 (n : ℕ) (j : Fin N) : (((S.getD j default).ent).map fun x =>
      ∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) x.1)
        fun y => (b : ℝ) ^ D * evp (x.2.getD c []) y * ordFun o (G y) n j).sum =
      ∑ c ∈ Finset.range (O - n), ∑ i : Fin N, useS p b c₀ (usesOf K ms (n + c) i)
        fun y => (b : ℝ) ^ D * (coeff S c i j y * ordFun o (G y) n j) := by
    rw [← Finset.sum_congr rfl fun c _ => sum_ent (b := b) (c₀ := c₀) (hg n j)
      (fun i => usesOf K ms (n + c) i) c ((b : ℝ) ^ D) fun x hx => ((hdeg j).2 x hx).1]
    generalize (S.getD j default).ent = l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have h6 : ∑ n ∈ Finset.range O, ∑ j : Fin N, ∑ c ∈ Finset.range (O - n),
      (useS p b c₀ (usesOf K ms (n + c) j) fun x => (b : ℝ) ^ D *
        evp ((S.getD j default).e.getD c []) x * deriv (fun x => ordFun o (G x) n j) x) =
      ∑ n ∈ Finset.range O, ∑ j : Fin N, (((S.getD j default).ent).map fun x =>
        ∑ c ∈ Finset.range (O - n), useS p b c₀ (usesOf K ms (n + c) x.1)
          fun y => (b : ℝ) ^ D * evp (x.2.getD c []) y * ordFun o (G y) n j).sum := by
    simp only [h5]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N))) (t := Finset.range _)]
    rw [sum_diag O fun m c n => ∑ j : Fin N, useS p b c₀ (usesOf K ms m j) fun x => (b : ℝ) ^ D *
        evp ((S.getD j default).e.getD c []) x * deriv (fun x => ordFun o (G x) n j) x,
      sum_diag O fun m c n => ∑ j : Fin N, ∑ i : Fin N, useS p b c₀ (usesOf K ms m i)
        fun y => (b : ℝ) ^ D * (coeff S c i j y * ordFun o (G y) n j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm
      (s := Finset.range _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases ho m i with h7 | h7
    · simp [h7, useS_nil]
    have h8 (c : ℕ) : AnalyticAt ℝ (fun x => (b : ℝ) ^ D *
        evp ((S.getD i default).e.getD c []) x * ordFun o (deriv G x) (m - c) i) p :=
      (analyticAt_const.mul (analyticAt_evp' _)).mul (analyticAt_ordFun hG.deriv _ i)
    have h9 (c : ℕ) (j : Fin N) : AnalyticAt ℝ
        (fun y => (b : ℝ) ^ D * (coeff S c i j y * ordFun o (G y) (m - c) j)) p := by
      refine analyticAt_const.mul (AnalyticAt.mul ?_ (hg _ _))
      unfold coeff
      induction (S.getD j default).ent with
      | nil => exact analyticAt_const
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine AnalyticAt.add ?_ ih
        split_ifs
        · exact analyticAt_evp' _
        · exact analyticAt_const
    have h10 (c : ℕ) : (useS p b c₀ (usesOf K ms m i) fun x => (b : ℝ) ^ D *
        evp ((S.getD i default).e.getD c []) x * deriv (fun x => ordFun o (G x) (m - c) i) x) =
        useS p b c₀ (usesOf K ms m i) fun x => (b : ℝ) ^ D *
          evp ((S.getD i default).e.getD c []) x * ordFun o (deriv G x) (m - c) i :=
      useS_congr ((deriv_ordFun hG (m - c) i).mono fun x hx => by simp only [hx]) _
    rw [Finset.sum_congr rfl fun c _ => h10 c,
      ← useS_sum _ fun c _ => h8 c,
      Finset.sum_congr rfl fun c _ => (useS_sum _ (fun j _ => h9 c j) _).symm,
      ← useS_sum _ fun c _ => Finset.analyticAt_fun_sum _ fun j _ => h9 c j]
    refine useS_congr ((heq i ⟨m, Nat.lt_succ_of_le h7⟩).mono fun x hx => ?_) _
    simp only [lead] at hx
    simp only [← Finset.mul_sum, mul_assoc]
    rw [hx]
  rwa [h6, sub_self, add_zero] at h3

end Cells

end QED.FourLoop.Passage.Packed
