/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.System
public import QED.FourLoop.SetThree.Num.Statement
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Expansions in `d - 4`

`F d x` is a finite family of functions with an expansion in `d - 4` up to the order `K`: the
coefficients `g l x` are analytic for `x > 0`, and the remainders have limits (`Expansion`). In
general one order is not enough to determine the limit of a target: its row may have a pole at
`d = 4`, and a condition on the functions may vanish for `d → 4`.

The coefficients are used as one family. Each function `i` has its own highest order `o i`, so the
index is a pair of `i` and an order up to `o i` (`Ord o`). The matrix is block triangular: the
order `n` of the function `i` contains the order `b ≤ n` of the function `j` with the coefficient
`A (n - b) i j` of the expansion of the matrix of the system.

* `Expansion.solution`: the coefficients solve the block triangular system at `d = 4`;
* `Expansion.target_eq`: the limit of a target whose row has a pole of the order `P`, in terms of
  the coefficients;
* `Expansion.pole_eq`: if the target converges, the coefficients of the poles vanish;
* `Expansion.relation`: a relation between the functions at one point `x₁`, which holds up to a
  term smaller than `(d - 4) ^ P`, gives one relation between the coefficients for each order.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix Asymptotics
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims toFour_pos tendsto_sub_four Near Small)

/-! ### Remainders of expansions -/

/-- The remainder of the order `n`: `(u - ∑ l < n, h ^ l * α l) / h ^ n`. -/
noncomputable def expRem (h : ℝ) (α : ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => (expRem h α u n - α n) / h

/-- The coefficients of a product. -/
def conv (α β : ℕ → ℝ) (n : ℕ) : ℝ := ∑ a ∈ Finset.range (n + 1), α a * β (n - a)

theorem expRem_mul (h : ℝ) (α β : ℕ → ℝ) (u v : ℝ) (n : ℕ) :
    expRem h (conv α β) (u * v) n =
      ∑ a ∈ Finset.range n, α a * expRem h β v (n - a) + expRem h α u n * v := by
  induction n with
  | zero => simp [expRem]
  | succ n ih =>
    have h1 : ∀ a ∈ Finset.range n, α a * expRem h β v (n + 1 - a) =
        (α a * expRem h β v (n - a) - α a * β (n - a)) / h := fun a ha => by
      rw [show n + 1 - a = (n - a) + 1 by have := Finset.mem_range.1 ha; omega, expRem]
      ring
    rw [expRem, ih, Finset.sum_range_succ, Finset.sum_congr rfl h1, ← Finset.sum_div,
      Finset.sum_sub_distrib, conv, Finset.sum_range_succ, Nat.sub_self,
      show n + 1 - n = 0 + 1 by omega, expRem, expRem, expRem]
    ring

theorem expRem_add (h : ℝ) (α β : ℕ → ℝ) (u v : ℝ) (n : ℕ) :
    expRem h (fun l => α l + β l) (u + v) n = expRem h α u n + expRem h β v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expRem, ih]; ring

theorem expRem_zero (h u : ℝ) (n : ℕ) : expRem h (fun _ => 0) u n = u / h ^ n := by
  induction n with
  | zero => simp [expRem]
  | succ n ih => rw [expRem, ih, sub_zero, div_div, pow_succ]

theorem expRem_congr {h : ℝ} {α β : ℕ → ℝ} (u : ℝ) {n : ℕ} (hn : ∀ l < n, α l = β l) :
    expRem h α u n = expRem h β u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [expRem, expRem, ih fun l hl => hn l (by omega), hn n (by omega)]

theorem expRem_sum {κ : Type*} (s : Finset κ) (h : ℝ) (α : κ → ℕ → ℝ) (u : κ → ℝ) (n : ℕ) :
    expRem h (fun l => ∑ j ∈ s, α j l) (∑ j ∈ s, u j) n = ∑ j ∈ s, expRem h (α j) (u j) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expRem_zero]
  | insert j s hj ih => simp only [Finset.sum_insert hj, expRem_add, ih]

theorem hasDerivAt_expRem {h : ℝ} {α : ℕ → ℝ → ℝ} {α' : ℕ → ℝ} {u : ℝ → ℝ} {u' x : ℝ} {n : ℕ}
    (hα : ∀ l < n, HasDerivAt (α l) (α' l) x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun x => expRem h (fun l => α l x) (u x) n) (expRem h α' u' n) x := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact ((ih fun l hl => hα l (by omega)).sub (hα n (by omega))).div_const h

/-- The remainder of a product tends to the coefficient of the product. -/
theorem tendsto_expRem_mul {Ω : Type*} {l : Filter Ω} {h : Ω → ℝ} (hh : ∀ᶠ ω in l, h ω ≠ 0)
    {α β : ℕ → Ω → ℝ} {u v : Ω → ℝ} {a b : ℕ → ℝ} {n : ℕ}
    (h1 : ∀ k < n, Tendsto (α k) l (𝓝 (a k)))
    (hu : Tendsto (fun ω => expRem (h ω) (fun k => α k ω) (u ω) n) l (𝓝 (a n)))
    (hv : ∀ k ≤ n, Tendsto (fun ω => expRem (h ω) (fun k => β k ω) (v ω) k) l (𝓝 (b k))) :
    Tendsto (fun ω => expRem (h ω) (conv (fun k => α k ω) fun k => β k ω) (u ω * v ω) n) l
      (𝓝 (conv a b n)) := by
  have h2 := (tendsto_finsetSum (Finset.range n) fun k hk =>
    (h1 k (Finset.mem_range.1 hk)).mul (hv (n - k) (Nat.sub_le n k))).add
      (hu.mul (hv 0 (Nat.zero_le n)))
  rw [conv, Finset.sum_range_succ, Nat.sub_self]
  refine h2.congr' ?_
  filter_upwards [hh] with ω h3
  rw [expRem_mul]
  rfl

/-! ### The expansion of a family -/

variable {ι : Type*} [Fintype ι] {F r : ℝ → ℝ → ι → ℝ} {B : ℝ → ℝ → Matrix ι ι ℝ}
  {A : ℕ → ℝ → Matrix ι ι ℝ} {g : ℕ → ℝ → ι → ℝ} {bad : Finset ℝ} {K : ℕ} {o : ι → ℕ}

/-- **The expansion up to the order `K`**, locally uniform in `x > 0`, with analytic
coefficients. -/
structure Expansion (F : ℝ → ℝ → ι → ℝ) (K : ℕ) (g : ℕ → ℝ → ι → ℝ) : Prop where
  lim : ∀ n ≤ K, ∀ i, ∀ x₀, 0 < x₀ → Tendsto (fun p : ℝ × ℝ =>
    expRem (p.1 - 4) (fun l => g l p.2 i) (F p.1 p.2 i) n) (toFour ×ˢ 𝓝 x₀) (𝓝 (g n x₀ i))
  smooth : ∀ n ≤ K, AnalyticOnNhd ℝ (g n) (Ioi 0)

/-- **A system for `F` near `d = 4`** outside the finite set `bad`. The equation of the function `i`
is known up to a remainder smaller than `(d - 4) ^ o i`, and its coefficients have expansions up to
the order `o i`. -/
structure SystemTo (F r : ℝ → ℝ → ι → ℝ) (B : ℝ → ℝ → Matrix ι ι ℝ) (A : ℕ → ℝ → Matrix ι ι ℝ)
    (o : ι → ℕ) (bad : Finset ℝ) : Prop where
  deriv : Near bad fun d x => HasDerivAt (F d) (B d x *ᵥ F d x + r d x) x
  rest : ∀ i, Small bad fun d x => r d x i / (d - 4) ^ o i
  matrix : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
    expRem (p.1 - 4) (fun l => A l p.2 i j) (B p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀) (𝓝 (A n x₀ i j))
  cont : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → ContinuousAt (fun x => A n x i j) x₀

/-- The remainder of the order `n`, if the rest after `n` terms is `h ^ n * w`. -/
theorem expRem_eq {h : ℝ} (hh : h ≠ 0) (α : ℕ → ℝ) (n : ℕ) (w : ℝ) :
    expRem h α (∑ i ∈ Finset.range n, h ^ i * α i + h ^ n * w) n = w := by
  induction n generalizing w with
  | zero => simp [expRem]
  | succ n ih =>
    rw [expRem, Finset.sum_range_succ, add_assoc, show h ^ n * α n + h ^ (n + 1) * w =
      h ^ n * (α n + h * w) by ring, ih, add_sub_cancel_left, mul_div_cancel_left₀ _ hh]

/-- **An expansion with one more term** and a remainder that has limits is an `Expansion`. -/
theorem Expansion.of_sum {R : ι → ℝ × ℝ → ℝ}
    (h1 : ∀ i n, AnalyticOnNhd ℝ (fun x => g n x i) (Ioi 0))
    (h2 : ∀ i, ∀ x₀ : ℝ, 0 < x₀ → ∃ v, Tendsto (R i) (toFour ×ˢ 𝓝 x₀) (𝓝 v))
    (h3 : ∀ i, ∀ p : ℝ × ℝ, p.1 ≠ 4 → F p.1 p.2 i =
      ∑ n ∈ Finset.range (K + 1), (p.1 - 4) ^ n * g n p.2 i + (p.1 - 4) ^ (K + 1) * R i p) :
    Expansion F K g where
  smooth n _ x hx := analyticAt_pi_iff.2 fun i => h1 i n x hx
  lim n hn i x₀ h0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨v, hv⟩ := h2 i x₀ h0
    have hy := tendsto_sub_four x₀
    have h4 : Tendsto (fun p : ℝ × ℝ =>
        ∑ l ∈ Finset.range (q + 1), (p.1 - 4) ^ l * g (n + l) p.2 i +
        (p.1 - 4) ^ (q + 1) * R i p) (toFour ×ˢ 𝓝 x₀) (𝓝 (g n x₀ i)) := by
      have h5 := (tendsto_finsetSum (Finset.range (q + 1)) fun l _ => (hy.pow l).mul
        ((h1 i (n + l) x₀ h0).continuousAt.tendsto.comp (tendsto_snd (f := toFour)))).add
          ((hy.pow (q + 1)).mul hv)
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
        rw [zero_pow (Nat.succ_ne_zero l), zero_mul], zero_pow (Nat.succ_ne_zero q)] at h5
      simpa using h5
    refine h4.congr' ?_
    filter_upwards [toFour_pos x₀] with p hp
    rw [h3 i p (sub_ne_zero.1 hp.ne'), add_assoc n q 1, Finset.sum_range_add _ n (q + 1), add_assoc,
      show ∑ l ∈ Finset.range (q + 1), (p.1 - 4) ^ (n + l) * g (n + l) p.2 i +
        (p.1 - 4) ^ (n + (q + 1)) * R i p = (p.1 - 4) ^ n * (∑ l ∈ Finset.range (q + 1),
          (p.1 - 4) ^ l * g (n + l) p.2 i + (p.1 - 4) ^ (q + 1) * R i p) by
        rw [mul_add, Finset.mul_sum, pow_add _ n (q + 1), mul_assoc]
        exact congrArg (· + _) (Finset.sum_congr rfl fun l _ => by ring)]
    exact (expRem_eq hp.ne' (fun l => g l p.2 i) n _).symm

/-- The coefficients solve the equations outside `bad`, also if the functions `F` have the expansion
only there. -/
theorem hasDerivAt_of_lim (hl : ∀ n ≤ K, ∀ i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => g l p.2 i) (F p.1 p.2 i) n) (toFour ×ˢ 𝓝 x₀) (𝓝 (g n x₀ i)))
    (hs : ∀ n ≤ K, AnalyticOnNhd ℝ (g n) (Ioi 0)) (hS : SystemTo F r B A o bad) {i : ι}
    {n : ℕ} (hn : n ≤ o i) (hK : o i ≤ K) {x : ℝ} (hx : 0 < x) (hb : x ∉ bad) :
    HasDerivAt (fun x => g n x i) (∑ j, conv (fun a => A a x i j) (fun b => g b x j) n) x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  have hnb : ∀ᶠ y in 𝓝 x, 0 < y ∧ y ∉ bad :=
    (lt_mem_nhds hx).and (bad.finite_toSet.isClosed.isOpen_compl.mem_nhds hb)
  have hg (l : ℕ) (hl : l ≤ K) (j : ι) : ContinuousAt (fun y => g l y j) x :=
    continuousAt_pi.1 (hs l hl x hx).continuousAt j
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (toFour ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hpos := toFour_pos x
  -- the derivative of the remainder converges
  have h1 : Tendsto (fun p : ℝ × ℝ => expRem (p.1 - 4)
      (fun l => ∑ j, conv (fun a => A a p.2 i j) (fun b => g b p.2 j) l)
      ((B p.1 p.2 *ᵥ F p.1 p.2 + r p.1 p.2) i) n) (toFour ×ˢ 𝓝 x)
      (𝓝 (∑ j, conv (fun a => A a x i j) (fun b => g b x j) n)) := by
    have h2 : Tendsto (fun p : ℝ × ℝ => ∑ j, expRem (p.1 - 4)
        (conv (fun a => A a p.2 i j) fun b => g b p.2 j) (B p.1 p.2 i j * F p.1 p.2 j) n)
        (toFour ×ˢ 𝓝 x) (𝓝 (∑ j, conv (fun a => A a x i j) (fun b => g b x j) n)) :=
      tendsto_finsetSum _ fun j _ => tendsto_expRem_mul (hpos.mono fun p hp => hp.ne')
        (α := fun a p => A a p.2 i j) (β := fun b p => g b p.2 j)
        (a := fun a => A a x i j) (b := fun b => g b x j)
        (fun k hk => (hS.cont i j k (by omega) x hx hb).tendsto.comp hsnd)
        (hS.matrix i j n hn x hx hb) fun k hk => hl k (by omega) j x hx hb
    have h3 : Tendsto (fun p : ℝ × ℝ => r p.1 p.2 i / (p.1 - 4) ^ n) (toFour ×ˢ 𝓝 x) (𝓝 0) := by
      have h4 := (hS.rest i x hx hb).mul ((tendsto_sub_four x).pow (o i - n))
      rw [zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [hpos] with p hp
      rw [← Nat.add_sub_of_le hn, pow_add, Nat.add_sub_cancel_left]
      have := hp.ne'
      field_simp
    have h5 := h2.add h3
    rw [add_zero] at h5
    refine h5.congr fun p => ?_
    rw [← expRem_zero, ← expRem_sum, ← expRem_add]
    simp [mulVec, dotProduct]
  have hA : ContinuousAt (fun y => ∑ j, conv (fun a => A a y i j) (fun b => g b y j) n) x :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a ha =>
      (hS.cont i j a (by have := Finset.mem_range.1 ha; omega) x hx hb).mul
        (hg (n - a) (by omega) j)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := toFour)
    (f := fun d y => expRem (d - 4) (fun l => g l y i) (F d y i) n)
    (f' := fun d y => expRem (d - 4)
      (fun l => ∑ j, conv (fun a => A a y i j) (fun b => g b y j) l)
      ((B d y *ᵥ F d y + r d y) i) n)
    (g' := fun y => ∑ j, conv (fun a => A a y i j) (fun b => g b y j) n) ?_ ?_ ?_
  · rw [tendstoUniformlyOnFilter_iff_tendsto]
    exact ((hA.tendsto.comp tendsto_snd).prodMk_nhds h1).mono_right (nhds_le_uniformity _)
  · filter_upwards [hS.deriv x hx hb, tendsto_snd.eventually hnb] with p h2 h3
    exact hasDerivAt_expRem (α := fun l y => g l y i)
      (fun l hl => ih l hl (by omega) h3.1 h3.2) (hasDerivAt_pi.1 h2 i)
  · filter_upwards [hnb] with y hy
    exact (hl n (by omega) i y hy.1 hy.2).comp tendsto_single

theorem Expansion.hasDerivAt (hF : Expansion F K g) (hS : SystemTo F r B A o bad) {i : ι}
    {n : ℕ} (hn : n ≤ o i) (hK : o i ≤ K) {x : ℝ} (hx : 0 < x) (hb : x ∉ bad) :
    HasDerivAt (fun x => g n x i) (∑ j, conv (fun a => A a x i j) (fun b => g b x j) n) x :=
  hasDerivAt_of_lim (fun n hn i x₀ h0 _ => hF.lim n hn i x₀ h0) hF.smooth hS hn hK hx hb

/-! ### The coefficients as one family -/

/-- The pairs of a function `i` and an order up to `o i`. -/
abbrev Ord (o : ι → ℕ) := (i : ι) × Fin (o i + 1)

/-- The coefficients of the expansion as one family. -/
def coefs (o : ι → ℕ) (g : ℕ → ℝ → ι → ℝ) (x : ℝ) (s : Ord o) : ℝ := g s.2 x s.1

/-- **The block triangular matrix.** -/
def blockMat (o : ι → ℕ) (A : ℕ → ℝ → Matrix ι ι ℝ) (x : ℝ) : Matrix (Ord o) (Ord o) ℝ :=
  of fun s t => if (t.2 : ℕ) ≤ s.2 then A (s.2 - t.2) x s.1 t.1 else 0

/-- A sum over the orders of the functions, if the coefficients vanish for the missing orders. -/
theorem sum_ord (o : ι → ℕ) (c : ι → ℕ → ℝ) (n : ℕ) (h : ∀ j b, b ≤ n → o j < b → c j b = 0) :
    ∑ t : Ord o, (if (t.2 : ℕ) ≤ n then c t.1 t.2 else 0) = ∑ j, ∑ b ∈ Finset.range (n + 1),
      c j b := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range fun b => if b ≤ n then c j b else 0, ← Finset.sum_filter]
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_
  · have := Finset.mem_filter.1 hb
    exact Finset.mem_range.2 (by omega)
  · have h1 := Finset.mem_range.1 hb
    refine h j b (by omega) ?_
    by_contra h2
    exact hb' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩)

variable {e' : Ord o → ℝ → ℝ} {m' : Ord o → Ord o → ℝ → ℝ}

theorem analytic_coefs (hs : ∀ n ≤ K, AnalyticOnNhd ℝ (g n) (Ioi 0)) (hK : ∀ i, o i ≤ K) :
    AnalyticOnNhd ℝ (coefs o g) (Ioi 0) := fun x hx => analyticAt_pi_iff.2 fun s =>
  analyticAt_pi_iff.1 (hs s.2 (by have := hK s.1; omega) x hx) s.1

/-- The coefficients solve the block triangular system, also if the functions `F` have the expansion
only outside `bad`. -/
theorem solution_of_lim (hl : ∀ n ≤ K, ∀ i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => g l p.2 i) (F p.1 p.2 i) n) (toFour ×ˢ 𝓝 x₀) (𝓝 (g n x₀ i)))
    (hs : ∀ n ≤ K, AnalyticOnNhd ℝ (g n) (Ioi 0)) (hS : SystemTo F r B A o bad)
    (hK : ∀ i, o i ≤ K) (hc : Coeffs e' m' bad)
    (hm : ∀ x, 0 < x → x ∉ bad → mat e' m' x = blockMat o A x)
    (hA : ∀ i j a, o j + a < o i → ∀ x, 0 < x → x ∉ bad → A a x i j = 0) :
    Solution e' m' (coefs o g) := by
  refine solution_of_hasDerivAt hc (analytic_coefs hs hK) fun x hx hb => ?_
  refine hasDerivAt_pi.2 fun s => ?_
  obtain ⟨i, n, hn⟩ := s
  refine (hasDerivAt_of_lim hl hs hS (Nat.lt_succ_iff.1 hn) (hK i) hx hb).congr_deriv ?_
  rw [hm x hx hb]
  simp only [mulVec, dotProduct, blockMat, of_apply, coefs, ite_mul, zero_mul]
  rw [sum_ord o (fun j b => A (n - b) x i j * g b x j) n fun j b h1 h2 => by
    rw [hA i j (n - b) (by omega) x hx hb, zero_mul]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.1 hb
  rw [show n + 1 - 1 - b = n - b by omega, show n - (n - b) = b by omega]

/-- **The coefficients solve the block triangular system**, at all `x > 0`. The orders are closed:
if the coefficient of the order `a` of the matrix entry `(i, j)` is not zero, then `j` has at least
the order `o i - a`. -/
theorem Expansion.solution (hF : Expansion F K g) (hS : SystemTo F r B A o bad)
    (hK : ∀ i, o i ≤ K) (hc : Coeffs e' m' bad)
    (hm : ∀ x, 0 < x → x ∉ bad → mat e' m' x = blockMat o A x)
    (hA : ∀ i j a, o j + a < o i → ∀ x, 0 < x → x ∉ bad → A a x i j = 0) :
    Solution e' m' (coefs o g) :=
  solution_of_lim (fun n hn i x₀ h0 _ => hF.lim n hn i x₀ h0) hF.smooth hS hK hc hm hA

/-! ### Rows at one point -/

variable {s : ℝ → ι → ℝ} {τ : ℕ → ι → ℝ} {P : ℕ} {x₁ : ℝ}

/-- The row for the coefficient of the order `n` of `s d ⬝ᵥ F d x₁`. -/
def ordRow (o : ι → ℕ) (τ : ℕ → ι → ℝ) (n : ℕ) (t : Ord o) : ℝ :=
  if (t.2 : ℕ) ≤ n then τ (n - t.2) t.1 else 0

theorem ordRow_dot (hτ : ∀ i a, a ≤ P → o i + a < P → τ a i = 0) {n : ℕ} (hn : n = P) (x : ℝ) :
    ordRow o τ n ⬝ᵥ coefs o g x = ∑ i, conv (fun a => τ a i) (fun b => g b x i) n := by
  subst hn
  simp only [dotProduct, ordRow, coefs, ite_mul, zero_mul]
  rw [sum_ord o (fun j b => τ (n - b) j * g b x j) n fun j b h1 h2 => by
    rw [hτ j (n - b) (by omega) (by omega), zero_mul]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.1 hb
  rw [show n + 1 - 1 - b = n - b by omega, show n - (n - b) = b by omega]

/-- The expansion of a row applied to the functions at a point. -/
theorem Expansion.tendsto_row (hF : Expansion F K g) (hP : P ≤ K) (h1 : 0 < x₁)
    (hs : ∀ i, ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) (fun l => τ l i) (s d i) n) toFour
      (𝓝 (τ n i))) {n : ℕ} (hn : n ≤ P) :
    Tendsto (fun d => expRem (d - 4) (fun l => ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) l)
      (s d ⬝ᵥ F d x₁) n) toFour (𝓝 (∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) n)) := by
  have hh : ∀ᶠ d : ℝ in toFour, d - 4 ≠ 0 := toFour_dims.mono fun d hd => (sub_pos.2 hd.1).ne'
  refine (tendsto_finsetSum Finset.univ fun i _ => tendsto_expRem_mul hh (α := fun a _ => τ a i)
    (β := fun b _ => g b x₁ i) (fun k _ => tendsto_const_nhds) (hs i n hn)
      fun k hk => (hF.lim k (by omega) i x₁ h1).comp tendsto_single).congr fun d => ?_
  rw [← expRem_sum]
  rfl

/-- If `s d ⬝ᵥ F d x₁`, divided by `(d - 4) ^ P`, converges, then the coefficients below the order
`P` vanish, and the limit is the coefficient of the order `P`. -/
theorem Expansion.row_eq (hF : Expansion F K g) (hP : P ≤ K) (h1 : 0 < x₁)
    (hs : ∀ i, ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) (fun l => τ l i) (s d i) n) toFour
      (𝓝 (τ n i))) {L : ℝ}
    (hL : Tendsto (fun d => (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 L)) :
    (∀ n < P, ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) n = 0) ∧
      ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) P = L := by
  have hh : ∀ᶠ d : ℝ in toFour, d - 4 ≠ 0 := toFour_dims.mono fun d hd => (sub_pos.2 hd.1).ne'
  have hy : Tendsto (fun d : ℝ => d - 4) toFour (𝓝 0) :=
    (tendsto_sub_four 0).comp tendsto_single
  have key (n : ℕ) (hn : n ≤ P)
      (h0 : ∀ l < n, ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) l = 0) :
      ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) n = L * 0 ^ (P - n) := by
    refine tendsto_nhds_unique (hF.tendsto_row hP h1 hs hn) ((hL.mul (hy.pow (P - n))).congr' ?_)
    filter_upwards [hh] with d hd
    rw [expRem_congr (β := fun _ => 0) _ h0, expRem_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
  have h0 : ∀ n < P, ∑ i, conv (fun a => τ a i) (fun b => g b x₁ i) n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rw [key n hn.le fun l hl => ih l hl (by omega), zero_pow (by omega), mul_zero]
  exact ⟨h0, by simpa using key P le_rfl h0⟩

/-- **The limit of the target**, whose row `s d / (d - 4) ^ P` may have a pole. If the coefficient
of the order `a` of `s` at the function `i` is not zero, then `i` has at least the order `P - a`. -/
theorem Expansion.target_eq (hF : Expansion F K g) (hP : P ≤ K) (h1 : 0 < x₁)
    (hs : ∀ i, ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) (fun l => τ l i) (s d i) n) toFour
      (𝓝 (τ n i))) (hτ : ∀ i a, a ≤ P → o i + a < P → τ a i = 0) {T : ℝ → ℝ} {L : ℝ}
    (ht : Tendsto (fun d => T d - (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 0))
    (hT : Tendsto T toFour (𝓝 L)) : L = ordRow o τ P ⬝ᵥ coefs o g x₁ := by
  have h2 : Tendsto (fun d => (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 L) := by
    simpa using hT.sub ht
  rw [ordRow_dot hτ rfl, (hF.row_eq hP h1 hs h2).2]

/-- **The finite target gives relations**: if the target converges, then the coefficients of the
negative powers of `d - 4` vanish. -/
theorem Expansion.pole_eq (hF : Expansion F K g) (hP : P ≤ K) (h1 : 0 < x₁)
    (hs : ∀ i, ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) (fun l => τ l i) (s d i) n) toFour
      (𝓝 (τ n i))) {T : ℝ → ℝ} {L : ℝ}
    (ht : Tendsto (fun d => T d - (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 0))
    (hT : Tendsto T toFour (𝓝 L)) {n : ℕ} (hn : n < P)
    (hτ : ∀ i a, a ≤ n → o i + a < n → τ a i = 0) : ordRow o τ n ⬝ᵥ coefs o g x₁ = 0 := by
  have h2 : Tendsto (fun d => (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 L) := by
    simpa using hT.sub ht
  rw [ordRow_dot hτ rfl, (hF.row_eq hP h1 hs h2).1 n hn]

/-- **Relations at one point**, one for each order `n ≤ P`, from a relation between the functions
that holds up to a term smaller than `(d - 4) ^ P`. -/
theorem Expansion.relation (hF : Expansion F K g) (hP : P ≤ K) (h1 : 0 < x₁)
    (hs : ∀ i, ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) (fun l => τ l i) (s d i) n) toFour
      (𝓝 (τ n i))) (ht : Tendsto (fun d => (s d ⬝ᵥ F d x₁) / (d - 4) ^ P) toFour (𝓝 0)) {n : ℕ}
    (hn : n ≤ P) (hτ : ∀ i a, a ≤ n → o i + a < n → τ a i = 0) :
    ordRow o τ n ⬝ᵥ coefs o g x₁ = 0 := by
  rw [ordRow_dot hτ rfl]
  obtain ⟨h2, h3⟩ := hF.row_eq hP h1 hs ht
  rcases hn.lt_or_eq with h | rfl
  exacts [h2 n h, h3]

end QED.FourLoop.Passage
