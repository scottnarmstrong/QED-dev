/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Finite
public import QED.FourLoop.Passage.Row
import QED.FourLoop.LoopB.Limits
import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Groups with a closed electron loop: the number from the data

The limit of the target for `d → 4` is determined by the coefficients of the functions in the
expansion in `d - 4`. The function `i` is used up to the order `o i`. With `o = 0` these are the
functions at `d = 4`. Higher orders are needed if the row of the target has a pole at `d = 4`, or
if a condition on the functions is of higher order in `d - 4`.

* `Orders`, `Orders.Passed`: the data of the expansion of the system and of the row of the target,
  and the finite checks;
* `exists_expansion`: the functions have an expansion to every order if they are bounded;
* `Rel`, `Rel.Passed`: a relation between the functions that holds only at `x = 1`, or that does not
  follow from the system at `d = 4`, with its certificate;
* `Solved`: everything that the data have to satisfy; `Solved.near`: then the limit of the target
  is the number `c`, up to `ε`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.LoopB.Families (slopeSide seedsOk seedsOk_spec OpOne)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims)

variable {N : ℕ}

/-- **The data of the orders in `d - 4`.** The function `i` is used up to the order `o i`, at most
`K`. `A n` is the coefficient of the order `n` of the matrix. The row of the target has a pole of
the order at most `P`, and `τ n` is its coefficient of the order `n - P`. The block triangular
system at `d = 4` is `e s G s' = ∑ t, m s t G t`, where `s` and `t` are pairs of a function and an
order. -/
structure Orders (N : ℕ) where
  K : ℕ
  o : Fin N → ℕ
  A : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ
  P : ℕ
  τ : ℕ → Fin N → ℝ
  e : Ord o → ℝ → ℝ
  m : Ord o → Ord o → ℝ → ℝ

/-- **The finite checks of the orders.** -/
structure Orders.Passed (J : Orders N) (D : Red N) : Prop where
  le : ∀ i, J.o i ≤ J.K
  pole : J.P ≤ J.K
  /-- The certificates of the system: the condition is `ρ + k i + o i + 4 < E`. -/
  row : ∀ i, (D.row i).Ok D.S (slopeSide (D.S i)) (D.k i + J.o i)
  /-- The expansion of the matrix: identities between polynomials. -/
  matrix : ∀ i j, ∀ n ≤ J.o i, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad → Tendsto (fun p : ℝ × ℝ =>
    expRem (p.1 - 4) (fun l => J.A l p.2 i j) (D.sys p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
      (𝓝 (J.A n x₀ i j))
  cont : ∀ i j, ∀ n ≤ J.o i, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad → ContinuousAt (fun x => J.A n x i j) x₀
  coeffs : Coeffs J.e J.m D.bad
  mat_eq : ∀ x, 0 < x → x ∉ D.bad → mat J.e J.m x = blockMat J.o J.A x
  /-- The orders are closed. -/
  closed : ∀ i j a, J.o j + a < J.o i → ∀ x, 0 < x → x ∉ D.bad → J.A a x i j = 0
  /-- The expansion of the row of the target. -/
  target : ∀ i, ∀ n ≤ J.P, Tendsto (fun d => expRem (d - 4) (fun l => J.τ l i)
    ((d - 4) ^ J.P * D.tar d i) n) toFour (𝓝 (J.τ n i))
  targetClosed : ∀ i a, a ≤ J.P → J.o i + a < J.P → J.τ a i = 0

/-- **The functions have expansions to every order**, if they are bounded near `d = 4`. -/
theorem exists_expansion {S : Fin N → Side} {k : Fin N → ℕ}
    (hS : ∀ i, seedsOk (S i) = true)
    (hb : ∀ i, ∀ x₀ : ℝ, 0 < x₀ →
      (fun p : ℝ × ℝ => fam S k p.1 p.2 i) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ)) (K : ℕ) :
    ∃ g, Expansion (fam S k) K g := by
  choose g R h1 h2 h3 using fun i => QED.FourLoop.LoopB.Families.expansion_side (l := toFour)
    (S := S i) (fun u hu => by
      obtain ⟨k, hk⟩ := seedsOk_spec (hS i) u hu
      exact ⟨hk.fam ▸ k.2, hk.num⟩) nhdsWithin_le_nhds
      (toFour_dims.mono fun d hd => irr_of_dims hd) (hb i)
    (K + 1)
  exact ⟨fun n x i => g i n x, Expansion.of_sum (R := R) h1 h2 h3⟩

/-- The target in the form of `Expansion.target_eq`. -/
theorem Red.Passed.target_pow {D : Red N} {T : ℝ → ℝ} (h : D.Passed T) (P : ℕ) :
    Tendsto (fun d => T d - ((fun i => (d - 4) ^ P * D.tar d i) ⬝ᵥ fam D.S D.k d 1) / (d - 4) ^ P)
      toFour (𝓝 0) := by
  refine h.target.congr' ?_
  filter_upwards [toFour_dims] with d hd
  have h1 : (d - 4) ^ P ≠ 0 := pow_ne_zero P (sub_pos.2 hd.1).ne'
  congr 1
  simp only [dotProduct, mul_assoc]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ h1]

/-! ### Relations at `x = 1` -/

/-- **A relation between the coefficients at `x = 1`** with its certificate. The combination `b` is
a row applied to the functions; if `b` is empty, this is a relation between the functions. The
certificate is divided by `(d - 4) ^ κ` and afterwards multiplied by `(d - 4) ^ z`. The row has
a pole of the order at most `P`, and `τ a` is its coefficient of the order `a - P`. The relation
is the one of the order `n - P`. -/
structure Rel (N : ℕ) where
  C : Cert N
  b : Side
  κ : ℕ
  z : ℕ
  P : ℕ
  τ : ℕ → Fin N → ℝ
  n : ℕ

/-- The row of the relation, on the pairs of a function and an order. -/
def Rel.row (R : Rel N) (o : Fin N → ℕ) : Ord o → ℝ := ordRow o R.τ R.n

/-- **The checks of a relation at `x = 1`.** -/
structure Rel.Passed (R : Rel N) (D : Red N) (o : Fin N → ℕ) (K : ℕ) : Prop where
  ok : R.C.Ok D.S R.b R.κ
  tab : R.C.tab.All (OpOne R.C.P)
  lead : ((R.C.P.pol R.C.g₀).coeff R.C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0
  /-- It is true if `b` is empty, and for `κ < z` if the labels of `b` converge. -/
  small : Tendsto (fun d : ℝ => (d - 4) ^ R.z *
    ((sideVal (lab d 1) 1 ((d : ℂ) - 4) R.b).re / (d - 4) ^ R.κ)) toFour (𝓝 0)
  pole : R.P ≤ K
  le : R.n ≤ R.P
  /-- The expansion of the row. -/
  row : ∀ i, ∀ n ≤ R.P, Tendsto (fun d => expRem (d - 4) (fun l => R.τ l i)
    ((d - 4) ^ (R.P + R.z) * R.C.coeff D.k R.κ d 1 i) n) toFour (𝓝 (R.τ n i))
  closed : ∀ i a, a ≤ R.n → o i + a < R.n → R.τ a i = 0

/-- **The relation holds for the coefficients of the functions.** It need not follow from the system
at `d = 4`. -/
theorem Rel.Passed.eq_zero {R : Rel N} {D : Red N} {o : Fin N → ℕ} {K : ℕ} {g : ℕ → ℝ → Fin N → ℝ}
    (h : R.Passed D o K) (hg : Expansion (fam D.S D.k) K g) : R.row o ⬝ᵥ coefs o g 1 = 0 := by
  refine hg.relation h.pole one_pos h.row ?_ h.le h.closed
  have h1 : Tendsto (fun d : ℝ => (d - 4) ^ R.z) toFour (𝓝 (0 ^ R.z)) :=
    (((continuous_id.sub continuous_const).pow R.z).tendsto' (4 : ℝ) _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have h2 := h.small.sub (h1.mul (h.ok.tendsto_one h.tab h.lead D.k))
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [toFour_dims] with d hd
  have h3 : (d - 4) ^ R.P ≠ 0 := pow_ne_zero _ (sub_pos.2 hd.1).ne'
  rw [mul_sub, sub_sub_cancel, eq_div_iff h3]
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, pow_add]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The condition at `x = 1` that a finite list of relations gives. -/
def relCond (o : Fin N → ℕ) (Rs : List (Rel N)) (v : Ord o → ℝ) : Prop :=
  ∀ R ∈ Rs, R.row o ⬝ᵥ v = 0

/-- **What the data must satisfy.** The row `W` acts on the pairs of a function and an order. At its
end point `x = 1` it may use the relations `Rs`, in the same way as those which follow from the
smoothness of the solutions. -/
structure Solved (T : ℝ → ℝ) (D : Red N) (J : Orders N) (W : RowData (Ord J.o))
    (Rs : List (Rel N)) (c ε : ℝ) : Prop where
  red : D.Passed T
  orders : J.Passed D
  /-- The functions are bounded for `d → 4` at each fixed `x > 0` outside a finite set. -/
  finite : ∀ i, ∃ B : Set ℝ, B.Finite ∧ ∀ x : ℝ, 0 < x → x ∉ B →
    (fun d : ℝ => fam D.S D.k d x i) =O[toFour] fun _ => (1 : ℝ)
  row : W.Passed J.e J.m (ordRow J.o J.τ J.P) (relCond J.o Rs)
  one : W.p 0 = 1
  rels : ∀ R ∈ Rs, R.Passed D J.o J.K
  bounds : ∀ g, Expansion (fam D.S D.k) J.K g → Solution J.e J.m (coefs J.o g) →
    W.Bounded (coefs J.o g)
  start : ∀ g, Expansion (fam D.S D.k) J.K g → Solution J.e J.m (coefs J.o g) →
    Tendsto (fun x => W.lam W.K x ⬝ᵥ coefs J.o g x) atTop (𝓝 c)
  total : W.total ≤ ε

/-- **The number from the data.** -/
theorem Solved.near {T : ℝ → ℝ} {D : Red N} {J : Orders N} {W : RowData (Ord J.o)}
    {Rs : List (Rel N)} {c ε A : ℝ} (h : Solved T D J W Rs c ε)
    (hA : Tendsto T toFour (𝓝 A)) : |A - c| ≤ ε := by
  have hJ := h.orders
  choose B hf hb using h.finite
  obtain ⟨g, hg⟩ := exists_expansion h.red.seeds (finite_of_outside h.red.seeds hf hb) J.K
  have hs := hg.solution (h.red.system hJ.row hJ.matrix hJ.cont) hJ.le hJ.coeffs hJ.mat_eq hJ.closed
  have ht := hg.target_eq hJ.pole one_pos hJ.target hJ.targetClosed (h.red.target_pow J.P) hA
  have h1 := h.row.near hs (h.bounds g hg hs) (by
    rw [h.one]
    exact fun R hR => (h.rels R hR).eq_zero hg)
    (h.start g hg hs)
  rw [h.one, ← ht] at h1
  exact h1.trans h.total

end QED.FourLoop.LoopB.Passage
