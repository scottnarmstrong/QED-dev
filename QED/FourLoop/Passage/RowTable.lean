/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Orders
public import QED.Quadrature.PackedGrowth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Matrix

/-!
# The stored system

The system at `d = 4` for the coefficients of the functions in powers of `d - 4` is given by
polynomials `e_c` and `m_c`, the coefficients of `(d - 4) ^ c` of the leading coefficients and of
the entries of the system for general `d`. The equation of the order `n` of the function `i` is

  `∑ c ≤ n, e_c i * G (i, n - c)' = ∑ c ≤ n, ∑ j, m_c i j * G (j, n - c)`.

So no power of `e_0` occurs, and the polynomials are stored once for all orders. They are stored by
columns (`Col`), because the tests of a row need the columns.

* `lead`, `coeff`: the functions given by the stored lists;
* `leadMat`, `coeffMat`: the block triangular matrices of both sides;
* `leadMat_mul`: the matrix `blockMat o A` of the system satisfies `leadMat * A = coeffMat`;
* `Solution.lead_eq`: the equations for a solution;
* `cols`, `withCols`: the lists from one number for each column.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Matrix Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

/-- One column of the system: the leading coefficient of the function `j`, and the entries of the
column `j`, each with the number `i` of its row. The polynomials are lists of coefficients, and the
element with the number `c` of a list of polynomials belongs to `(d - 4) ^ c`. -/
structure Col where
  /-- the leading coefficient -/
  e : List (List ℤ)
  /-- the entries -/
  ent : List (ℕ × List (List ℤ))

instance : Inhabited Col := ⟨⟨[], []⟩⟩

/-- The value of a polynomial, given by the list of its coefficients. -/
def evp (l : List ℤ) (x : ℝ) : ℝ := l.foldr (fun c v => (c : ℝ) + x * v) 0

@[simp] theorem evp_nil (x : ℝ) : evp [] x = 0 := rfl

theorem evp_cons (c : ℤ) (l : List ℤ) (x : ℝ) : evp (c :: l) x = c + x * evp l x := rfl

/-- The coefficient of `(d - 4) ^ c` of the leading coefficient of the equation `i`. -/
def lead (S : List Col) (c i : ℕ) (x : ℝ) : ℝ := evp ((S.getD i default).e.getD c []) x

/-- The coefficient of `(d - 4) ^ c` of the entry `(i, j)`. -/
def coeff (S : List Col) (c i j : ℕ) (x : ℝ) : ℝ :=
  ((S.getD j default).ent.map fun p => if p.1 = i then evp (p.2.getD c []) x else 0).sum

/-- The product of a row with a column of the matrix. -/
theorem sum_coeff {N : ℕ} (S : List Col) (c j : ℕ) (x : ℝ) (y : ℕ → ℝ)
    (h : ∀ p ∈ (S.getD j default).ent, p.1 < N) :
    ∑ i : Fin N, y i * coeff S c i j x =
      ((S.getD j default).ent.map fun p => y p.1 * evp (p.2.getD c []) x).sum := by
  simp only [coeff]
  generalize (S.getD j default).ent = l at h
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    congr 1
    have h1 : p.1 < N := h p (List.mem_cons_self ..)
    rw [Finset.sum_eq_single (⟨p.1, h1⟩ : Fin N) (fun i _ hi => ?_) (by simp)]
    · simp
    · rw [ite_eq_right fun h2 => hi (Fin.ext h2.symm), mul_zero]

/-! ### The block triangular matrices -/

variable {N : ℕ} {o : Fin N → ℕ}

/-- The matrix of the leading coefficients. -/
def leadMat (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Matrix (Ord o) (Ord o) ℝ :=
  blockMat o (fun c x => diagonal fun i => lead S c i x) x

/-- The matrix of the right side. -/
def coeffMat (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Matrix (Ord o) (Ord o) ℝ :=
  blockMat o (fun c x => of fun i j => coeff S c i j x) x

/-- **The matrix of the system.** If the coefficients `A a` of the expansion of the matrix satisfy
the equations that come from `e * A = m`, then this holds for the block triangular matrices. -/
theorem leadMat_mul {S : List Col} {A : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ} {x : ℝ}
    (h : ∀ i j, ∀ n ≤ o i, ∑ c ∈ range (n + 1), lead S (n - c) i x * A c x i j = coeff S n i j x) :
    leadMat S o x * blockMat o A x = coeffMat S o x := by
  ext ⟨i, n⟩ ⟨j, b⟩
  have hn : (n : ℕ) ≤ o i := Nat.lt_succ_iff.1 n.2
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · simp only [leadMat, coeffMat, blockMat, of_apply, diagonal_apply_eq]
    rw [Fin.sum_univ_eq_sum_range (fun c => (if c ≤ (n : ℕ) then lead S (n - c) i x else 0) *
      if (b : ℕ) ≤ c then A (c - b) x i j else 0)]
    split_ifs with hb
    · rw [← h i j (n - b) (by omega)]
      refine Finset.sum_bij_ne_zero (fun c _ _ => c - b) (fun c _ h2 => ?_)
        (fun c _ h2 c' _ h3 h4 => ?_) (fun c hc h2 => ⟨c + b, ?_, ?_, ?_⟩) fun c _ h2 => ?_
      · have h3 : c ≤ n := by by_contra h3; simp [h3] at h2
        simp only [mem_range]; omega
      · have h5 : (b : ℕ) ≤ c := by by_contra h5; simp [h5] at h2
        have h6 : (b : ℕ) ≤ c' := by by_contra h6; simp [h6] at h3
        omega
      · have := mem_range.1 hc
        simp only [mem_range]; omega
      · have := mem_range.1 hc
        rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel,
          show (n : ℕ) - (c + b) = n - b - c by omega]
        exact h2
      · simp
      · have h3 : c ≤ n := by by_contra h3; simp [h3] at h2
        have h5 : (b : ℕ) ≤ c := by by_contra h5; simp [h5] at h2
        rw [ite_eq_left h3, ite_eq_left h5, show (n : ℕ) - b - (c - b) = n - c by omega]
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h3 : (b : ℕ) ≤ c
      · rw [ite_eq_right (by omega), zero_mul]
      · rw [ite_eq_right h3, mul_zero]
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp [leadMat, blockMat, diagonal_apply_ne _ (Ne.symm hk)]

theorem continuous_evp (l : List ℤ) : Continuous (evp l) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

theorem continuous_lead (S : List Col) (c i : ℕ) : Continuous (lead S c i) := continuous_evp _

theorem continuous_coeff (S : List Col) (c i j : ℕ) : Continuous (coeff S c i j) := by
  unfold coeff
  induction (S.getD j default).ent with
  | nil => simpa using continuous_const
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    split_ifs
    exacts [continuous_evp _, continuous_const]

/-- **The equations for a solution**, at every `x > 0`. The last hypothesis is `leadMat_mul`. -/
theorem Solution.leadMat_mulVec {e : Ord o → ℝ → ℝ} {m : Ord o → Ord o → ℝ → ℝ} {bad : Finset ℝ}
    {G : ℝ → Ord o → ℝ} (hG : Solution e m G) (hc : Coeffs e m bad) {S : List Col}
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x) {x : ℝ} (hx : 0 < x) :
    leadMat S o x *ᵥ deriv G x = coeffMat S o x *ᵥ G x := by
  have hl : Continuous (leadMat S o) := continuous_matrix fun s t => by
    simp only [leadMat, blockMat, of_apply, diagonal_apply]
    split_ifs
    exacts [continuous_lead _ _ _, continuous_const, continuous_const]
  have hr : Continuous (coeffMat S o) := continuous_matrix fun s t => by
    simp only [coeffMat, blockMat, of_apply]
    split_ifs
    exacts [continuous_coeff _ _ _ _, continuous_const]
  have h1 : ContinuousAt (fun y => leadMat S o y *ᵥ deriv G y) x :=
    continuousAt_pi.2 fun s => tendsto_finsetSum _ fun t _ =>
      ((hl.matrix_elem s t).continuousAt (x := x)).mul
        (continuousAt_pi.1 (hG.smooth x hx).deriv.continuousAt t)
  have h2 : ContinuousAt (fun y => coeffMat S o y *ᵥ G y) x :=
    continuousAt_pi.2 fun s => tendsto_finsetSum _ fun t _ =>
      ((hr.matrix_elem s t).continuousAt (x := x)).mul
        (continuousAt_pi.1 (hG.smooth x hx).continuousAt t)
  refine tendsto_nhds_unique ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    (h2.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto _ (nhdsWithin x {x}ᶜ) _)
  have h3 : ∀ᶠ y in nhds x, y ∉ (bad.erase x : Finset ℝ) :=
    (bad.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds hx)] with y h4 h5 h6
  have h7 : y ∉ bad := fun h => h4 (Finset.mem_erase.2 ⟨h5, h⟩)
  rw [(hG.hasDerivAt hc h6 h7).deriv, mulVec_mulVec, hS y h6 h7]

/-- The coefficients of the functions with all numbers, zero for the missing orders. -/
def ordFun (o : Fin N → ℕ) (v : Ord o → ℝ) (n j : ℕ) : ℝ :=
  if h : ∃ hj : j < N, n < o ⟨j, hj⟩ + 1 then v ⟨⟨j, h.1⟩, ⟨n, h.2⟩⟩ else 0

/-- A row of a block triangular matrix, times a vector. -/
theorem blockMat_mulVec (A : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ) (x : ℝ) (v : Ord o → ℝ) (i : Fin N)
    (n : Fin (o i + 1)) : (blockMat o A x *ᵥ v) ⟨i, n⟩ =
      ∑ c ∈ range (n + 1), ∑ j : Fin N, A c x i j * ordFun o v (n - c) j := by
  rw [← Finset.sum_range_reflect, Finset.sum_comm]
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  let g (b : ℕ) : ℝ := (if b ≤ (n : ℕ) then A (n - b) x i j else 0) * ordFun o v b j
  have h1 (b : Fin (o j + 1)) : blockMat o A x ⟨i, n⟩ ⟨j, b⟩ * v ⟨j, b⟩ = g b := by
    have h2 : ∃ hj : (j : ℕ) < N, (b : ℕ) < o ⟨j, hj⟩ + 1 := ⟨j.2, b.2⟩
    simp only [g, blockMat, of_apply, ordFun, dite_eq_left h2]
  refine ((Finset.sum_congr rfl fun b _ => h1 b).trans (Fin.sum_univ_eq_sum_range g _)).trans ?_
  have h3 (b : ℕ) (hb : o j + 1 ≤ b) : ordFun o v b j = 0 :=
    dite_eq_right fun h => absurd h.2 (by simpa using hb)
  calc _ = ∑ b ∈ range (max (o j + 1) (n + 1)), g b :=
      Finset.sum_subset (range_mono (le_max_left _ _)) fun b _ hb => by
        simp only [g]; rw [h3 b (by simpa using hb), mul_zero]
    _ = ∑ b ∈ range (n + 1), g b :=
      (Finset.sum_subset (range_mono (le_max_right _ _)) fun b _ hb => by
        simp only [g]; rw [ite_eq_right (by simpa using hb), zero_mul]).symm
    _ = _ := Finset.sum_congr rfl fun b hb => by
      have := mem_range.1 hb
      simp only [g]
      rw [ite_eq_left (by omega), show (n : ℕ) + 1 - 1 - b = n - b by omega,
        show (n : ℕ) - (n - b) = b by omega]

/-- **The equations for a solution, order by order.** -/
theorem Solution.lead_eq {e : Ord o → ℝ → ℝ} {m : Ord o → Ord o → ℝ → ℝ} {bad : Finset ℝ}
    {G : ℝ → Ord o → ℝ} (hG : Solution e m G) (hc : Coeffs e m bad) {S : List Col}
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x) {x : ℝ} (hx : 0 < x)
    (i : Fin N) (n : Fin (o i + 1)) :
    ∑ c ∈ range (n + 1), lead S c i x * ordFun o (deriv G x) (n - c) i =
      ∑ c ∈ range (n + 1), ∑ j : Fin N, coeff S c i j x * ordFun o (G x) (n - c) j := by
  have h := congrFun (hG.leadMat_mulVec hc hS hx) ⟨i, n⟩
  rw [leadMat, coeffMat, blockMat_mulVec, blockMat_mulVec] at h
  simpa [diagonal_apply] using h

/-! ### The stored numbers -/

variable {β : Type}

/-- The value of `f` at `n` digits of the width `a` from `x`, each minus `H`, and at the rest. The
number `A` is `2 ^ a`. -/
def withDigs (a A H : ℕ) (n : ℕ) : ℕ → (List ℤ → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℤ → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => bindZ (Int.subNatNat (Nat.mod x A) H) fun z =>
      bindN (Nat.shiftRight x a) fun x => ih x fun l x => f (z :: l) x) n

/-- The value of `f` at one polynomial: five bits for the number of the coefficients, eight bits
for their width `a`, and the coefficients plus `2 ^ (a - 1)`. -/
def withPol (x : ℕ) (f : List ℤ → ℕ → β) : β :=
  bindN (Nat.mod x 32) fun n => bindN (Nat.mod (Nat.shiftRight x 5) 256) fun a =>
  bindN (Nat.pow 2 a) fun A => bindN (Nat.pow 2 (Nat.pred a)) fun H =>
  bindN (Nat.shiftRight x 13) fun x => withDigs a A H n x f

/-- The value of `f` at `n` polynomials. -/
def withPols (n : ℕ) : ℕ → (List (List ℤ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℤ) → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => withPol x fun p x => ih x fun l x => f (p :: l) x) n

/-- The value of `f` at `n` entries: ten bits for the number of the row, and `K` polynomials. -/
def withEnts (K n : ℕ) : ℕ → (List (ℕ × List (List ℤ)) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (ℕ × List (List ℤ)) → β) → β) (fun _ f => f [])
    (fun _ ih x f => bindN (Nat.mod x 1024) fun i => bindN (Nat.shiftRight x 10) fun x =>
      withPols K x fun p x => ih x fun l => f ((i, p) :: l)) n

/-- The value of `f` at a column: `K` polynomials, ten bits for the number of the entries, and the
entries. -/
def withCol (K x : ℕ) (f : Col → β) : β :=
  withPols K x fun e x => bindN (Nat.mod x 1024) fun n => bindN (Nat.shiftRight x 10) fun x =>
    withEnts K n x fun l => f ⟨e, l⟩

/-- The value of `f` at the columns, which are computed first. -/
def withCols (K : ℕ) (X : List ℕ) : (List Col → β) → β :=
  List.rec (motive := fun _ => (List Col → β) → β) (fun f => f [])
    (fun x _ ih f => withCol K x fun c => ih fun l => f (c :: l)) X

/-- **The columns** which are stored in the numbers `X`, with `K` orders. -/
def cols (K : ℕ) (X : List ℕ) : List Col := X.map fun x => withCol K x id

theorem withDigs_succ (a A H n x : ℕ) (f : List ℤ → ℕ → β) : withDigs a A H (n + 1) x f =
    withDigs a A H n (x.shiftRight a) fun l x' => f (Int.subNatNat (Nat.mod x A) H :: l) x' := by
  change bindZ (Int.subNatNat (Nat.mod x A) H) (fun z => bindN (Nat.shiftRight x a) fun x =>
    withDigs a A H n x fun l x => f (z :: l) x) = _
  rw [bindZ_eq, bindN_eq]

theorem withDigs_eq (a A H n : ℕ) : ∀ {γ : Type} (x : ℕ) (f : List ℤ → ℕ → γ),
    withDigs a A H n x f = f (withDigs a A H n x Prod.mk).1 (withDigs a A H n x Prod.mk).2 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro γ x f
    have h := (withDigs_succ a A H n x Prod.mk).trans (ih _ _)
    rw [h]
    exact (withDigs_succ a A H n x f).trans (ih _ _)

theorem withPol_eq (x : ℕ) (f : List ℤ → ℕ → β) :
    withPol x f = f (withPol x Prod.mk).1 (withPol x Prod.mk).2 := by
  simp only [withPol, bindN_eq]
  exact withDigs_eq _ _ _ _ _ f

theorem withPols_eq (n : ℕ) : ∀ {γ : Type} (x : ℕ) (f : List (List ℤ) → ℕ → γ),
    withPols n x f = f (withPols n x Prod.mk).1 (withPols n x Prod.mk).2 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro γ x f
    have h {δ : Type} (g : List (List ℤ) → ℕ → δ) : withPols (n + 1) x g = _ :=
      (withPol_eq x fun p x => withPols n x fun l x => g (p :: l) x).trans (ih _ _)
    rw [h Prod.mk]
    exact h f

theorem withEnts_eq (K n : ℕ) : ∀ {γ : Type} (x : ℕ) (f : List (ℕ × List (List ℤ)) → γ),
    withEnts K n x f = f (withEnts K n x id) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro γ x f
    have h {δ : Type} (g : List (ℕ × List (List ℤ)) → δ) : withEnts K (n + 1) x g =
        withPols K (x.shiftRight 10) fun p y =>
          withEnts K n y fun l => g ((x.mod 1024, p) :: l) := by
      change bindN (Nat.mod x 1024) (fun i => bindN (Nat.shiftRight x 10) fun x =>
        withPols K x fun p x => withEnts K n x fun l => g ((i, p) :: l)) = _
      rw [bindN_eq, bindN_eq]
    replace h {δ : Type} (g : List (ℕ × List (List ℤ)) → δ) : withEnts K (n + 1) x g = _ :=
      (h g).trans ((withPols_eq K _ _).trans (ih _ _))
    rw [h id]
    exact h f

theorem withCol_eq (K x : ℕ) (f : Col → β) : withCol K x f = f (withCol K x id) := by
  have h {δ : Type} (g : Col → δ) : withCol K x g = withPols K x fun e x =>
      withEnts K (Nat.mod x 1024) (Nat.shiftRight x 10) fun l => g ⟨e, l⟩ := by
    simp only [withCol, bindN_eq]
  replace h {δ : Type} (g : Col → δ) : withCol K x g = _ :=
    (h g).trans ((withPols_eq K x _).trans (withEnts_eq K _ _ _))
  rw [h id]
  exact h f

theorem withCols_eq (K : ℕ) (X : List ℕ) : ∀ f : List Col → β,
    withCols K X f = f (cols K X) := by
  induction X with
  | nil => exact fun _ => rfl
  | cons x X ih =>
    intro f
    exact (withCol_eq K x fun c => withCols K X fun l => f (c :: l)).trans (ih _)

end

end QED.FourLoop.Passage
