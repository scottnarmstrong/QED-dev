/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowUpTo
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The two rows from `t = 0` to infinity

The functions of a row are combinations of the functions of the path with polynomial coefficients.
The first row leads from `t = 0` to `t = 1`, the second from `t = 1` to infinity. They may use
different combinations.
-/

open Finset Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

/-! ## The two rows of a set -/

section Rows

variable {n : ℕ} (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
  (G : ℝ → Fin n → ℝ)

/-- **The functions of a row**: a stored system for `N` combinations `H = S G` of the functions of
the path, with polynomials `S`; also the factor `t` of a function without a value at `t = 0` is an
entry of `S`. -/
structure RowFunctions where
  /-- the number of the functions -/
  N : ℕ
  /-- the stored row -/
  D : Stored
  /-- the polynomials of the change -/
  S : Matrix (Fin N) (Fin n) (Polynomial ℚ)

namespace RowFunctions

variable {n : ℕ} (r : RowFunctions (n := n))

/-- The matrix of the change at `t`. -/
noncomputable def changeMatrix (t : ℝ) : Matrix (Fin r.N) (Fin n) ℝ :=
  of fun i j => Polynomial.aeval t (r.S i j)

/-- The functions of the row. -/
noncomputable def valueAt (G : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin r.N) : ℝ :=
    (r.changeMatrix t *ᵥ G t) i

/-- The same with the index of a stored row. -/
noncomputable def ordValueAt (G : ℝ → Fin n → ℝ) (t : ℝ) (s : Ord fun _ : Fin r.N => 0) : ℝ :=
    r.valueAt G t s.1

/-- **The test of the change**: `S' + S A = A' S`, with the stored system `A'`. -/
structure IsChange (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ) : Prop where
  coeffs : Coeffs (eqE (N := r.N) r.D.sys) (eqM r.D.sys) bad
  eq : ∀ t, 0 < t → t ∉ bad → ∀ (i : Ord fun _ : Fin r.N => 0) (j : Fin n),
    Polynomial.aeval t (Polynomial.derivative (r.S i.1 j)) + (r.changeMatrix t * mat e m t) i.1 j =
      ∑ k, mat (eqE r.D.sys) (eqM r.D.sys) t i k * r.changeMatrix t k.1 j

variable {r} {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ} {bad : Finset ℝ}
  {G : ℝ → Fin n → ℝ}

/-- If the test of the change holds, the functions of the row solve the stored system. -/
theorem IsChange.solution (h : r.IsChange e m bad) (hG : Solution e m G) (hc : Coeffs e m bad) :
    Solution (eqE r.D.sys) (eqM r.D.sys) (r.ordValueAt G) := by
  have hS (i j) : AnalyticOnNhd ℝ (fun t => r.changeMatrix t i j) (Set.Ioi 0) := fun t _ =>
    (analyticAt_id (𝕜 := ℝ) (z := t)).aeval_polynomial (r.S i j)
  refine solution_mulVec (S := fun t => of fun (i : Ord fun _ : Fin r.N => 0) j =>
      r.changeMatrix t i.1 j)
    hG hc h.coeffs (fun i j => hS i.1 j) fun t h0 hb i j => ?_
  have h1 := h.eq t h0 hb i j
  have h2 : deriv (fun x => (of fun (i : Ord fun _ : Fin r.N => 0) j =>
      r.changeMatrix x i.1 j) i j) t =
      Polynomial.aeval t (Polynomial.derivative (r.S i.1 j)) :=
    (Polynomial.hasDerivAt_aeval (r.S i.1 j) t).deriv
  rw [h2]
  exact h1

end RowFunctions

/-- **The first row**, from `t = 0` to `t = 1`. -/
structure RowFromZero (r : RowFunctions (n := n)) where
  /-- the number of the last leg -/
  l : ℕ
  ε : ℚ
  change : r.IsChange e m bad
  legs : CheckedUpTo (r.D.row r.N) (eqE r.D.sys) (eqM r.D.sys) l
  err : errorUpTo (r.D.row r.N) l ≤ ε
  last : (r.D.row r.N).p (l + 1) = 1
  /-- the bounds of the functions on the legs -/
  bound : ∀ k ≤ l, ∀ t ∈ (r.D.row r.N).leg k, ∀ i, |r.ordValueAt G t i| ≤ (r.D.row r.N).B k i
  -- the first point
  Es : List EndData
  R : ℕ
  Q : ℕ
  M : ℕ
  d : ℕ
  Xs : List Further
  σ : ℕ → Size
  τ : ℕ → Size
  con : ℕ → Bool
  X : ℝ → Fin Xs.length → ℝ
  len : (r.D.leg 0).length = Es.length
  pt : r.D.pt 0 = (0, Q)
  hR : 0 < R
  hQ : 0 < Q
  fin : FinCon ((r.D.leg 0).zip Es) r.D.sys r.N 0 R Q M d Xs σ τ con
  hX : ∀ᶠ x in 𝓝[>] (((0 : ℕ) : ℝ) / Q), ∀ a, evp Xs[a].1 x * X x a =
    ∑ j : Fin r.N, evp (Xs[a].get j) x * r.valueAt G x j
  size : ∀ j : Fin r.N, (σ j).Holds (fun z => r.valueAt G ((((0 : ℕ) : ℝ) + R * z) / Q) j -
    if con j then ∑ i, ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) 0
  sizeX : ∀ a : Fin Xs.length, (τ a).Holds (fun z => X ((((0 : ℕ) : ℝ) + R * z) / Q) a) 0

variable {e m bad G}

/-- The weights of the constants at `t = 0`, for the functions of the path: the row vector
`finCon` times the matrix `S 0`. -/
noncomputable def RowFromZero.weight {r : RowFunctions (n := n)} (a : RowFromZero e m bad G r)
    (i : Fin n) : ℚ :=
  ∑ j : Fin r.N, if a.con j then
    finCon ((r.D.leg 0).zip a.Es) 0 a.R a.Q a.M a.d a.Xs a.σ a.con j * (r.S j i).coeff 0 else 0

/-- The first row has a limit at `t = 1`. It is close to the sum of the values at `t = 0` with the
weights. -/
theorem RowFromZero.ends {r : RowFunctions (n := n)} (a : RowFromZero e m bad G r)
    (hG : Solution e m G)
    (hc : Coeffs e m bad) : ∃ L,
    Tendsto (fun x => (r.D.row r.N).lam a.l x ⬝ᵥ r.ordValueAt G x) (𝓝[<] 1) (𝓝 L) ∧
      |∑ i, (a.weight i : ℝ) * G 0 i - L| ≤ a.ε := by
  obtain ⟨u, L, h1, h2, h3⟩ := exists_ends_upTo a.legs (a.change.solution hG hc) a.bound
  refine ⟨L, a.last ▸ h2, ?_⟩
  have h4 := Stored.limit_first (D := r.D) (G := r.valueAt G)
      ((Nat.zero_le _).trans_lt a.legs.le) a.len
    a.pt a.hR a.hQ a.fin a.hX a.size a.sizeX (L := u) h1
  have h5 : ∑ i, (a.weight i : ℝ) * G 0 i = u := by
    rw [h4]
    simp only [RowFromZero.weight, Rat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : a.con j
    · simp only [hj, ite_true, mul_sum]
      exact sum_congr rfl fun i _ => by push_cast; ring
    · simp [hj]
  rw [h5]
  exact h3.trans a.err

variable (e m bad G)

/-- **The second row**, from `t = 1` to infinity. -/
structure RowToInfinity (r : RowFunctions (n := n)) where
  ε : ℚ
  change : r.IsChange e m bad
  legs : CheckedOffFinite (r.D.row r.N) (eqE r.D.sys) (eqM r.D.sys)
  err : decide (r.D.totalQ r.N ≤ ε) = true
  first : (r.D.row r.N).p 0 = 1
  bound : (r.D.row r.N).Bounded (r.ordValueAt G)
  -- infinity
  Es : List EndData
  R : ℕ
  Q : ℕ
  M : ℕ
  d : ℕ
  Xs : List Further
  σ : ℕ → Size
  τ : ℕ → Size
  con : ℕ → Bool
  X : ℝ → Fin Xs.length → ℝ
  c : Fin r.N → ℝ
  len : r.D.far.length = Es.length
  hR : 0 < R
  hQ : 0 < Q
  fin : FarCon ((r.D.far.map Prod.fst).zip Es) r.D.sys r.N R Q M d Xs σ τ con
  hX : ∀ᶠ x in atTop, ∀ a, evp Xs[a].1 x * X x a =
    ∑ j : Fin r.N, evp (Xs[a].get j) x * r.valueAt G x j
  size : ∀ j : Fin r.N, (σ j).Holds
    (fun z => r.valueAt G (Q / (R * z)) j - if con j then c j else 0) 0
  sizeX : ∀ a : Fin Xs.length, (τ a).Holds (fun z => X (Q / (R * z)) a) 0
  /-- the limit at infinity: a known number -/
  u : ℚ
  value : ∑ j : Fin r.N, (farCon ((r.D.far.map Prod.fst).zip Es) R Q M d Xs σ con j : ℝ) *
    (if con j then c j else 0) = u

variable {e m bad G}

/-- The second row has a limit at `t = 1`. It is close to the number `u` from infinity. -/
theorem RowToInfinity.ends {r : RowFunctions (n := n)} (b : RowToInfinity e m bad G r)
    (hG : Solution e m G)
    (hc : Coeffs e m bad) : ∃ L,
    Tendsto (fun x => (r.D.row r.N).lam 0 x ⬝ᵥ r.ordValueAt G x) (𝓝[>] 1) (𝓝 L) ∧ |L - b.u| ≤
        b.ε := by
  have hS := b.change.solution hG hc
  obtain ⟨L, L', h1, h2, h0⟩ := b.legs.ends hS b.bound
  refine ⟨L, b.first ▸ h1, ?_⟩
  have h3 := Stored.limit_last (D := r.D)
      (G := r.valueAt G) b.len b.hR b.hQ b.fin b.hX b.size b.sizeX
    (L := L') h2
  rw [← b.value, ← h3]
  exact h0.trans (Stored.totalLegs_le b.err)

/-- **The joint at `t = 1`** for two rows with different functions. -/
def JointAtOne (r r' : RowFunctions (n := n)) (l : ℕ) (G : ℝ → Fin n → ℝ) (δ : ℚ) : Prop :=
    ∀ L L' : ℝ,
  Tendsto (fun x => (r.D.row r.N).lam l x ⬝ᵥ r.ordValueAt G x) (𝓝[<] 1) (𝓝 L) →
  Tendsto (fun x => (r'.D.row r'.N).lam 0 x ⬝ᵥ r'.ordValueAt G x) (𝓝[>] 1) (𝓝 L') → |L - L'| ≤ δ

end Rows

end QED.FourLoop.Passage
