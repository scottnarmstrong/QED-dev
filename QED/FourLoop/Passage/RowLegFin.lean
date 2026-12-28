/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLeg

/-!
# The row on a leg at finite `x`

A leg is a list of blocks, for example one with integral powers of the distance from a singular
point and one with half-integral powers. The rows and the errors of the blocks add up.

* `finRow`, `finRow'`: the row on the leg and its derivative;
* `hasDerivAt_finRow`: the condition `deriv` of `RowData.Passed`;
* `abs_finRow_residual_le`: the condition `residual` of `RowData.Passed`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology

noncomputable section

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col} {B : Block} {x : ℝ}

theorem hasDerivAt_z (L : LegData) (x : ℝ) : HasDerivAt L.z (L.Q / L.R) x := by
  have h := (((hasDerivAt_id x).const_mul (L.Q : ℝ)).sub_const (L.C : ℝ)).div_const (L.R : ℝ)
  rw [mul_one] at h
  exact h

theorem Block.hasDerivAt_mu (hz : Off B.s B.a B.L.es.length (B.L.z x)) (i n : ℕ) :
    HasDerivAt (fun x => B.mu x i n) (B.mu' x i n) x :=
  ((B.L.hasDerivAt_val i n hz).comp x (hasDerivAt_z B.L x)).const_mul _

theorem Block.hasDerivAt_row (hz : Off B.s B.a B.L.es.length (B.L.z x)) :
    HasDerivAt (B.row S o) (B.row' S o x) x :=
  hasDerivAt_pi.2 fun s => hasDerivAt_rowE (fun i n => B.hasDerivAt_mu hz i n) s.1 s.2

/-- The residual with the matrix of the system. -/
theorem Block.FinOk.residual_eq (h : B.FinOk S o) {X : Matrix (Ord o) (Ord o) ℝ}
    (hX : leadMat S o x * X = coeffMat S o x) (s : Ord o) :
    (B.row' S o x + B.row S o x ᵥ* X) s = B.res S x s.1 s.2 :=
  Leg.residual_eq (fun i n hn => B.mu_eq_zero (by rw [h.ord]; exact hn) x) h.ent hX s

/-! ### The centre of an ordinary leg -/

theorem continuous_rowE {mu : ℝ → ℕ → ℕ → ℝ} (h : ∀ i n, Continuous fun x => mu x i n) (j b : ℕ) :
    Continuous fun x => rowE S (mu x) x j b :=
  continuous_finsetSum _ fun n _ => (h j (b + n)).mul (continuous_evp _)

theorem continuous_rowE' {mu : ℝ → ℕ → ℕ → ℝ} (h : ∀ i n, Continuous fun x => mu x i n)
    (j b : ℕ) : Continuous fun x => rowE' S (mu x) x j b :=
  continuous_finsetSum _ fun n _ => (h j (b + n)).mul (continuous_evp _)

theorem continuous_rowM {mu : ℝ → ℕ → ℕ → ℝ} (h : ∀ i n, Continuous fun x => mu x i n) (j b : ℕ) :
    Continuous fun x => rowM S (mu x) x j b := by
  unfold rowM
  induction (S.getD j default).ent with
  | nil => simpa using continuous_const
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_finsetSum _ fun n _ => (h p.1 (b + n)).mul (continuous_evp _)).add ih

theorem Block.continuous_res (hs : B.s = 0) (ha : B.a = 0) (hT : B.L.es.length ≤ 1) (j b : ℕ) :
    Continuous fun x => B.res S x j b := by
  have hz : Continuous B.L.z :=
    ((continuous_const.mul continuous_id).sub continuous_const).div_const _
  have h1 (i n : ℕ) : Continuous fun x => B.mu x i n := by
    refine continuous_const.mul (Continuous.comp (g := B.L.val B.s B.a i n) ?_ hz)
    refine continuous_finsetSum _ fun t ht => ?_
    obtain rfl : t = 0 := by have := mem_range.1 ht; omega
    rw [hs, ha]
    simp only [fac_zero, one_mul]
    exact Polynomial.continuous_aeval _
  have h2 (i n : ℕ) : Continuous fun x => B.mu' x i n := by
    refine continuous_const.mul (Continuous.mul ?_ continuous_const)
    refine Continuous.comp (g := B.L.val' B.s B.a i n) ?_ hz
    refine continuous_finsetSum _ fun t ht => ?_
    obtain rfl : t = 0 := by have := mem_range.1 ht; omega
    rw [hs, ha]
    simp only [fac_zero, one_mul, Nat.cast_zero, zero_div, sub_zero, zero_mul, add_zero, zero_add]
    exact Polynomial.continuous_aeval _
  exact ((continuous_rowE h2 j b).add (continuous_rowE' h1 j b)).add (continuous_rowM h1 j b)

/-- **The bound of the residual of a block**, also at the centre of an ordinary leg. -/
theorem Block.FinOk.abs_res_le' (h : B.FinOk S o) (hp : B.FinPow) (hx : |B.L.z x| ≤ 1)
    (hz : Off B.s B.a B.L.es.length (B.L.z x)) (s : Ord o) : |B.res S x s.1 s.2| ≤ B.err := by
  by_cases h0 : B.L.z x = 0
  · obtain ⟨hs, ha, hT⟩ := hz.resolve_left (not_not.2 h0)
    have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.Q_pos.ne'
    have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.R_pos.ne'
    have h1 : Tendsto (fun x => |B.res S x s.1 s.2|) (𝓝[≠] x) (𝓝 |B.res S x s.1 s.2|) :=
      ((Block.continuous_res hs ha hT _ _).abs.tendsto x).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    have h2 : ∀ᶠ y in 𝓝 x, |B.L.z y| < 1 := by
      have h3 : Tendsto (fun y => |B.L.z y|) (𝓝 x) (𝓝 |B.L.z x|) :=
        (hasDerivAt_z B.L x).continuousAt.abs
      rw [h0, abs_zero] at h3
      exact h3.eventually_lt_const one_pos
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y h3 h4
    refine h.abs_res_le hp h3.le (fun h5 => h4 ?_) s
    have h6 : B.L.z y = B.L.z x := h5.trans h0.symm
    simp only [LegData.z] at h6
    have h7 := (div_left_inj' hR).1 h6
    exact mul_left_cancel₀ hQ (by linarith)
  · exact h.abs_res_le hp hx h0 s

/-! ### All blocks of a leg -/

/-- **The row on a leg** at finite `x`. -/
def finRow (Bs : List Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Ord o → ℝ :=
  (Bs.map fun B => B.row S o x).sum

/-- Its derivative. -/
def finRow' (Bs : List Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Ord o → ℝ :=
  (Bs.map fun B => B.row' S o x).sum

/-- The bound of its residual. -/
def finErr (Bs : List Block) : ℝ := (Bs.map Block.err).sum

/-- **The derivative of the row**, at every point which is not the centre of a block with a factor
in front of the polynomials. -/
theorem hasDerivAt_finRow {Bs : List Block}
    (hz : ∀ B ∈ Bs, Off B.s B.a B.L.es.length (B.L.z x)) :
    HasDerivAt (finRow Bs S o) (finRow' Bs S o x) x := by
  induction Bs with
  | nil => exact hasDerivAt_const x _
  | cons B Bs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hz
    have h3 : finRow (B :: Bs) S o = fun x => B.row S o x + finRow Bs S o x := by
      funext x; simp [finRow]
    have h4 : finRow' (B :: Bs) S o x = B.row' S o x + finRow' Bs S o x := by simp [finRow']
    rw [h3, h4]
    exact (B.hasDerivAt_row h1).add (ih h2)

/-- **The residual of the row on a leg.** `X` is the matrix of the system at the point `x`. -/
theorem abs_finRow_residual_le {Bs : List Block} {X : Matrix (Ord o) (Ord o) ℝ}
    (h : ∀ B ∈ Bs, B.FinOk S o ∧ B.FinPow) (hx : ∀ B ∈ Bs, |B.L.z x| ≤ 1)
    (hz : ∀ B ∈ Bs, Off B.s B.a B.L.es.length (B.L.z x))
    (hX : leadMat S o x * X = coeffMat S o x) (s : Ord o) :
    |(finRow' Bs S o x + finRow Bs S o x ᵥ* X) s| ≤ finErr Bs := by
  induction Bs with
  | nil => simp [finRow, finRow', finErr]
  | cons B Bs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 hx
    obtain ⟨h5, h6⟩ := List.forall_mem_cons.1 hz
    have h7 : (finRow' (B :: Bs) S o x + finRow (B :: Bs) S o x ᵥ* X) s =
        (B.row' S o x + B.row S o x ᵥ* X) s + (finRow' Bs S o x + finRow Bs S o x ᵥ* X) s := by
      simp only [finRow, finRow', List.map_cons, List.sum_cons, add_vecMul, Pi.add_apply]
      ring
    rw [h7, h1.1.residual_eq hX]
    refine (abs_add_le _ _).trans ?_
    rw [finErr, List.map_cons, List.sum_cons]
    exact add_le_add (h1.1.abs_res_le' h1.2 h3 h5 s) (ih h2 h4 h6)

end

end QED.FourLoop.Passage.Leg
