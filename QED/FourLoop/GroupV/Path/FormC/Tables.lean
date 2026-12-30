/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Products

/-!
# Exact path tables from limiting row errors

A row with a nonzero generic limit provides a correction for each residual.
The correction makes the row identities exact and preserves the product limits.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Pol2 ev py)
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

variable {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side}
  {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
  {c : Fin n → ℤ[X]} {M : Fin n → Fin N → ℤ[X]}
  {P : ℕ → Fin N → ℤ[X]} {U : ℕ → ℤ[X]}
  {V : Fin N → Fin N → Fn} {A : Bank} {u : Fin N → Fn} {B : ℕ → Fin N → Fn}

def dot (u : Fin N → Fn) (B : ℕ → Fin N → Fn) (i : ℕ) : Fn :=
  fun d z => ∑ j, B i j d z * u j d z

/-- The side has a nonzero dimension limit at generic path parameters. -/
def Anchor (S : Side) : Prop :=
  GenZ fun z => ∃ x ≠ 0, Tendsto (fun d => sideVal S d z) toFour (𝓝 x)

/-- The side minus its proposed row applied to the integral column. -/
def residual (hn : n ≤ N) (F : Fin N → Side) (u : Fin N → Fn) (B : ℕ → Fin N → Fn)
    (i : ℕ) : Fn := sideVal (functionOrSlope hn F i) - dot u B i

/-- Add the anchor row times the residual divided by the anchor row value. -/
def repaired (hn : n ≤ N) (F : Fin N → Side) (u : Fin N → Fn) (B : ℕ → Fin N → Fn)
    (a : Fin N) (i : ℕ) (j : Fin N) : Fn :=
  B i j + (residual hn F u B i / dot u B a) * B a j

/-- Every function or slope row has vanishing residual at generic path parameters. -/
def Errors (hn : n ≤ N) (F : Fin N → Side) (u : Fin N → Fn)
    (B : ℕ → Fin N → Fn) : Prop :=
  ∀ i < N + n, Near (sideVal (functionOrSlope hn F i)) (dot u B i)

theorem anchor_dot {a : Fin N} (ha : Anchor (F a)) (hr : Errors hn F u B) :
    GenZ fun z => ∃ x ≠ 0, Tendsto (fun d => dot u B a d z) toFour (𝓝 x) := by
  have h := hr a (by omega)
  rw [functionOrSlope, dite_eq_left a.isLt] at h
  refine (ha.and h).mono ?_
  rintro z _ _ ⟨⟨x, hx, ht⟩, h₁⟩
  exact ⟨x, hx, by simpa only [sub_zero, sub_sub_cancel] using ht.sub h₁⟩

/-- The repaired coefficients give the exact side eventually at generic parameters. -/
theorem exact_rows {a : Fin N} (ha : Anchor (F a)) (hr : Errors hn F u B) (i : ℕ) :
    Gen toFour fun d z => sideVal (functionOrSlope hn F i) d z =
      ∑ j, repaired hn F u B a i j d z * u j d z := by
  refine (anchor_dot ha hr).mono ?_
  rintro z _ _ ⟨x, hx, ht⟩
  filter_upwards [ht.eventually_ne hx] with d hd
  simp only [repaired, Pi.add_apply, Pi.mul_apply, Pi.div_apply, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ = dot u B i d z + residual hn F u B i d z / dot u B a d z * dot u B a d z
  rw [div_mul_cancel₀ _ hd]
  simp [residual]

/-- The row correction preserves the product limits and their identities. -/
theorem repair_limits {a : Fin N} (ha : Anchor (F a)) (hr : Errors hn F u B)
    (h : HasMatrixLimits toFour hn F den e m B V P U c M) :
    HasMatrixLimits toFour hn F den e m (repaired hn F u B a) V P U c M := by
  refine ⟨?_, h.denominator_ne, h.det_ne, h.factor_ne, h.system, h.coefficient, h.relation⟩
  intro i hi k
  refine (((h.prod i hi k).and (h.prod a (by omega) k)).and
    ((hr i hi).and (anchor_dot ha hr))).mono ?_
  rintro z _ _ ⟨⟨h₁, h₂⟩, h₃, x, hx, h₄⟩
  have ht := h₁.add ((h₃.div h₄ hx).mul h₂)
  rw [zero_div, zero_mul, add_zero] at ht
  refine ht.congr fun d => ?_
  simp only [repaired, Pi.add_apply, Pi.mul_apply, Pi.div_apply, residual, Pi.sub_apply,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Construct path tables from vanishing row errors and the required product limits. -/
def tables {a : Fin N} (ha : Anchor (F a)) (hr : Errors hn F u B)
    (h : HasMatrixLimits toFour hn F den e m B V P U c M) :
    PathTables toFour hn F den e m :=
  PathTables.ofRows (fun i _ => exact_rows ha hr i) (repair_limits ha hr h).hasProducts

/-- Construct path tables from row certificates and a matrix certificate. -/
def wideTables (arith : Arithmetic) {d : MatrixData N} {a : Fin N} (ha : Anchor (F a))
    (h : d.Valid A hn F den e m c M)
    (rows : ∀ i < N + n, Certified A (functionOrSlope hn F i) (d.T i)) :
    PathTables toFour hn F den e m :=
  tables (u := fun j => integral (d.keys j)) ha (fun i hi => by
    refine (certified_near arith (rows i hi)).mono fun z _ _ ht => ht.congr fun x => ?_
    rw [value_coeff A h.inj (h.support i hi)]
    rfl) (matrix_limits arith h)

end

end QED.FourLoop.GroupV.Path.FormC

end
