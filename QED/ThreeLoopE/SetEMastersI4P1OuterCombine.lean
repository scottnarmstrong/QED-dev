/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterWeights

/-!
# Set (e), master I₄: collecting products of the outer-coordinate factors

Finite sums of logarithms are distributed before taking primitives.
The same distributive identity combines the logarithms and dilogarithms
with the three sectors' rational weights.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- A linear combination of the outer transcendental atoms. -/
noncomputable def i4OuterAtomsValue (a : List (ℝ × I4OuterAtom)) (z p : ℝ) : ℝ :=
  (a.map fun (c, l) => c * l.value z p).sum

/-- Multiply all atom coefficients by a common scalar. -/
noncomputable def i4OuterAtomsScale (c : ℝ) (a : List (ℝ × I4OuterAtom)) :
    List (ℝ × I4OuterAtom) :=
  a.map fun (d, l) => (c * d, l)

theorem i4_outer_atoms_scale_value (c z p : ℝ) (a : List (ℝ × I4OuterAtom)) :
    i4OuterAtomsValue (i4OuterAtomsScale c a) z p = c * i4OuterAtomsValue a z p := by
  simp only [i4OuterAtomsValue, i4OuterAtomsScale, List.map_map]
  change (a.map fun x => (c * x.1) * x.2.value z p).sum = _
  simp only [mul_assoc, List.sum_map_mul_left]

theorem i4_outer_atoms_append_value (a b : List (ℝ × I4OuterAtom)) (z p : ℝ) :
    i4OuterAtomsValue (a ++ b) z p = i4OuterAtomsValue a z p + i4OuterAtomsValue b z p := by
  simp only [i4OuterAtomsValue, List.map_append, List.sum_append]

/-- Distribute a sum of rational weights against a sum of atoms. -/
noncomputable def i4OuterCross (ws : List (ℝ × I4OuterWeight))
    (as : List (ℝ × I4OuterAtom)) : List (ℝ × I4OuterWeight × I4OuterAtom) :=
  ws.flatMap fun (c, w) => as.map fun (d, a) => (c * d, w, a)

theorem i4_outer_terms_append_value (a b : List (ℝ × I4OuterWeight × I4OuterAtom))
    (z p : ℝ) : i4OuterTermsValue (a ++ b) z p =
      i4OuterTermsValue a z p + i4OuterTermsValue b z p := by
  simp only [i4OuterTermsValue, List.map_append, List.sum_append]

theorem i4_outer_cross_value (w : List (ℝ × I4OuterWeight))
    (a : List (ℝ × I4OuterAtom)) (z p : ℝ) :
    i4OuterTermsValue (i4OuterCross w a) z p =
      i4OuterWeightsValue w z p * i4OuterAtomsValue a z p := by
  induction w with
  | nil => simp [i4OuterCross, i4OuterTermsValue, i4OuterWeightsValue]
  | cons x w ih =>
    obtain ⟨c, l⟩ := x
    change i4OuterTermsValue ((a.map fun x => (c * x.1, l, x.2)) ++ i4OuterCross w a) z p =
      (c * l.value z p + i4OuterWeightsValue w z p) * i4OuterAtomsValue a z p
    rw [i4_outer_terms_append_value, ih, add_mul]
    congr 1
    simp only [i4OuterTermsValue, List.map_map]
    change (a.map fun x => (c * x.1) * (l.value z p * x.2.value z p)).sum = _
    have he (x : ℝ × I4OuterAtom) :
        (c * x.1) * (l.value z p * x.2.value z p) =
          (c * l.value z p) * (x.1 * x.2.value z p) := by ring
    simp only [he, List.sum_map_mul_left, i4OuterAtomsValue]

/-- The atom for a constant or one affine logarithm. -/
def i4_outer_log_atom : Option I4OuterRoot → I4OuterAtom
  | none => .unit
  | some r => .log r

/-- The atom obtained by multiplying two constant or affine logarithm atoms. -/
def i4_outer_log_product_atom : Option I4OuterRoot → Option I4OuterRoot → I4OuterAtom
  | none, s => i4_outer_log_atom s
  | r, none => i4_outer_log_atom r
  | some r, some s => .logProduct r s

private theorem i4_outer_log_product_atom_value (r s : Option I4OuterRoot) (z p : ℝ) :
    (i4_outer_log_product_atom r s).value z p =
      (i4_outer_log_atom r).value z p * (i4_outer_log_atom s).value z p := by
  cases r <;> cases s <;>
    simp [i4_outer_log_atom, i4_outer_log_product_atom, I4OuterAtom.value]

/-- Expand a constant plus affine logarithms into individual atoms. -/
def i4OuterLogs (u : List (ℝ × Option I4OuterRoot)) : List (ℝ × I4OuterAtom) :=
  u.map fun (c, r) => (c, i4_outer_log_atom r)

/-- Expand a product of two constant-plus-logarithm sums into individual atoms. -/
noncomputable def i4OuterLogProduct (u v : List (ℝ × Option I4OuterRoot)) :
    List (ℝ × I4OuterAtom) :=
  u.flatMap fun (c, r) => v.map fun (d, s) => (c * d, i4_outer_log_product_atom r s)

theorem i4_outer_log_product_value (u v : List (ℝ × Option I4OuterRoot)) (z p : ℝ) :
    i4OuterAtomsValue (i4OuterLogProduct u v) z p =
      i4OuterAtomsValue (i4OuterLogs u) z p * i4OuterAtomsValue (i4OuterLogs v) z p := by
  induction u with
  | nil => simp [i4OuterLogProduct, i4OuterAtomsValue, i4OuterLogs]
  | cons x u ih =>
    obtain ⟨c, r⟩ := x
    let h := i4_outer_log_atom r
    change i4OuterAtomsValue
      ((v.map fun x => (c * x.1, i4_outer_log_product_atom r x.2)) ++ i4OuterLogProduct u v)
      z p = (c * h.value z p + i4OuterAtomsValue (i4OuterLogs u) z p) * _
    rw [i4_outer_atoms_append_value, ih, add_mul]
    congr 1
    simp only [i4OuterAtomsValue, i4OuterLogs, List.map_map]
    change (v.map fun x => (c * x.1) * (i4_outer_log_product_atom r x.2).value z p).sum = _
    simp only [i4_outer_log_product_atom_value]
    have he (x : ℝ × Option I4OuterRoot) :
        (c * x.1) * ((i4_outer_log_atom r).value z p * (i4_outer_log_atom x.2).value z p) =
          (c * (i4_outer_log_atom r).value z p) * (x.1 * (i4_outer_log_atom x.2).value z p) :=
      by ring
    simp only [he, List.sum_map_mul_left]
    rfl

end QED.ThreeLoopE

end
