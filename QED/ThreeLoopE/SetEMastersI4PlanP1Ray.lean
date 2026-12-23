/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Expected
public import QED.ThreeLoopE.SetEMastersI4PlanP1Data
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert0
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert1
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert2
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert3
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert4
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert5
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert6
public import QED.ThreeLoopE.SetEMastersI4PlanP1Cert7

/-!
# Set (e), master I₄: the linear mapped ray in harmonic form

The eight collected endpoint values combine to the closed mapped ray.
-/

@[expose] public section

open Set Polynomial

namespace QED.ThreeLoopE

private theorem i4_p1_cert_sound {y : ℝ} (hy : 0 < y) {e s : I4ExactRational}
    (hs : s.value y = 1 ∨ s.value y = -1) {u : List I4ExactP1Term}
    {v : List (List ℤ × List ℕ)} (h : i4P1CertCheck e s u v = true) :
    i4ExactP1WeightedSum y (fun q => i4OuterAtomFinite q.1 q.2 (y / (1 + 2 * y)) (e.value y)
      (s.value y)) u = (i4P1CertValue v).value y := by
  unfold i4P1CertCheck at h
  split at h
  next A hA =>
    refine (i4_exact_sum_sound ?_ hA).trans (i4_kron_equal_sound hy h)
    intro q B hB
    obtain ⟨C, hC, hBC⟩ := Option.map_eq_some_iff.mp hB
    rw [← hBC]
    simp only [I4ExactFiniteValue.value, i4_exact_atom_value_sound hy hs hC]
  next => contradiction

private theorem i4_p1_cert_endpoint {y : ℝ} (hy : 0 < y) (j : I4OuterSector) (e : I4OuterRoot)
    {q : ℚ} (hq : (q : ℝ) = 1 ∨ (q : ℝ) = -1) {u : List I4ExactP1Term}
    (hu : i4ExactP1CoefficientListsEqual (i4ExactP1CombineAtoms (i4ExactP1Terms j)) u = true)
    {v : List (List ℤ × List ℕ)}
    (h : i4P1CertCheck (i4ExactOuterRoot e) (.constant q) (i4ExactP1Prune u) v = true) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value (y / (1 + 2 * y))) q).coeff 0 =
      (i4P1CertValue v).value y := by
  have hs : (I4ExactRational.constant q).value y = 1 ∨
      (I4ExactRational.constant q).value y = -1 := by
    rwa [i4_exact_rational_value_constant]
  rw [← i4_p1_cert_sound hy hs h, i4_exact_p1_prune_value,
    ← i4_exact_p1_normalize_weighted_sum hy j _ (i4_exact_p1_coefficient_lists_equal_sound hu),
    i4_p1_outer_prim_finite _ _ _ _ hq, ← i4_exact_p1_terms_sound hy, List.map_map,
    i4_exact_rational_value_constant, i4_exact_outer_root_value hy e]
  rfl

/-- The mapped ray assembled from the eight collected endpoint values. -/
def i4P1CertRay : I4ExactFiniteValue :=
  .mul (.rational ⟨[1, 2, 1], [1, 4, 4]⟩)
    (.add (.add (.add (.sub (i4P1CertValue i4P1CertData1) (i4P1CertValue i4P1CertData0))
      (.sub (i4P1CertValue i4P1CertData3) (i4P1CertValue i4P1CertData2)))
      (.sub (i4P1CertValue i4P1CertData5) (i4P1CertValue i4P1CertData4)))
      (.sub (i4P1CertValue i4P1CertData7) (i4P1CertValue i4P1CertData6)))

private theorem i4_p1_cert_ray_check : i4KronEqual i4P1CertRay i4ExactP1Expected = true := by
  decide +kernel

private theorem i4_p1_mapped_ray_cert {y : ℝ} (hy : 0 < y) :
    i4P1MappedRay (y / (1 + y)) = i4P1CertRay.value y := by
  have h₁ : 1 + y ≠ 0 := by positivity
  have h₂ : 1 + 2 * y ≠ 0 := by positivity
  have h₃ : 1 + y / (1 + y) ≠ 0 := by positivity
  have hZ : i4OuterHalfMap (y / (1 + y)) = y / (1 + 2 * y) := by
    unfold i4OuterHalfMap
    field_simp [h₁, h₂, h₃]
    ring
  have hJ : (1 + y / (1 + y))⁻¹ ^ 2 =
      (⟨[1, 2, 1], [1, 4, 4]⟩ : I4ExactRational).value y := by
    have h₄ : 1 + y * (4 + y * 4) = (1 + 2 * y) ^ 2 := by ring
    simp [I4ExactRational.value, I4ExactPolynomial.value, h₄]
    field_simp [h₁, h₂, h₃]
    ring
  have hp : ((1 : ℚ) : ℝ) = 1 ∨ ((1 : ℚ) : ℝ) = -1 := Or.inl Rat.cast_one
  have hm : ((-1 : ℚ) : ℝ) = 1 ∨ ((-1 : ℚ) : ℝ) = -1 := Or.inr (by norm_num)
  have e0 := i4_p1_cert_endpoint hy .low .zero hp i4_exact_p1_combined_0_check i4_p1_cert_check_0
  have e1 := i4_p1_cert_endpoint hy .low .prod hm i4_exact_p1_combined_0_check i4_p1_cert_check_1
  have e2 := i4_p1_cert_endpoint hy .low .prod hp i4_exact_p1_combined_0_check i4_p1_cert_check_2
  have e3 := i4_p1_cert_endpoint hy .low .left hm i4_exact_p1_combined_0_check i4_p1_cert_check_3
  have e4 := i4_p1_cert_endpoint hy .mid .left hp i4_exact_p1_combined_1_check i4_p1_cert_check_4
  have e5 := i4_p1_cert_endpoint hy .mid .right hm i4_exact_p1_combined_1_check i4_p1_cert_check_5
  have e6 := i4_p1_cert_endpoint hy .high .right hp i4_exact_p1_combined_2_check i4_p1_cert_check_6
  have e7 := i4_p1_cert_endpoint hy .high .one hm i4_exact_p1_combined_2_check i4_p1_cert_check_7
  rw [i4P1MappedRay, hZ, hJ]
  simp only [I4OuterRoot.value, Rat.cast_neg, Rat.cast_one] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [i4P1CertRay, I4ExactFiniteValue.value, i4P1OuterFiniteRay,
    i4P1OuterFiniteDifference]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- The linear mapped ray is the closed combination of polylogarithms. -/
theorem i4_p1_mapped_ray_eq_closed {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1MappedRay x = i4P1ClosedMappedRay x := by
  have h : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.mpr hx.2)
  have he : x / (1 - x) / (1 + x / (1 - x)) = x := by
    have h' : 1 + x / (1 - x) = 1 / (1 - x) := by
      field_simp
      ring
    rw [h']
    field_simp
  have H := (i4_p1_mapped_ray_cert hy).trans
    ((i4_kron_equal_sound hy i4_p1_cert_ray_check).trans (i4_exact_p1_expected_value hy))
  rwa [he] at H

end QED.ThreeLoopE

end
