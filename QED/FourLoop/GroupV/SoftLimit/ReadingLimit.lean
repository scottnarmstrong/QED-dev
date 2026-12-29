/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Bounds
public import QED.FourLoop.GroupV.SoftLimit.CrossingIntegral
public import QED.FourLoop.GroupV.SoftLimit.Strip

/-!
# Bounds of the readings

* `integral_prod_photonDensity_le`: the weights of the crossing photons are integrable, uniformly in
  the scales.
* `norm_scaledReading_le`: the readings are bounded, with a gain for a small side photon.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

/-- The weights of the crossing photons times a power of their aspects. -/
def crossingWeight {D : ℕ} [NeZero D] (t u : Times) (Z : Finset Photon) (N : ℕ)
    (x : Z → Fin D → ℝ) : ℝ :=
  (∏ i : Z, ‖photonDensity ⟨u i, t i⟩ (x i)‖) * (∏ i : Z, aspect (scaledMomentum 1 (x i))) ^ N

/-- Photons with admissible scales and positive times are admissible. -/
private theorem isAdmissible_of_mem {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (i :
    Photon) :
    ScaledPhoton.IsAdmissible ⟨u i, t i⟩ :=
  ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩

section

/-- The weights of the crossing photons are integrable, uniformly in the scales. -/
theorem integral_prod_photonDensity_le (D : ℕ) [NeZero D] (t : Times) (ht : t ∈ orth Photon)
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ unitScales, ∀ Z : Finset Photon,
    let f := fun x : Z → Fin D → ℝ => (∏ i : Z, ‖photonDensity ⟨u i, t i⟩ (x i)‖) *
      (∏ i, aspect (scaledMomentum 1 (x i))) ^ N
    Integrable f ∧ ∫ x, f x ≤ C * ∏ i ∈ Z, u i ^ 2 := by
  let g (i : Photon) (y : Fin D → ℝ) := ‖photonDensity ⟨1, t i⟩ y‖ * aspect (scaledMomentum 1 y) ^ N
  let M (i : Photon) := ∫ y, g i y
  have hg (i : Photon) : Integrable (g i) :=
    (integrable_photonDensity_mul_aspect_pow D ⟨1, t i⟩ ⟨zero_lt_one, le_rfl,
        mem_orth.mp ht i⟩).2.2 N
  have hM (i : Photon) : 0 ≤ M i := by
    apply integral_nonneg
    intro y
    have hh := (height_add_scaledMomentum D 1 y zero_lt_one).1
    have hp : 0 ≤ aspect (scaledMomentum 1 y) := by rw [aspect, hh]; positivity
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hp _)
  let C := 1 + ∑ Z : Finset Photon, ∏ i ∈ Z, M i
  have hprod (Z : Finset Photon) : 0 ≤ ∏ i ∈ Z, M i := Finset.prod_nonneg fun i _ => hM i
  refine ⟨C, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun Z _ => hprod Z), ?_⟩
  intro u hu Z
  change Integrable (crossingWeight (D := D) t u Z N) ∧
    (∫ x, crossingWeight (D := D) t u Z N x) ≤ C * ∏ i ∈ Z, u i ^ 2
  have heq : crossingWeight (D := D) t u Z N = fun x => ∏ i : Z, u i ^ 2 * g i (x i) := by
    funext x
    unfold crossingWeight
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(integrable_photonDensity_mul_aspect_pow D ⟨u i,
        t i⟩ (isAdmissible_of_mem ht hu i)).2.1 (x i)]
    simp only [g, mul_assoc]
  rw [heq]
  refine ⟨Integrable.fintype_prod (fun i : Z => (hg i).const_mul (u i ^ 2)), ?_⟩
  have hC : (∏ i ∈ Z, M i) ≤ C :=
    (Finset.single_le_sum (fun W _ => hprod W) (Finset.mem_univ Z)).trans
      (le_add_of_nonneg_left zero_le_one)
  calc
    (∫ x : Z → Fin D → ℝ, ∏ i : Z, u i ^ 2 * g i (x i)) = ∏ i : Z, u i ^ 2 * M i := by
      calc
        _ = ∏ i : Z, ∫ y, u i ^ 2 * g i y :=
          integral_fintype_prod_volume_eq_prod (fun (i : Z) (y : Fin D → ℝ) => u i ^ 2 * g i y)
        _ = _ := Finset.prod_congr rfl fun i _ => integral_const_mul (u i ^ 2) (g i)
    _ = (∏ i ∈ Z, M i) * (∏ i ∈ Z, u i ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_coe_sort Z (fun i => u i ^ 2),
        Finset.prod_coe_sort Z M, mul_comm]
    _ ≤ C * ∏ i ∈ Z, u i ^ 2 := by
      exact mul_le_mul_of_nonneg_right hC (Finset.prod_nonneg fun i _ => sq_nonneg (u i))

end

/-- A family on `Z`, with `0` for the other photons. -/
def extendByZero {α : Type*} [Zero α] {Z : Finset Photon} (x : Z → α) (i : Photon) : α :=
  if hi : i ∈ Z then x ⟨i, hi⟩ else 0

section

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The weight of a family on `Z`. -/
theorem aspectWeight_extendByZero {Z : Finset Photon} (x : Z → Fin D → ℝ) (N : ℕ) :
    aspectWeight Z (extendByZero x) N = (∏ i : Z, aspect (scaledMomentum 1 (x i))) ^ N := by
  unfold aspectWeight
  rw [← Finset.prod_coe_sort Z (fun i => aspect (scaledMomentum 1 (extendByZero x i)))]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [extendByZero, i.property]

/-- A bound of the projected halves for all momenta gives a bound of the integral. -/
private theorem norm_integral_readingIntegrand_le (R : GammaRep D A) (mag : Bool) {t u :
    Times} (hu : u ∈ unitScales)
    (c : Sides) (T : Finset Photon) {n : ℕ} (hc : (photonsOfKind c T Side.crossing).card = n) (N :
        ℕ)
    {r B M : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hRead : Integrable (readingIntegrand R mag t u c T))
    (hWeight : Integrable (crossingWeight (D := D) t u (photonsOfKind c T Side.crossing) N))
    (hMoment : (∫ x, crossingWeight (D := D) t u (photonsOfKind c T Side.crossing) N x) ≤
      M * ∏ i ∈ photonsOfKind c T Side.crossing, u i ^ 2)
    (hPoint : ∀ (x : photonsOfKind c T Side.crossing → Fin D → ℝ) (ν :
        photonsOfKind c T Side.crossing → Fin D),
      ‖projectedHalves R mag t u c T (extendByZero x) (extendByZero ν)‖ *
        (∏ i ∈ photonsOfKind c T Side.crossing, u i ^ 2) * r ≤ B * aspectWeight (photonsOfKind c T
            Side.crossing) (extendByZero x) N) :
    ‖∫ x, readingIntegrand R mag t u c T x‖ * r ≤ ((D : ℝ) ^ n * B) * M := by
  let Z := photonsOfKind c T Side.crossing
  let p := ∏ i ∈ Z, u i ^ 2
  let K := (D : ℝ) ^ n * B
  have hp : 0 < p := Finset.prod_pos fun i _ => pow_pos (mem_orth.mp hu.2 i) _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (Nat.cast_nonneg D) _) hB
  have hcard : Fintype.card (Z → Fin D) = D ^ n := by
    have hZ : Z.card = n := hc
    simp [Fintype.card_pi, Finset.prod_const, hZ]
  have hpt (x : Z → Fin D → ℝ) : ‖readingIntegrand R mag t u c T x‖ * (p * r) ≤
      K * crossingWeight t u Z N x := by
    let F (ν : Z → Fin D) := projectedHalves R mag t u c T (extendByZero x) (extendByZero ν)
    have hsum : ‖∑ ν : Z → Fin D, F ν‖ * (p * r) ≤ K * (∏ i : Z,
        aspect (scaledMomentum 1 (x i))) ^ N := by
      calc
        _ ≤ (∑ ν : Z → Fin D, ‖F ν‖) * (p * r) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (mul_nonneg hp.le hr)
        _ = ∑ ν : Z → Fin D, ‖F ν‖ * (p * r) := Finset.sum_mul _ _ _
        _ ≤ ∑ _ν : Z → Fin D, B * (∏ i : Z, aspect (scaledMomentum 1 (x i))) ^ N := by
          refine Finset.sum_le_sum fun ν _ => ?_
          simpa only [mul_assoc, aspectWeight_extendByZero] using hPoint x ν
        _ = _ := by simp [Finset.sum_const, hcard, nsmul_eq_mul, K, mul_assoc]
    calc
      _ = (∏ i : Z, ‖photonDensity ⟨u i, t i⟩ (x i)‖) * (‖∑ ν : Z → Fin D, F ν‖ * (p * r)) := by
        rw [readingIntegrand, norm_mul, Complex.norm_prod, mul_assoc]
        rfl
      _ ≤ (∏ i : Z, ‖photonDensity ⟨u i, t i⟩ (x i)‖) * (K * (∏ i : Z,
          aspect (scaledMomentum 1 (x i))) ^ N) :=
        mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by rw [crossingWeight, mul_left_comm]
  have hint : ‖∫ x, readingIntegrand R mag t u c T x‖ * (p * r) ≤ (K * M) * p := by
    calc
      _ ≤ (∫ x, ‖readingIntegrand R mag t u c T x‖) * (p * r) :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (mul_nonneg hp.le hr)
      _ = ∫ x, ‖readingIntegrand R mag t u c T x‖ * (p * r) := (integral_mul_const _ _).symm
      _ ≤ ∫ x, K * crossingWeight t u Z N x :=
        integral_mono (hRead.norm.mul_const _) (hWeight.const_mul _) hpt
      _ = K * ∫ x, crossingWeight t u Z N x := integral_const_mul _ _
      _ ≤ K * (M * p) := mul_le_mul_of_nonneg_left hMoment hK
      _ = _ := (mul_assoc _ _ _).symm
  change ‖∫ x, readingIntegrand R mag t u c T x‖ * r ≤ K * M
  apply le_of_mul_le_mul_right _ hp
  simpa only [mul_assoc, mul_comm r p] using hint

end

section

/-- The readings are bounded, with a gain for a small side photon. -/
theorem norm_scaledReading_le (n : ℕ) (hn : 1 ≤ n) (mag : Bool) (m : ℕ) (t : Times)
    (ht : t ∈ orth Photon) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ unitScales, ∀ c T,
    (photonsOfKind c T Side.crossing).card = n →
    let v := scaledSeries (evenDim m) t u
      (fun w => vertexSeries wickWords mag (evenDim m) w c) T
    ‖v‖ ≤ C ∧ ∀ i ∈ T, ∀ r : ℝ, 0 < r → (∀ j ∈ T, c j = Side.crossing → r ≤ u j) →
      ‖v‖ * r ≤ C * u i := by
  let D : ℕ := 4 + 2 * m
  have hD : 4 ≤ D := by dsimp [D]; omega
  let : NeZero D := ⟨by omega⟩
  have hEven : Even D := ⟨2 + m, by dsimp [D]; omega⟩
  have hcast : (D : ℝ) = evenDim m := by simp [D, evenDim, Nat.cast_add, Nat.cast_mul]
  obtain ⟨A, hring, halg, hfin, ⟨R⟩⟩ := exists_gammaRep D
  let := hring
  let := halg
  let := hfin
  obtain ⟨C, N, hC, hSize⟩ := (GammaRep.halves_bounds hEven hD R).2.1 t ht
  obtain ⟨M, hM, hIB⟩ := integral_prod_photonDensity_le D t ht N
  have hDn : 0 < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨((D : ℝ) ^ n * C) * M, mul_pos (mul_pos (pow_pos hDn _) hC) hM, ?_⟩
  intro u hu c T hc
  obtain ⟨hRead, hEq⟩ := GammaRep.reading_eq_integral_halves hEven R n hn mag t ht u hu c T hc
  obtain ⟨hWeight, hMoment⟩ := hIB u hu (photonsOfKind c T Side.crossing)
  dsimp only
  rw [← hcast, hEq]
  constructor
  · simpa only [mul_one] using
      (norm_integral_readingIntegrand_le R mag hu c T hc N zero_le_one hC.le hRead hWeight hMoment
        (fun x ν => by simpa only [mul_one] using (hSize u hu c T mag _ _).1))
  · intro i hi r hr hsmall
    have hsmall' : ∀ l ∈ photonsOfKind c T Side.crossing, r ≤ u l := fun l hl => by
      obtain ⟨hlT, hlz⟩ := Finset.mem_filter.mp hl
      exact hsmall l hlT hlz
    calc
      _ ≤ ((D : ℝ) ^ n * (C * u i)) * M :=
        norm_integral_readingIntegrand_le R mag hu c T hc N hr.le (mul_nonneg hC.le (mem_orth.mp
            hu.2 i).le)
          hRead hWeight hMoment (fun x ν => by
            simpa only [mul_right_comm C (aspectWeight (photonsOfKind c T Side.crossing)
                (extendByZero x) N) (u i)] using
              (hSize u hu c T mag (extendByZero x) (extendByZero ν)).2 i hi r hr hsmall')
      _ = _ := by ring

end

end

end

end QED.FourLoop.GroupV.SoftLimit
