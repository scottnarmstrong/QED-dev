/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Bounds

/-!
# A bound of the integrand after the rotation of the photon energies, and its limit
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.ChainPilot.KS (Physical)
open Filter Topology Set MeasureTheory
open scoped BigOperators Classical Matrix.Norms.Operator

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Routing on the displaced contour -/

/-- The photons over the line `j`. -/
def active (u : PlacedWord) (j : ℕ) : Finset ↥u.photons :=
  Finset.univ.filter fun l => (u.sites.take j).count (some l.val) = 1

/-- The sum of the photon momenta over the line `j`, with sign. -/
def velocity (u : PlacedWord) (y : ↥u.photons → Momentum) (j : ℕ) : Momentum :=
  -(∑ l ∈ active u j, y l)

/-- The energy of the line `j` on the shifted contour. -/
def shift (u : PlacedWord) (m b : ℝ) (j : ℕ) : ℝ :=
  m - (active u j).card * b

/-- A word with counterterms in the list has an irreducible word, an allowed place of the external
vertex, and the photons `0, …, n - 1`. -/
theorem member_key {q : Projection} {n : ℕ} {u : PlacedWord} {r : Contacts}
    (h : IsEntry q n u r) : u.IsFor q ∧ u.photons = firstPhotons u.photonCount := by
  have hu := (Finset.mem_filter.mp h.2.2.1).1
  obtain ⟨w, hw, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hu
  have hproper : IsIrreducibleWord (firstPhotons u.photonCount) (List.ofFn w) :=
      (Finset.mem_filter.mp hw).2
  have htags : u.photons = firstPhotons u.photonCount :=
    (congrArg PlacedWord.photons he).symm.trans hproper.2.1
  have hplace : IsPosition (List.ofFn w) p ∧ p.isSome = isVertex q := by
    unfold places at hp
    split at hp
    · rename_i hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨Finset.mem_Ico.mp hj, hv.symm⟩
    · rename_i hv
      obtain rfl : p = none := Finset.mem_singleton.mp hp
      exact ⟨trivial, (Bool.eq_false_of_not_eq_true hv).symm⟩
  have hw' : u.w = List.ofFn w := (congrArg PlacedWord.w he).symm
  have hp' : u.p = p := (congrArg PlacedWord.p he).symm
  refine ⟨⟨?_, ?_⟩, htags⟩
  · rw [hw', htags]
    exact hproper
  · rwa [hw', hp']

/-- A momentum with energy `a + z v₀`. -/
def energyMom (a : ℝ) (z : ℂ) (v : Momentum) : Reference.ComplexMomentum :=
  fun μ => if μ = 0 then (a : ℂ) + z * v μ else v μ

/-- The photon momenta with the energies on a rotated contour. -/
def contour (u : PlacedWord) (a : ℝ) (z : ℂ) (y : ↥u.photons → Momentum) (i : Photon) :
    Reference.ComplexMomentum :=
  if h : i ∈ u.photons then energyMom a z (y ⟨i, h⟩) else 0

/-- On the rotated contour the momentum of a line has the energy `shift + z · velocity`: the same
factor `z` for every line. -/
theorem contour_mom {u : PlacedWord} (m b : ℝ) (z : ℂ)
    (y : ↥u.photons → Momentum) (j : ℕ) :
    lineMomentum u m (contour u b z y) j =
      energyMom (shift u m b (j+1)) z (velocity u y (j+1)) := by
  unfold lineMomentum
  rw [show (∑ l : ↥u.photons, if (u.sites.take (j+1)).count (some l.val) = 1 then
      contour u b z y l else 0) =
      ∑ l ∈ active u (j+1), contour u b z y l from (Finset.sum_filter ..).symm]
  ext μ
  have hm (l : ↥u.photons) : contour u b z y l = energyMom b z (y l) := dite_eq_left l.2
  have happ (k : Fin 4) :
      ((∑ l ∈ active u (j+1), y l : Momentum) k) = ∑ l ∈ active u (j+1), y l k :=
    map_sum (Pi.evalAddMonoidHom (fun _ : Fin 4 => ℝ) k) y (active u (j+1))
  simp only [Pi.sub_apply, Finset.sum_apply, hm, velocity, shift, energyMom, Pi.neg_apply, happ]
  by_cases hμ : μ = 0
  · subst μ
    simp only [Pi.single_eq_same, ↓reduceIte, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_sum]
    ring
  · simp only [hμ, ite_false, Pi.single_eq_of_ne hμ, zero_sub, Complex.ofReal_neg,
      Complex.ofReal_sum]

/-- Specialize the affine gap routing to the vertical contour. -/
private theorem shifted_mom {u : PlacedWord} (m b : ℝ) (y : ↥u.photons → Momentum)
    (j : ℕ) :
    lineMomentum u m (shiftedMomenta u.w b y) j =
      shiftedBy (shift u m b (j+1)) (velocity u y (j+1)) :=
  contour_mom m b Complex.I y j

/-- The first endpoint of a photon changes the active set by that photon alone. -/
private theorem first_endpoint {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (l : ↥u.photons) :
    ∃ j : ℕ, j+1 < u.sites.length ∧ l ∉ active u j ∧ active u (j+1) = insert l (active u j) := by
  have hc := marked_count hu l
  have hl : some l.val ∈ u.sites := List.count_pos_iff.mp (by omega)
  let j := u.sites.idxOf (some l.val)
  have hj : j < u.sites.length := List.idxOf_lt_length_of_mem hl
  have ht : some l.val ∉ u.sites.take j := by simp [List.mem_take_iff_idxOf_lt hl, j]
  have h0 : (u.sites.take j).count (some l.val) = 0 := List.count_eq_zero_of_not_mem ht
  have hs : u.sites.take (j+1) = u.sites.take j ++ [some l.val] := by
    rw [List.take_succ_eq_append_getElem hj, List.getElem_idxOf]
  have h1 : (u.sites.take (j+1)).count (some l.val) = 1 := by simp [hs, h0]
  refine ⟨j, ?_, by simp [active, h0], ?_⟩
  · by_contra! contra
    rw [List.take_of_length_le contra, hc] at h1
    omega
  · ext k
    by_cases e : k = l
    · subst k
      simp [active, h1]
    · have e' : l.val ≠ k.val := fun h => e (Subtype.ext h.symm)
      simp [active, hs, e, e']

/-- The change across the first endpoint bounds the photon norm by the two gap norms. -/
private theorem norm_velocity_lower {q : Projection} {u : PlacedWord} (hu : u.IsFor q)
    (y : ↥u.photons → Momentum) :
    ∃ j : ℕ, 0 < j ∧ j < u.sites.length ∧ ‖y‖ ≤ 2 * ‖velocity u y j‖ := by
  have hn : Nonempty ↥u.photons := by
    obtain ⟨l, hl⟩ := hu.1.1
    exact ⟨⟨l, hl⟩⟩
  obtain ⟨l, -, hl⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ↥u.photons) (fun l => ‖y l‖)
      Finset.univ_nonempty
  have hy : ‖y‖ ≤ ‖y l‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => hl k (Finset.mem_univ _)
  obtain ⟨j, hj, hnot, hs⟩ := first_endpoint hu l
  have hchange : y l = velocity u y j - velocity u y (j+1) := by
    rw [velocity, velocity, hs, Finset.sum_insert hnot]
    abel
  have hb := (norm_sub_le (velocity u y j) (velocity u y (j+1)))
  rw [← hchange] at hb
  by_cases hle : ‖velocity u y j‖ ≤ ‖velocity u y (j+1)‖
  · exact ⟨j+1, by omega, hj, by linarith⟩
  · have hj0 : j ≠ 0 := by
      intro e
      subst j
      have hzero : velocity u y 0 = 0 := by
        simp [velocity, active, Finset.sum_empty]
      exact hle (by rw [hzero, norm_zero]; exact norm_nonneg _)
    exact ⟨j, by omega, by omega, by linarith⟩

/-- The dimensionless contour displacement is positive for physical parameters. -/
private theorem beta_pos {P : Params} (hP : Physical P) : 0 < contourShift P :=
  lt_min (by norm_num) (div_pos hP.hγ (mul_pos two_pos hP.hm))

/-- The shift of the photon energies is smaller than both photon masses. -/
theorem photon_mass_bounds {P : Params} (hP : Physical P) :
    (P.m * contourShift P)^2 < P.mγ^2 ∧ (P.m * contourShift P)^2 < P.Λ^2 := by
  have hb : contourShift P * (2 * P.m) ≤ P.mγ :=
    (le_div_iff₀ (mul_pos two_pos hP.hm)).mp (min_le_right _ _)
  have hγ : P.m * contourShift P < P.mγ := by nlinarith [hP.hγ]
  have hΛ := hγ.trans hP.hL
  have h0 := mul_nonneg hP.hm.le (beta_pos hP).le
  exact ⟨(sq_lt_sq₀ h0 hP.hγ.le).2 hγ, (sq_lt_sq₀ h0 (h0.trans hΛ.le)).2 hΛ⟩

/-- On a line between two vertices the shifted energy is smaller than the electron mass. -/
theorem gap_mass_bound {P : Params} (hP : Physical P) {q : Projection} {u : PlacedWord}
    (hu : u.IsFor q) {z : ℝ} (hz : IsNearShell P q z) (i : Fin u.sites.length)
    (hi : i.val+1 ≠ u.sites.length) :
    (shift u (P.m*z) (P.m*contourShift P) (i.val+1))^2 < P.m^2 := by
  have hlt : i.val+1 < u.sites.length := by omega
  obtain ⟨l, hl, hc⟩ := mark_open hu.1 hu.2.1 (Nat.succ_pos i.val) hlt
  let A := active u (i.val+1)
  have h1 : 1 ≤ A.card := Finset.Nonempty.card_pos
    ⟨⟨l, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have h4 : A.card ≤ 4 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ _)
  have h1' : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h1
  have h4' : (A.card : ℝ) ≤ 4 := by exact_mod_cast h4
  have hb := beta_pos hP
  have hb' : contourShift P ≤ 1/16 := min_le_left _ _
  obtain ⟨hz₁, hz₂⟩ := abs_lt.mp hz.1
  have hlo : 0 ≤ z - A.card * contourShift P := by
    linarith [mul_le_mul_of_nonneg_right h4' hb.le]
  have hhi : z - A.card * contourShift P < 1 := by
    linarith [mul_le_mul_of_nonneg_right h1' hb.le]
  have heq : shift u (P.m*z) (P.m*contourShift P) (i.val+1) =
      P.m * (z - A.card * contourShift P) := by
    dsimp only [shift, A]
    ring
  rw [heq]
  apply (sq_lt_sq₀ (mul_nonneg hP.hm.le hlo) hP.hm.le).2
  simpa only [mul_one] using mul_lt_mul_of_pos_left hhi hP.hm

/-! ## Uniform estimates for the shifted kernel -/

/-- The denominator `p² + M² - iε` of a propagator. -/
def denom (M ε : ℝ) (p : Reference.ComplexMomentum) : ℂ :=
  dotV p p + (M : ℂ)^2 - (ε : ℂ) * Complex.I

/-- The Minkowski square: minus the square of the energy plus the squares of the space components.
-/
theorem dot_self (p : Reference.ComplexMomentum) :
    dotV p p = -(p 0)^2 + ∑ j : Fin 3, (p j.succ)^2 := by
  have hm (i j : Fin 4) :
      (Minkowski.metric i j : ℂ) = if i = j then (if i = 0 then -1 else 1) else 0 := by
    by_cases h : i = j
    · subst j
      by_cases h' : i = 0 <;> simp [Minkowski.metric, h']
    · simp [Minkowski.metric, h]
  unfold dotV
  simp only [hm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, pow_two, neg_mul]

/-- The prescription has zero real part on the displaced vertical line. -/
private theorem denom_re (M a ε : ℝ) (v : Momentum) :
    (denom M ε (shiftedBy a v)).re = M^2 - a^2 + ∑ i : Fin 4, (v i)^2 := by
  rw [denom, dot_self, Fin.sum_univ_succ (f := fun i : Fin 4 => (v i)^2)]
  simp only [shiftedBy, ite_true, Fin.succ_ne_zero, ite_false, Complex.sub_re,
    Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, pow_two, Complex.re_sum]
  ring_nf

/-- A shifted denominator controls the square of the momentum uniformly in the prescription. -/
private theorem denom_lower {M a : ℝ} (hM : a^2 < M^2) (ε : ℝ) (v : Momentum) :
    min (M^2-a^2) 1 * (1 + ‖v‖^2) ≤ ‖denom M ε (shiftedBy a v)‖ := by
  let d := min (M^2-a^2) 1
  have hd : 0 < d := lt_min (sub_pos.mpr hM) zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hd₂ : d ≤ M^2-a^2 := min_le_left _ _
  have hv : ‖v‖^2 ≤ ∑ i : Fin 4, (v i)^2 := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => ‖v i‖)
        Finset.univ_nonempty
    have hvi : ‖v‖ ≤ ‖v i‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ _)
    calc
      ‖v‖^2 ≤ ‖v i‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hvi
      _ = (v i)^2 := by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ _ := Finset.single_le_sum (f := fun i => (v i)^2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
  calc
    d * (1 + ‖v‖^2) ≤ M^2 - a^2 + ∑ i : Fin 4, (v i)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hd₁ (sq_nonneg ‖v‖)]
    _ = (denom M ε (shiftedBy a v)).re := (denom_re ..).symm
    _ ≤ _ := Complex.re_le_norm _

/-- The vertical contour avoids each pole for all real prescriptions. -/
private theorem vertical_denom_ne {M a : ℝ} (hM : a^2 < M^2) (ε : ℝ) (v : Momentum) :
    denom M ε (shiftedBy a v) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (lt_min (sub_pos.mpr hM) zero_lt_one)
    (by positivity)) (denom_lower hM ε v))

/-- The same uniform bound written for the reciprocal. -/
private theorem inv_denom_bound {M a : ℝ} (hM : a^2 < M^2) (ε : ℝ) (v : Momentum) :
    ‖(denom M ε (shiftedBy a v))⁻¹‖ ≤
      (min (M^2-a^2) 1)⁻¹ * (1 + ‖v‖^2)⁻¹ := by
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos (lt_min (sub_pos.mpr hM) zero_lt_one) (by positivity))
    (denom_lower hM ε v)

/-- The norm of the regulated photon propagator: a constant times the norms of the two inverse
denominators. -/
theorem norm_pvAt (P : Params) (ε : ℝ) (p : Reference.ComplexMomentum)
    (hγ : denom P.mγ ε p ≠ 0) (hΛ : denom P.Λ ε p ≠ 0) :
    ‖(1/Complex.I) * photonDifference P ε p‖ =
      ‖(P.Λ : ℂ)^2 - (P.mγ : ℂ)^2‖ * ‖(denom P.mγ ε p)⁻¹‖ * ‖(denom P.Λ ε p)⁻¹‖ := by
  let A := denom P.mγ ε p
  let B := denom P.Λ ε p
  have hsub : B - A = (P.Λ : ℂ)^2 - (P.mγ : ℂ)^2 := by simp only [A, B, denom]; ring
  have hpv : photonDifference P ε p = (B - A) * A⁻¹ * B⁻¹ := by
    change A⁻¹ - B⁻¹ = _
    have hA : A ≠ 0 := hγ
    have hB : B ≠ 0 := hΛ
    field_simp
  rw [hpv, hsub]
  simp only [norm_mul, norm_div, norm_one, Complex.norm_I, div_one, one_mul, A, B]

/-- The two photon terms combine into a product of two resolvents. -/
private theorem photon_bound (P : Params) (a : ℝ) (hγ : a^2 < P.mγ^2)
    (hΛ : a^2 < P.Λ^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ v : Momentum,
      ‖(1 / Complex.I) * photonDifference P ε (shiftedBy a v)‖ ≤ C * ((1 + ‖v‖^2)⁻¹)^2 := by
  let dγ := min (P.mγ^2-a^2) 1
  let dΛ := min (P.Λ^2-a^2) 1
  have hdγ : 0 < dγ := lt_min (sub_pos.mpr hγ) zero_lt_one
  have hdΛ : 0 < dΛ := lt_min (sub_pos.mpr hΛ) zero_lt_one
  let c : ℂ := (P.Λ : ℂ)^2 - (P.mγ : ℂ)^2
  refine ⟨(‖c‖+1) * dγ⁻¹ * dΛ⁻¹, by positivity, fun ε v => ?_⟩
  let p := shiftedBy a v
  let A := denom P.mγ ε p
  let B := denom P.Λ ε p
  have hA : A ≠ 0 := vertical_denom_ne hγ ε v
  have hB : B ≠ 0 := vertical_denom_ne hΛ ε v
  change ‖(1 / Complex.I) * photonDifference P ε p‖ ≤ _
  rw [norm_pvAt P ε p hA hB]
  calc
    ‖c‖ * ‖A⁻¹‖ * ‖B⁻¹‖ ≤
        (‖c‖ + 1) * (dγ⁻¹ * (1 + ‖v‖^2)⁻¹) * (dΛ⁻¹ * (1 + ‖v‖^2)⁻¹) := by
      gcongr
      · linarith
      · exact inv_denom_bound hγ ε v
      · exact inv_denom_bound hΛ ε v
    _ = _ := by ring

/-- The shifted four-vector has at most linear growth in the real vector. -/
private theorem incoming_norm (a : ℝ) (v : Momentum) :
    ‖shiftedBy a v‖ ≤ |a| + ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases hi : i = 0
  · subst i
    simp only [shiftedBy, ite_true]
    calc
      _ ≤ ‖(a : ℂ)‖ + ‖Complex.I * v 0‖ := norm_add_le _ _
      _ = |a| + ‖v 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ _ := add_le_add_right (norm_le_pi_norm v 0) _
  · simp only [shiftedBy, hi, ite_false, Complex.norm_real]
    have := norm_le_pi_norm v i
    linarith [abs_nonneg a]

/-- The norm of `slash p` is at most a constant times the norm of `p`. -/
theorem slash_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Reference.ComplexMomentum, ‖slashV p‖ ≤ C * ‖p‖ := by
  let w := fun i : Fin 4 => (∑ j : Fin 4, ‖(Minkowski.metric i j : ℂ)‖) * ‖gamma i‖
  refine ⟨1 + ∑ i, w i, by positivity, fun p => ?_⟩
  have hs (i : Fin 4) : ‖∑ j, (Minkowski.metric i j : ℂ) * p j‖ ≤
      (∑ j : Fin 4, ‖(Minkowski.metric i j : ℂ)‖) * ‖p‖ := by
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p j) (norm_nonneg _)
  calc
    ‖slashV p‖ ≤ (∑ i, w i * ‖p‖) := by
      unfold slashV
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul]
      dsimp [w]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      gcongr
      linarith

/-- The matrix part of the electron propagator. -/
def propPart (P : Params) (ε : ℝ) (p : Reference.ComplexMomentum) : SeSpinMatrix :=
  (1/Complex.I) • ((denom P.m ε p)⁻¹ • ((P.m : ℂ) • (1 : SeSpinMatrix) - slashV p))

/-- The matrix part of an electron counterterm on a line. -/
def contactPart (P : Params) (D : Ct) (p : Reference.ComplexMomentum) (k : ℕ) : SeSpinMatrix :=
  (-Complex.I) • (gradedCounterterm P D.d₂ k • slashV p +
    (gradedCounterterm P D.dm k * (P.m : ℂ)) • (1 : SeSpinMatrix))

/-- The product of matrices for a line with its counterterms: a propagator `A` at both ends and
between them. -/
def lineProduct (A : SeSpinMatrix) (B : ℕ → SeSpinMatrix) : List ℕ → SeSpinMatrix
  | [] => A
  | k :: ks => lineProduct A B ks * B k * A

/-- Projecting the ordered gap string to its first component gives the matrix product. -/
private theorem string_fst (P : Params) (D : Ct) (ε : ℝ) (p : Reference.ComplexMomentum) (c :
    ℂ) (b : Fin 3)
    (L : List ℕ) :
    (lineWithContacts (electronFactor P ε p c b) (insertionFactor P D p c b) L).fst =
      lineProduct (propPart P ε p) (contactPart P D p) L := by
  induction L with
  | nil => simp [lineWithContacts, lineProduct]; rfl
  | cons k ks ih =>
    have aux (Y : SeCtDual) (B : ℕ → SeCtDual) :
        lineWithContacts Y B (k :: ks) = lineWithContacts Y B ks * B k * Y := by
      simp only [lineWithContacts, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [aux, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, ih]
    rfl

/-- A numerator of degree one over a denominator of degree two decays with one power. -/
theorem decay_ratio (x : ℝ) (hx : 0 ≤ x) :
    (1+x^2)⁻¹ * (1+x) ≤ 2 * (1+x)⁻¹ := by
  rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x-1)]

/-- Linear numerator growth, combined with the quadratic denominator, gives decay in each gap. -/
private theorem prop_bound (P : Params) (a : ℝ) (ha : a^2 < P.m^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ v : Momentum,
      ‖propPart P ε (shiftedBy a v)‖ ≤ C * (1 + ‖v‖)⁻¹ := by
  obtain ⟨K, hK, hslash⟩ := slash_bound
  let H := 1 + |P.m| + K * (|a| + 1)
  let d := min (P.m^2-a^2) 1
  have hH : 0 < H := by dsimp [H]; positivity
  have hd : 0 < d := lt_min (sub_pos.mpr ha) zero_lt_one
  refine ⟨2 * H * d⁻¹, by positivity, fun ε v => ?_⟩
  have hn : ‖(P.m : ℂ) • (1 : SeSpinMatrix) - slashV (shiftedBy a v)‖ ≤
      H * (1 + ‖v‖) := by
    calc
      _ ≤ ‖(P.m : ℂ) • (1 : SeSpinMatrix)‖ + ‖slashV (shiftedBy a v)‖ := norm_sub_le _ _
      _ ≤ |P.m| + K * (|a| + ‖v‖) := by
        simp only [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add_right ((hslash _).trans (mul_le_mul_of_nonneg_left
          (incoming_norm a v) hK.le)) _
      _ ≤ _ := by
        dsimp [H]
        nlinarith [norm_nonneg v, abs_nonneg a, abs_nonneg P.m,
          mul_nonneg hK.le (abs_nonneg a), mul_nonneg (abs_nonneg P.m) (norm_nonneg v),
          mul_nonneg (mul_nonneg hK.le (abs_nonneg a)) (norm_nonneg v)]
  have hratio := decay_ratio ‖v‖ (norm_nonneg v)
  unfold propPart
  simp only [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  calc
    _ ≤ (d⁻¹ * (1 + ‖v‖^2)⁻¹) * (H * (1 + ‖v‖)) :=
      mul_le_mul (inv_denom_bound ha ε v) hn (norm_nonneg _) (by positivity)
    _ = H * d⁻¹ * ((1 + ‖v‖^2)⁻¹ * (1 + ‖v‖)) := by ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hratio (show 0 ≤ H * d⁻¹ by positivity)
      convert this using 1
      ring

/-- An insertion grows at most linearly in the gap momentum. -/
private theorem contact_bound (P : Params) (D : Ct) (a : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Momentum, ‖contactPart P D (shiftedBy a v) k‖ ≤ C * (1 + ‖v‖) := by
  obtain ⟨K, hK, hslash⟩ := slash_bound
  let A := ‖gradedCounterterm P D.d₂ k‖ * K
  let B := ‖gradedCounterterm P D.dm k * (P.m : ℂ)‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := norm_nonneg _
  refine ⟨1 + A * (|a| + 1) + B, by positivity, fun v => ?_⟩
  simp only [contactPart, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ A * (|a| + ‖v‖) + B := by
      apply (norm_add_le ..).trans
      simp only [norm_smul, norm_one, mul_one, B]
      dsimp [A]
      rw [mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        ((hslash _).trans (mul_le_mul_of_nonneg_left (incoming_norm a v) hK.le)) (norm_nonneg _)) _
    _ ≤ _ := by
      nlinarith [norm_nonneg v, abs_nonneg a, mul_nonneg hA (abs_nonneg a),
        mul_nonneg hB (norm_nonneg v), mul_nonneg (mul_nonneg hA (abs_nonneg a)) (norm_nonneg v)]

/-- A line with counterterms decays like one propagator: each counterterm grows with one power and
brings one more propagator. -/
theorem line_bound {X : Type} (A : X → SeSpinMatrix) (B : ℕ → X → SeSpinMatrix)
    (s : X → ℝ) (hs : ∀ x, 0 < s x)
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖A x‖ ≤ C * (s x)⁻¹)
    (hB : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ x, ‖B k x‖ ≤ C * s x) (L : List ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖lineProduct (A x) (fun k => B k x) L‖ ≤ C * (s x)⁻¹ := by
  induction L with
  | nil => exact hA
  | cons k ks ih =>
    obtain ⟨CA, hCA, ha⟩ := hA
    obtain ⟨CB, hCB, hb⟩ := hB k
    obtain ⟨CL, hCL, hl⟩ := ih
    refine ⟨CL * CB * CA, by positivity, fun x => ?_⟩
    have hx := hs x
    rw [lineProduct]
    calc
      _ ≤ ‖lineProduct (A x) (fun k => B k x) ks‖ * ‖B k x‖ * ‖A x‖ :=
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      _ ≤ (CL * (s x)⁻¹) * (CB * s x) * (CA * (s x)⁻¹) := by
        gcongr
        · exact hl x
        · exact hb x
        · exact ha x
      _ = _ := by field_simp

/-- Every gap on the shifted contour has the same decay estimate with its own constant. -/
private theorem shifted_line_bound (P : Params) (D : Ct) (L : List ℕ) (a : ℝ)
    (ha : a^2 < P.m^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ v : Momentum,
      ‖lineProduct (propPart P ε (shiftedBy a v)) (contactPart P D (shiftedBy a v)) L‖ ≤
        C * (1 + ‖v‖)⁻¹ := by
  have hA : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × Momentum,
      ‖propPart P x.1 (shiftedBy a x.2)‖ ≤ C * (1 + ‖x.2‖)⁻¹ := by
    obtain ⟨C, hC, hb⟩ := prop_bound P a ha
    exact ⟨C, hC, fun x => hb x.1 x.2⟩
  have hB (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × Momentum,
      ‖contactPart P D (shiftedBy a x.2) k‖ ≤ C * (1 + ‖x.2‖) := by
    obtain ⟨C, hC, hb⟩ := contact_bound P D a k
    exact ⟨C, hC, fun x => hb x.2⟩
  obtain ⟨C, hC, h⟩ := line_bound (X := ℝ × Momentum) _ _ (fun x => 1 + ‖x.2‖)
    (fun _ => by positivity) hA hB L
  exact ⟨C, hC, fun ε v => h (ε, v)⟩

/-- The matrix of a vertex of the word. -/
def sitePart (u : PlacedWord) (V : ℕ → ℂ) (J : ℕ → SeSpinMatrix) (ρ : ↥u.photons → Fin 4)
    (i : Fin u.sites.length) : SeSpinMatrix :=
  let g := match u.sites.get i with
    | none => 0
    | some l => if h : l ∈ u.photons then ρ ⟨l,h⟩ else 0
  let G := V i • gamma g
  if i.val + 1 = u.sites.length then G else J i * G

/-- The trace, summed over the photon indices. -/
def spinPart (u : PlacedWord) (V : ℕ → ℂ) (J : ℕ → SeSpinMatrix) : ℂ :=
  restTrace (∑ ρ : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (ρ l)) •
    (List.ofFn (sitePart u V J ρ)).reverse.prod)

/-- The line `i` with its counterterms, as a matrix. -/
def gaps (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts) (z ε : ℝ) (ξ : Photon →
    Reference.ComplexMomentum)
    (i : ℕ) : SeSpinMatrix :=
  let p := lineMomentum u (P.m*z) ξ i
  lineProduct (propPart P ε p) (contactPart P D p) (contactsAt r i).2

/-- The factor of the momentum integral. -/
def prefactor (u : PlacedWord) : ℂ :=
  (1/Complex.I) / (2 * (Real.pi : ℂ)) ^ (4*u.photonCount)

/-- The first projection commutes with an ordered list product. -/
private theorem fst_prod (L : List SeCtDual) : L.prod.fst = (L.map TrivSqZeroExt.fst).prod := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.prod_cons, TrivSqZeroExt.fst_mul, ih, List.map_cons]

/-- For the self-energy and the charge the integrand is a constant times the photon propagators
times the trace over the line. -/
theorem scalar_kernel (P : Params) (D : Ct) {q : Projection} (hq : q ≠ .pauli)
    (z : ℝ) (u : PlacedWord) (r : Contacts) (ε : ℝ) (ξ : Photon → Reference.ComplexMomentum) :
    physicalKernel P D q z u r ε ξ = prefactor u *
        ((∏ i : ↥u.photons, (1/Complex.I) * photonDifference P ε (ξ i)) *
          spinPart u (vertexFactor P D r) (gaps P D u r z ε ξ)) := by
  unfold physicalKernel prefactor spinPart
  congr 2
  unfold projection restTrace lineMatrix
  rw [ite_eq_right hq, TrivSqZeroExt.fst_sum]
  congr 3
  apply Finset.sum_congr rfl
  intro ρ _
  rw [TrivSqZeroExt.fst_smul, fst_prod, List.map_reverse, List.map_ofFn]
  congr 3
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def, sitePart]
  split
  · rfl
  · rw [TrivSqZeroExt.fst_mul, physicalLine, string_fst]
    rfl

/-- Each matrix entry is bounded by the operator norm. -/
private theorem matrix_entry_bound (A : SeSpinMatrix) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  change (‖A i j‖₊ : ℝ) ≤ (‖A‖₊ : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i))

/-- The normalized trace costs at most the fixed rest-spin matrix norm. -/
private theorem norm_selfTrace (A : SeSpinMatrix) : ‖restTrace A‖ ≤ ‖sdRestSpinSum‖ * ‖A‖ := by
  unfold restTrace Matrix.trace
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by norm_num)]
  calc
    _ ≤ ∑ _i : Fin 4, ‖sdRestSpinSum‖ * ‖A‖ := by
      exact norm_sum_le_of_le _ fun i _ =>
        (matrix_entry_bound (sdRestSpinSum * A) i i).trans (norm_mul_le ..)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A bound of the Dirac matrices. -/
def gammaBoundRot : ℝ := 1 + ∑ j : Fin 4, ‖gamma j‖

/-- One constant bounds all four gamma matrices. -/
private theorem gamma_le (i : Fin 4) : ‖gamma i‖ ≤ gammaBoundRot := by
  unfold gammaBoundRot
  exact (Finset.single_le_sum (f := fun j => ‖gamma j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (by linarith)

/-- The trace over the line is at most a constant times the product of the bounds for the vertices
and the lines. -/
theorem spinTrace_bound (u : PlacedWord) (V : ℕ → ℂ) (J : ℕ → SeSpinMatrix)
    (w : Fin u.sites.length → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hLast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → 1 ≤ w i)
    (hGap : ∀ i : Fin u.sites.length, i.val + 1 ≠ u.sites.length → ‖J i‖ ≤ w i) :
    ‖spinPart u V J‖ ≤
      (‖sdRestSpinSum‖ * Fintype.card (↥u.photons → Fin 4)) *
        ∏ i : Fin u.sites.length, ((‖V i‖ * gammaBoundRot) * w i) := by
  let W := ∏ i : Fin u.sites.length, ((‖V i‖ * gammaBoundRot) * w i)
  have hγ : 0 ≤ gammaBoundRot := by unfold gammaBoundRot; positivity
  have hb (ρ : ↥u.photons → Fin 4) (i : Fin u.sites.length) :
      ‖sitePart u V J ρ i‖ ≤ (‖V i‖ * gammaBoundRot) * w i := by
    unfold sitePart
    dsimp only
    split
    · rename_i hi
      rw [norm_smul]
      calc
        _ ≤ ‖V i‖ * gammaBoundRot :=
          mul_le_mul_of_nonneg_left (gamma_le _) (norm_nonneg _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hγ) (hLast i hi)
    · rename_i hi
      refine (norm_mul_le ..).trans ?_
      simp only [norm_smul]
      rw [mul_comm (‖V i‖ * gammaBoundRot)]
      exact mul_le_mul (hGap i hi)
        (mul_le_mul_of_nonneg_left (gamma_le _) (norm_nonneg _)) (by positivity) (hw i)
  have hp (ρ : ↥u.photons → Fin 4) :
      ‖(List.ofFn (sitePart u V J ρ)).reverse.prod‖ ≤ W := by
    refine (List.norm_prod_le _).trans ?_
    rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb ρ i)
  have hs (ρ : ↥u.photons → Fin 4) : ‖∏ l, sdTraceMetricSign (ρ l)‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro l _
    unfold sdTraceMetricSign
    split <;> simp
  unfold spinPart
  calc
    _ ≤ ‖sdRestSpinSum‖ * ‖∑ ρ : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (ρ l)) •
          (List.ofFn (sitePart u V J ρ)).reverse.prod‖ := norm_selfTrace _
    _ ≤ ‖sdRestSpinSum‖ * ∑ _ρ : ↥u.photons → Fin 4, W := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_sum_le_of_le _ fun ρ _ => by simpa only [norm_smul, hs, one_mul] using hp ρ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

/-- A gap carrying the largest available momentum supplies the remaining decay. -/
private theorem shifted_spin_bound (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (hP : Physical P) {q : Projection} (hu : u.IsFor q) {z : ℝ} (hz : IsNearShell P q z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ y : ↥u.photons → Momentum,
      ‖spinPart u (vertexFactor P D r) (gaps P D u r z ε (shiftedMomenta u.w (P.m * contourShift P)
          y))‖ ≤
        C * (momentumSize u.w y)⁻¹ := by
  let b := P.m * contourShift P
  have hsite (i : Fin u.sites.length) : ∃ C : ℝ, 1 ≤ C ∧
      (i.val + 1 ≠ u.sites.length → ∀ ε : ℝ, ∀ y : ↥u.photons → Momentum,
      ‖gaps P D u r z ε (shiftedMomenta u.w b y) i‖ ≤ C * (1 + ‖velocity u y (i.val+1)‖)⁻¹) := by
    by_cases hi : i.val + 1 = u.sites.length
    · exact ⟨1, le_rfl, fun hn => (hn hi).elim⟩
    · have hsq := gap_mass_bound hP hu hz i hi
      obtain ⟨C, hC, hh⟩ := shifted_line_bound P D (contactsAt r i).2 _ hsq
      refine ⟨max C 1, le_max_right _ _, fun _ ε y => ?_⟩
      dsimp only [gaps]
      rw [shifted_mom]
      exact (hh ε _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  choose A hA hgap using hsite
  let U := ∏ i : Fin u.sites.length, ((‖vertexFactor P D r i‖ * gammaBoundRot) * A i)
  have hγ : 0 ≤ gammaBoundRot := by unfold gammaBoundRot; positivity
  have hU : 0 ≤ U := Finset.prod_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) hγ) (zero_le_one.trans (hA i))
  let T := ‖sdRestSpinSum‖ * (Fintype.card (↥u.photons → Fin 4) : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨2 * T * U + 1, by positivity, fun ε y => ?_⟩
  obtain ⟨j, hj, hj', hlarge⟩ := norm_velocity_lower hu y
  let k : Fin u.sites.length := ⟨j-1, by omega⟩
  have hk : k.val+1 = j := by dsimp [k]; omega
  have hk' : k.val+1 ≠ u.sites.length := by omega
  let w := fun i : Fin u.sites.length => if i = k then (1 + ‖velocity u y j‖)⁻¹ else 1
  have hw0 (i : Fin u.sites.length) : 0 ≤ w i := by unfold w; split <;> positivity
  have hlast (i : Fin u.sites.length) (hi : i.val+1 = u.sites.length) : 1 ≤ A i * w i := by
    have hn : i ≠ k := fun he => hk' (he ▸ hi)
    simpa only [w, ite_eq_right hn, mul_one] using hA i
  have hrest (i : Fin u.sites.length) (hi : i.val+1 ≠ u.sites.length) :
      ‖gaps P D u r z ε (shiftedMomenta u.w b y) i‖ ≤ A i * w i := by
    by_cases e : i = k
    · subst i
      simpa only [w, ite_eq_left rfl, hk] using hgap k hi ε y
    · exact (hgap i hi ε y).trans (by
        simp only [w, ite_eq_right e, mul_one]
        exact mul_le_of_le_one_right (zero_le_one.trans (hA i))
          (inv_le_one_of_one_le₀ (by linarith [norm_nonneg (velocity u y (i.val+1))])))
  have hprod : (∏ i : Fin u.sites.length, ((‖vertexFactor P D r i‖ * gammaBoundRot) * (A i * w i)))
      =
      U * (1 + ‖velocity u y j‖)⁻¹ := by
    calc
      _ = ∏ i : Fin u.sites.length, (((‖vertexFactor P D r i‖ * gammaBoundRot) * A i) * w i) := by
        simp only [mul_assoc]
      _ = U * (∏ i, w i) := Finset.prod_mul_distrib
      _ = _ := by simp [w]
  have hrate : (1 + ‖velocity u y j‖)⁻¹ ≤ 2 * (momentumSize u.w y)⁻¹ := by
    change (1 + ‖velocity u y j‖)⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹
    have h1 : 0 < 1 + ‖velocity u y j‖ := by positivity
    have h2 : 0 < 1 + ‖y‖ := by positivity
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ h1, div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith only [hlarge]
  calc
    _ ≤ T * (U * (1 + ‖velocity u y j‖)⁻¹) := by
      rw [← hprod]
      exact spinTrace_bound u _ _ (fun i => A i * w i)
        (fun i => mul_nonneg (zero_le_one.trans (hA i)) (hw0 i)) hlast hrest
    _ ≤ T * (U * (2 * (momentumSize u.w y)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrate hU) hT
    _ = (2 * T * U) * (momentumSize u.w y)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (show 0 ≤ (1 + ‖y‖)⁻¹ by positivity)

/-- The integrand after the rotation has an integrable bound that is the same for every real `ε`.
-/
theorem rotated_bound (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (hP : Physical P) {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q)
    {z : ℝ} (hz : IsNearShell P q z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ y, ‖rotatedIntegrand P D q z u r ε y‖ ≤ C * majorant u.w y := by
  obtain ⟨CS, hCS, hs⟩ := shifted_spin_bound P D u r hP hu hz
  let a := P.m * contourShift P
  obtain ⟨hγ, hΛ⟩ := photon_mass_bounds hP
  obtain ⟨CP, hCP, hh⟩ := photon_bound P a hγ hΛ
  refine ⟨(‖prefactor u‖+1) * CP ^ u.photonCount * CS, by positivity, fun ε y => ?_⟩
  let f := fun i : ↥u.photons => (1 + ‖y i‖^2)⁻¹ ^ 2
  have hph : ‖∏ i : ↥u.photons, (1/Complex.I) * photonDifference P ε (shiftedMomenta u.w a y i)‖ ≤
      CP ^ u.photonCount * ∏ i, f i := by
    have hp : (∏ _i : ↥u.photons, CP) = CP ^ u.photonCount := by simp [PlacedWord.photonCount]
    rw [norm_prod, ← hp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hi : shiftedMomenta u.w a y i = shiftedBy a (y i) := dite_eq_left i.2
    rw [hi]
    exact hh ε _
  unfold rotatedIntegrand
  rw [scalar_kernel P D hq, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow,
      one_mul]
  have hsize : 0 < momentumSize u.w y := by unfold momentumSize; positivity
  calc
    _ ≤ (‖prefactor u‖+1) * ((CP ^ u.photonCount * ∏ i, f i) * (CS * (momentumSize u.w y)⁻¹)) := by
      exact mul_le_mul (by linarith) (mul_le_mul hph (hs ε y) (norm_nonneg _) (by
        exact mul_nonneg (pow_nonneg hCP.le _) (Finset.prod_nonneg fun _ _ => by positivity)))
        (by positivity) (by positivity)
    _ = _ := by unfold majorant; change _ = _ * ((momentumSize u.w y)⁻¹ * ∏ i, f i); ring

/-- The integrand after the rotation has an integrable bound that does not depend on `ε`. -/
theorem norm_rotatedIntegrand_le : NormRotatedIntegrandLe := by
  intro P D hP q n _ hq u r hm z hz
  obtain ⟨C, hC, h⟩ := rotated_bound P D u r hP hq (member_key hm).1 hz
  exact ⟨C, hC, fun ε _ y => h ε y⟩

/-! ## Continuity and the prescription limit -/

/-- Momentum routing is affine in the photon momenta. -/
private theorem continuous_mom {X : Type*} [TopologicalSpace X] {u : PlacedWord} {m : ℝ}
    {ξ : X → Photon → Reference.ComplexMomentum} (hc : ∀ i, Continuous fun x => ξ x i) (j : ℕ) :
    Continuous fun x => lineMomentum u m (ξ x) j := by
  unfold lineMomentum
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
  split
  · exact hc i
  · exact continuous_const

/-- The denominator is a polynomial in its momentum and prescription arguments. -/
private theorem continuous_denom {X : Type*} [TopologicalSpace X] {M : ℝ}
    {ε : X → ℝ} {p : X → Reference.ComplexMomentum} (he : Continuous ε) (hp : Continuous p) :
    Continuous fun x => denom M (ε x) (p x) := by
  simp only [denom, dot_self]
  have h (i : Fin 4) : Continuous fun x => p x i := (continuous_apply i).comp hp
  refine ((((h 0).pow 2).neg.add
    (continuous_finsetSum _ fun i _ => (h i.succ).pow 2)).add continuous_const).sub ?_
  exact (Complex.continuous_ofReal.comp he).mul continuous_const

/-- The slash matrix is continuous in the momentum components. -/
private theorem continuous_slash {X : Type*} [TopologicalSpace X] {p : X →
    Reference.ComplexMomentum}
    (hp : Continuous p) : Continuous fun x => slashV (p x) := by
  unfold slashV
  exact continuous_finsetSum _ fun i _ =>
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hp)).smul
      continuous_const

/-- A gap product is continuous wherever its denominator is nonzero. -/
private theorem continuous_line {X : Type*} [TopologicalSpace X] (P : Params) (D : Ct)
    {ε : X → ℝ} {p : X → Reference.ComplexMomentum} (he : Continuous ε) (hp : Continuous p)
    (hn : ∀ x, denom P.m (ε x) (p x) ≠ 0) (L : List ℕ) :
    Continuous fun x => lineProduct (propPart P (ε x) (p x)) (contactPart P D (p x)) L := by
  have hA : Continuous fun x => propPart P (ε x) (p x) := by
    unfold propPart
    exact (continuous_const (y := 1/Complex.I)).smul (((continuous_denom he hp).inv₀ hn).smul
      (continuous_const.sub (continuous_slash hp)))
  have hB (k : ℕ) : Continuous fun x => contactPart P D (p x) k := by
    unfold contactPart
    exact (continuous_const (y := -Complex.I)).smul
      (((continuous_const (y := gradedCounterterm P D.d₂ k)).smul (continuous_slash hp)).add
        (continuous_const (y := (gradedCounterterm P D.dm k * (P.m : ℂ)) • (1 : SeSpinMatrix))))
  induction L with
  | nil => exact hA
  | cons k ks ih => exact (ih.matrix_mul (hB k)).matrix_mul hA

/-- Continuity of the gap matrices passes through the ordered spin product and trace. -/
private theorem continuous_spinPart {X : Type*} [TopologicalSpace X] (u : PlacedWord) (V : ℕ → ℂ)
    {J : X → ℕ → SeSpinMatrix}
    (hJ : ∀ i : Fin u.sites.length, i.val + 1 ≠ u.sites.length → Continuous fun x => J x i) :
    Continuous fun x => spinPart u V (J x) := by
  have hchain (ρ : ↥u.photons → Fin 4) :
      Continuous fun x => (List.ofFn (sitePart u V (J x) ρ)).reverse.prod := by
    have hsite (i : Fin u.sites.length) : Continuous fun x => sitePart u V (J x) ρ i := by
      unfold sitePart
      dsimp only
      split
      · exact continuous_const
      · rename_i hi
        exact (hJ i hi).matrix_mul continuous_const
    simpa only [List.map_reverse, List.map_ofFn, Function.comp_def, id] using
      (continuous_list_prod (f := fun i x => sitePart u V (J x) ρ i)
        (List.ofFn (id : Fin u.sites.length → Fin u.sites.length)).reverse (fun i _ => hsite i))
  have hs : Continuous fun x => ∑ ρ : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (ρ l)) •
      (List.ofFn (sitePart u V (J x) ρ)).reverse.prod :=
    continuous_finsetSum _ fun ρ _ =>
      (continuous_const (y := ∏ l, sdTraceMetricSign (ρ l))).smul (hchain ρ)
  unfold spinPart restTrace
  exact (((continuous_const (y := sdRestSpinSum)).matrix_mul hs).matrix_trace).div_const _

/-- The integrand is continuous along a continuous family of momenta on which no denominator
vanishes. -/
theorem continuous_scalar_kernel {X : Type*} [TopologicalSpace X] (P : Params)
    (D : Ct) {q : Projection} (hq : q ≠ .pauli) (z : ℝ) (u : PlacedWord) (r : Contacts)
    {ε : X → ℝ} {ξ : X → Photon → Reference.ComplexMomentum}
    (he : Continuous ε) (hc : ∀ i, Continuous fun x => ξ x i)
    (hγ : ∀ (x : X) (i : ↥u.photons), denom P.mγ (ε x) (ξ x i) ≠ 0)
    (hΛ : ∀ (x : X) (i : ↥u.photons), denom P.Λ (ε x) (ξ x i) ≠ 0)
    (hm : ∀ (x : X) (i : Fin u.sites.length), i.val + 1 ≠ u.sites.length →
      denom P.m (ε x) (lineMomentum u (P.m*z) (ξ x) i) ≠ 0) :
    Continuous fun x => physicalKernel P D q z u r (ε x) (ξ x) := by
  simp only [scalar_kernel P D hq]
  refine continuous_const.mul ((continuous_finsetProd _ fun i _ =>
    continuous_const.mul ?_).mul (continuous_spinPart _ _ fun i hi => ?_))
  · change Continuous fun x => (denom P.mγ (ε x) (ξ x i))⁻¹ - (denom P.Λ (ε x) (ξ x i))⁻¹
    exact ((continuous_denom he (hc i)).inv₀ (fun x => hγ x i)).sub
      ((continuous_denom he (hc i)).inv₀ (fun x => hΛ x i))
  · exact continuous_line P D he (continuous_mom hc i) (fun x => hm x i hi) (contactsAt r i).2

/-- The integrand after the rotation is continuous in `ε` and the photon momenta together. -/
theorem continuous_rotated (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (hP : Physical P) {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q)
    {z : ℝ} (hz : IsNearShell P q z) :
    Continuous fun x : ℝ × Reference.PhotonMomenta u.w => rotatedIntegrand P D q z u r x.1 x.2 := by
  let a := P.m * contourShift P
  obtain ⟨hγ, hΛ⟩ := photon_mass_bounds hP
  have hc (i : Photon) : Continuous fun x : ℝ × Reference.PhotonMomenta u.w => shiftedMomenta u.w a
      x.2 i := by
    unfold shiftedMomenta
    split
    · rename_i hi
      have hEval (j : Fin 4) :
          Continuous fun x : ℝ × Reference.PhotonMomenta u.w => (x.2 ⟨i, hi⟩ j : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp
          ((continuous_apply (⟨i, hi⟩ : ↥u.w.toFinset)).comp continuous_snd))
      refine continuous_pi fun j => ?_
      by_cases hj : j = 0
      · simp only [shiftedBy, ite_eq_left hj]
        exact ((hEval j).const_mul Complex.I).const_add (a : ℂ)
      · simpa only [shiftedBy, ite_eq_right hj] using hEval j
    · exact continuous_const
  unfold rotatedIntegrand
  refine continuous_const.mul (continuous_scalar_kernel P D hq z u r continuous_fst hc ?_ ?_ ?_)
  · intro x i
    rw [show shiftedMomenta u.w a x.2 i = shiftedBy a (x.2 i) from dite_eq_left i.2]
    exact vertical_denom_ne hγ _ _
  · intro x i
    rw [show shiftedMomenta u.w a x.2 i = shiftedBy a (x.2 i) from dite_eq_left i.2]
    exact vertical_denom_ne hΛ _ _
  · intro x i hi
    rw [shifted_mom (u := u) (P.m*z) (P.m*contourShift P) x.2 i]
    exact vertical_denom_ne (gap_mass_bound hP hu hz i hi) _ _

/-- The limit `ε → 0⁺` after the rotation; from the statements it depends on. -/
theorem tendsto_integral_rotatedIntegrand_of : NormRotatedIntegrandLe → IntegrableMajorant →
    PhysicalValueEq → TendstoIntegralRotatedIntegrand := by
  intro hF h8 _ P D hP q n hn hq u r hmem z hz
  obtain ⟨C, _, hb⟩ := hF P D hP q n hn hq u r hmem z hz
  have hc := continuous_rotated P D u r hP hq (member_key hmem).1 hz
  change Tendsto (fun ε => ∫ y, rotatedIntegrand P D q z u r ε y) (𝓝[>] 0)
    (𝓝 (∫ y, rotatedIntegrand P D q z u r 0 y))
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * majorant u.w y)
    ?_ ?_ ((h8 u.w).const_mul C) ?_
  · exact Eventually.of_forall fun ε => by
      have h := hc.comp (continuous_const.prodMk continuous_id :
        Continuous fun y : Reference.PhotonMomenta u.w => (ε,y))
      exact h.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact ae_of_all _ (hb ε ⟨hε.1.le, hε.2.le⟩)
  · exact ae_of_all _ fun y => by
      have h := hc.comp (continuous_id.prodMk continuous_const : Continuous fun ε : ℝ => (ε,y))
      exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ## Deformation of the energy integrals -/

/-- The denominator of a propagator as a function of its energy variable on a rotated contour. -/
def turnDenom (Q a ε : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (Q : ℂ) - ((a : ℂ) + z * t)^2 - (ε : ℂ) * Complex.I

/-- The denominator at a momentum with energy `a + z v₀`, as a function of `v₀`. -/
theorem denom_energyMom (M a ε : ℝ) (z : ℂ) (v : Momentum) :
    denom M ε (energyMom a z v) =
      turnDenom (M^2 + ∑ i : Fin 3, (v i.succ)^2) a ε z (v 0) := by
  rw [denom, dot_self]
  simp only [energyMom, ite_true, Fin.succ_ne_zero, ite_false, turnDenom, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_sum]
  ring

end

end QED.FourLoop.GroupV.Link
