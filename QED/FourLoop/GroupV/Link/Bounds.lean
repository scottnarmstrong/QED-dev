/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The electron line on the shifted contour: lower bound of the denominators and decay
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.ChainPilot.KS (Physical)
open scoped Classical Matrix.Norms.Operator

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- **The shift of the contour is admissible**: positive, at most `1/16`, below both photon masses,
and small enough for four photons. -/
theorem contourShift_bounds : ContourShiftBounds := by
  intro P hP
  have hm := hP.hm
  have hβ : contourShift P ≤ 1 / 16 := min_le_left _ _
  have hb : contourShift P ≤ P.mγ / (2 * P.m) := min_le_right _ _
  have hmul : contourShift P * (2 * P.m) ≤ P.mγ := (le_div_iff₀ (by positivity)).mp hb
  have hγ : contourShift P * P.m < P.mγ := by linarith [hP.hγ]
  exact ⟨lt_min (by norm_num) (div_pos hP.hγ (by positivity)),
    hβ, hγ, hγ.trans hP.hL, by linarith⟩

/-- Inserting the external vertex keeps an open photon in each interior prefix. -/
theorem mark_open {w : List Photon} {T : Finset Photon} (hw : IsIrreducibleWord T w) {p : Option ℕ}
    (hp : IsPosition w p) {n : ℕ} (hn : 0 < n) (hn' : n < (markedWord w p).length) :
    ∃ i ∈ T, ((markedWord w p).take n).count (some i) = 1 := by
  have ho := hw.2.2.2
  have comp (l : List Photon) (i : Photon) : (l.map some).count (some i) = l.count i :=
    List.count_map_of_injective l some (Option.some_injective _) i
  cases p with
  | none =>
    simp only [markedWord, List.length_map] at hn'
    obtain ⟨i, hi, h⟩ := ho n hn hn'
    refine ⟨i, hi, ?_⟩
    rwa [markedWord, ← List.map_take, comp]
  | some j =>
    change 0 < j ∧ j < w.length at hp
    have h₁ : ((w.take j).map some).length = j := by
      rw [List.length_map, List.length_take_of_le hp.2.le]
    have h₂ : ((w.take j).map some ++ [none]).length = j+1 := by
      rw [List.length_append, h₁]; rfl
    by_cases h : n ≤ j
    · obtain ⟨i, hi, he⟩ := ho n hn (h.trans_lt hp.2)
      refine ⟨i, hi, ?_⟩
      rw [markedWord, List.take_append_of_le_length (h₂.symm ▸ Nat.le_succ_of_le h),
        List.take_append_of_le_length (h₁.symm ▸ h), ← List.map_take, comp, List.take_take,
        min_eq_left h]
      exact he
    · have hl : (markedWord w (some j)).length = w.length+1 := by
        rw [markedWord, List.length_append, h₂, List.length_map, List.length_drop]
        omega
      rw [hl] at hn'
      obtain ⟨i, hi, he⟩ := ho (n-1) (by omega) (by omega)
      refine ⟨i, hi, ?_⟩
      rw [markedWord, List.take_append, List.take_of_length_le (h₂.trans_le (by omega)),
        h₂, ← List.map_take, List.count_append, List.count_append, comp, comp]
      have ha : n-1 = j + (n-(j+1)) := by omega
      rw [ha, List.take_add, List.count_append] at he
      simpa using he

/-- The photons that occur exactly once among the first `n` vertices. -/
def opened (u : PlacedWord) (n : ℕ) : Finset ↥u.w.toFinset :=
  Finset.univ.filter fun l => (u.sites.take n).count (some l.val) = 1

/-- The sum of the real loop momenta of the open photons. -/
def openMomentum (u : PlacedWord) (n : ℕ) (x : Reference.PhotonMomenta u.w) : Momentum :=
  ∑ l ∈ opened u n, x l

/-- Over each line between two vertices there are between one and four open photons. -/
private theorem opened_card_bounds {q : Projection} {u : PlacedWord} (hu : u.IsFor q) {i : ℕ}
    (hi : i+1 < u.sites.length) :
    (1 : ℝ) ≤ (opened u (i+1)).card ∧ ((opened u (i+1)).card : ℝ) ≤ 4 := by
  obtain ⟨l, hl, h⟩ := mark_open hu.1 hu.2.1 (Nat.succ_pos i) hi
  have hne : (opened u (i+1)).Nonempty :=
    ⟨⟨l, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hle : (opened u (i+1)).card ≤ 4 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ _)
  exact ⟨by exact_mod_cast Finset.card_pos.mpr hne, by exact_mod_cast hle⟩

/-- The contour momentum subtracts a shifted summand for each open photon. -/
private theorem mom_eq (u : PlacedWord) (z b : ℝ) (x : Reference.PhotonMomenta u.w) (i : ℕ) :
    lineMomentum u z (shiftedMomenta u.w b x) i =
      (Pi.single (0 : Fin 4) (z : ℂ) : Reference.ComplexMomentum) - ∑ l ∈ opened u (i+1),
          shiftedBy b (x l) := by
  rw [lineMomentum, opened, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun (l : ↥u.w.toFinset) _ => by
    simp only [shiftedMomenta, dite_eq_left l.property, Subtype.coe_eta]

/-- The temporal momentum has a real contour offset and an imaginary loop sum. -/
theorem mom_zero (u : PlacedWord) (z b : ℝ) (x : Reference.PhotonMomenta u.w) (i : ℕ) :
    lineMomentum u z (shiftedMomenta u.w b x) i 0 =
      ((z - (opened u (i+1)).card * b : ℝ) : ℂ) -
        Complex.I * (openMomentum u (i+1) x 0 : ℂ) := by
  rw [mom_eq, openMomentum]
  simp only [Pi.sub_apply, Pi.single_eq_same, Finset.sum_apply, shiftedBy, ite_true]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- The spatial momentum is the negative of the real loop sum in that direction. -/
theorem mom_succ (u : PlacedWord) (z b : ℝ) (x : Reference.PhotonMomenta u.w) (i : ℕ) (j : Fin 3) :
    lineMomentum u z (shiftedMomenta u.w b x) i j.succ = -(openMomentum u (i+1) x j.succ : ℂ) := by
  rw [mom_eq, openMomentum]
  simp [Finset.sum_apply, shiftedBy, Pi.single_eq_of_ne, Fin.succ_ne_zero, Complex.ofReal_sum]

/-- The Minkowski square: minus the square of the energy plus the squares of the space components.
-/
private theorem dot_self_aux (p : Reference.ComplexMomentum) : dotV p p = -p 0 ^ 2 + ∑ j : Fin 3,
    p j.succ ^ 2 := by
  simp only [dotV, Fin.sum_univ_four, Minkowski.metric, Fin.sum_univ_three]
  simp
  ring

/-- The real denominator is the contour offset plus the squared real loop components. -/
theorem denominator_real (u : PlacedWord) (z b : ℝ) (x : Reference.PhotonMomenta u.w) (i : ℕ) :
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    (dotV p p + 1).re = 1 - (z - (opened u (i+1)).card * b)^2 +
      ∑ μ : Fin 4, openMomentum u (i+1) x μ ^ 2 := by
  dsimp only
  rw [dot_self_aux,
    Fin.sum_univ_succ (f := fun μ : Fin 4 => openMomentum u (i+1) x μ ^ 2)]
  simp [mom_zero, mom_succ, sq, Complex.re_sum, Complex.mul_re, Complex.mul_im]
  ring

/-- The real time component is between zero and `1 - b/2` throughout the energy window. -/
private theorem temporal_bounds {q : Projection} {u : PlacedWord} (hu : u.IsFor q) {z b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2) {i : ℕ}
    (hi : i+1 < u.sites.length) :
    0 ≤ z - (opened u (i+1)).card * b ∧ z - (opened u (i+1)).card * b ≤ 1 - b/2 := by
  obtain ⟨h₁, h₄⟩ := opened_card_bounds hu hi
  obtain ⟨hz₁, hz₂⟩ := abs_lt.mp hz
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₄ hb.le]
  · linarith [mul_le_mul_of_nonneg_right h₁ hb.le]

/-- **No electron denominator vanishes on the contour**: its real part is at least half the shift.
-/
theorem half_shift_le_re_denominator : HalfShiftLeReDenominator := by
  intro q u hu b z hb hb' hz x i hi
  obtain ⟨hr₀, hr₁⟩ := temporal_bounds hu hb hb' hz hi
  have hr : z - (opened u (i+1)).card * b ≤ 1 := by linarith
  dsimp only
  rw [denominator_real]
  have hs : 0 ≤ ∑ μ : Fin 4, openMomentum u (i+1) x μ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr)]

/-- In the marked word each photon still occurs twice. -/
theorem marked_count {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (l : ↥u.w.toFinset) :
    u.sites.count (some l.val) = 2 := by
  have hc := hu.1.2.2.1 l.val l.property
  have comp (w : List Photon) : (w.map some).count (some l.val) = w.count l.val :=
    List.count_map_of_injective w some (Option.some_injective _) l.val
  cases hp : u.p with
  | none => simpa [PlacedWord.sites, hp, markedWord, comp] using hc
  | some j =>
    have hs : (u.w.take j).count l.val + (u.w.drop j).count l.val = 2 := by
      rwa [← List.count_append, List.take_append_drop]
    rw [PlacedWord.sites, hp, markedWord, List.count_append, List.count_append, comp, comp]
    simpa using hs

/-- The first occurrence of a photon adds its momentum to the open sum, and a line follows. -/
private theorem first_occurrence {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (l :
    ↥u.w.toFinset)
    (x : Reference.PhotonMomenta u.w) :
    ∃ k, k+1 < u.sites.length ∧ openMomentum u (k+1) x = openMomentum u k x + x l := by
  have hcount := marked_count hu l
  have hmem : some l.val ∈ u.sites := List.count_pos_iff.mp (by omega)
  let k := u.sites.idxOf (some l.val)
  have hk : k < u.sites.length := List.idxOf_lt_length_iff.mpr hmem
  have hbefore : (u.sites.take k).count (some l.val) = 0 :=
    List.count_eq_zero.mpr fun hm => (Nat.lt_irrefl k) ((List.mem_take_iff_idxOf_lt hmem).mp hm)
  have htake : u.sites.take (k+1) = u.sites.take k ++ [some l.val] := by
    rw [List.take_succ_eq_append_getElem hk, List.getElem_idxOf hk]
  have hafter : (u.sites.take (k+1)).count (some l.val) = 1 := by
    simp [htake, List.count_append, hbefore]
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    rw [List.take_of_length_le h, hcount] at hafter
    omega
  · simp only [openMomentum, opened, Finset.sum_filter]
    have hstep (j : ↥u.w.toFinset) :
        (if (u.sites.take (k+1)).count (some j.val) = 1 then x j else 0) =
          (if (u.sites.take k).count (some j.val) = 1 then x j else 0) +
            (if j = l then x l else 0) := by
      by_cases hj : j = l
      · subst j
        simp [hbefore, hafter]
      · have hval : l.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [htake, List.count_append, hj, hval]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For each photon there is a line on which the open momentum is at least half of the photon
momentum. -/
private theorem large_gap_for_tag {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (l :
    ↥u.w.toFinset)
    (x : Reference.PhotonMomenta u.w) :
    ∃ i, i+1 < u.sites.length ∧ ‖x l‖ ≤ 2 * ‖openMomentum u (i+1) x‖ := by
  obtain ⟨k, hk, hstep⟩ := first_occurrence hu l x
  have hx : openMomentum u (k+1) x - openMomentum u k x = x l := by rw [hstep]; abel
  have htriangle : ‖x l‖ ≤ ‖openMomentum u (k+1) x‖ + ‖openMomentum u k x‖ :=
    hx ▸ norm_sub_le _ _
  by_cases hk₀ : k = 0
  · have hzero : openMomentum u k x = 0 := by simp [hk₀, openMomentum, opened]
    rw [hzero, norm_zero, add_zero] at htriangle
    exact ⟨k, hk, by linarith [norm_nonneg (openMomentum u (k+1) x)]⟩
  · by_cases h : ‖openMomentum u k x‖ ≤ ‖openMomentum u (k+1) x‖
    · exact ⟨k, hk, by linarith⟩
    · have heq : k-1+1 = k := by omega
      exact ⟨k-1, by omega, by rw [heq]; linarith⟩

/-- On some line the open momentum is at least half the norm of all loop momenta. -/
private theorem large_gap {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (x :
    Reference.PhotonMomenta u.w) :
    ∃ i, i+1 < u.sites.length ∧ ‖x‖ ≤ 2 * ‖openMomentum u (i+1) x‖ := by
  obtain ⟨l₀, hl₀⟩ := hu.1.1
  have hne : (Finset.univ : Finset ↥u.w.toFinset).Nonempty :=
    ⟨⟨l₀, hl₀⟩, Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun l => ‖x l‖) hne
  have hn : ‖x‖ ≤ ‖x l‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hl j (Finset.mem_univ j)
  obtain ⟨i, hi, h⟩ := large_gap_for_tag hu l x
  exact ⟨i, hi, hn.trans h⟩

/-- The squared sup norm is bounded by the sum of the squared components. -/
theorem momentum_norm_sq_le (s : Momentum) : ‖s‖ ^ 2 ≤ ∑ j : Fin 4, s j ^ 2 := by
  have hsum : 0 ≤ ∑ j : Fin 4, s j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖s‖ ≤ Real.sqrt (∑ j : Fin 4, s j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  simpa only [Real.sq_sqrt hsum] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The denominator of a line at zero loop momenta and the squares of the components give a
quadratic lower bound. -/
private theorem denominator_lower (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    (b/4) * (1 + ‖openMomentum u (i+1) x‖)^2 ≤ ‖dotV p p + 1‖ := by
  have hzero := hgap q u hu b z hb hb' hz (0 : Reference.PhotonMomenta u.w) i hi
  dsimp only at hzero ⊢
  rw [denominator_real] at hzero
  have hoff : b/2 ≤ 1 - (z - (opened u (i+1)).card * b)^2 := by
    simpa [openMomentum] using hzero
  let s := openMomentum u (i+1) x
  have hscalar : (b/2) * ‖s‖^2 ≤ ‖s‖^2 := by
    simpa using mul_le_mul_of_nonneg_right (show b/2 ≤ 1 by linarith) (sq_nonneg ‖s‖)
  calc
    (b/4) * (1 + ‖s‖)^2 ≤ b/2 + ‖s‖^2 := by
      nlinarith only [hscalar, mul_nonneg (by positivity : 0 ≤ b/4) (sq_nonneg (‖s‖ - 1))]
    _ ≤ (dotV (lineMomentum u z (shiftedMomenta u.w b x) i) (lineMomentum u z (shiftedMomenta u.w b
        x) i) + 1).re := by
      rw [denominator_real]
      exact add_le_add hoff (momentum_norm_sq_le s)
    _ ≤ _ := Complex.re_le_norm _

/-- Each component of the contour momentum grows at most linearly in the open sum. -/
private theorem mom_norm_le {q : Projection} {u : PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    ‖lineMomentum u z (shiftedMomenta u.w b x) i‖ ≤ 1 + ‖openMomentum u (i+1) x‖ := by
  obtain ⟨hr₀, hr₁⟩ := temporal_bounds hu hb hb' hz hi
  let s := openMomentum u (i+1) x
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + ‖s‖)).mpr ?_
  refine Fin.cases ?_ fun j => ?_
  · rw [mom_zero]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg hr₀]
    exact add_le_add (by linarith) (norm_le_pi_norm s 0)
  · rw [mom_succ, norm_neg, Complex.norm_real]
    exact (norm_le_pi_norm s j.succ).trans (by linarith)

/-- The sum of the operator norms of the value and transfer derivative. -/
private def dualNorm (A : SeCtDual) : ℝ := ‖A.fst‖ + ‖A.snd‖

/-- The dual norm is nonnegative. -/
private theorem dualNorm_nonneg (A : SeCtDual) : 0 ≤ dualNorm A :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The product rule for the derivative makes the dual norm submultiplicative. -/
private theorem dualNorm_mul (A B : SeCtDual) : dualNorm (A * B) ≤ dualNorm A * dualNorm B := by
  simp only [dualNorm, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  calc
    _ ≤ ‖A.fst‖ * ‖B.fst‖ + (‖A.fst‖ * ‖B.snd‖ + ‖A.snd‖ * ‖B.fst‖) :=
      add_le_add (norm_mul_le _ _) ((norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
    _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg A.snd) (norm_nonneg B.snd)]

/-- The dual norm of a power is bounded by the power of the dual norm. -/
private theorem dualNorm_pow (A : SeCtDual) (n : ℕ) : dualNorm (A ^ n) ≤ dualNorm A ^ n := by
  induction n with
  | zero => simp [dualNorm]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (dualNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (dualNorm_nonneg _))

/-- One uniform bound for the gamma matrices. -/
def gammaBound : ℝ := 1 + ∑ μ : Fin 4, ‖gamma μ‖

/-- The gamma bound is at least one. -/
theorem one_le_gammaBound : 1 ≤ gammaBound := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Each gamma matrix is bounded by the same constant. -/
theorem norm_gamma_le (μ : Fin 4) : ‖gamma μ‖ ≤ gammaBound := by
  exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ μ)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- A diagonal metric coefficient in the slash is a signed momentum component. -/
private theorem metric_sum_norm (p : Reference.ComplexMomentum) (μ : Fin 4) :
    ‖∑ ν : Fin 4, (Minkowski.metric μ ν : ℂ) * p ν‖ ≤ ‖p‖ := by
  rw [Finset.sum_eq_single μ]
  · by_cases h : μ = 0 <;> simpa [Minkowski.metric, h] using norm_le_pi_norm p μ
  · intro ν _ h
    simp [Minkowski.metric, Ne.symm h]
  · simp

/-- The unit-mass numerator grows at most linearly in the contour momentum. -/
theorem norm_unitNumerator_le (p : Reference.ComplexMomentum) :
    ‖sdUnitNumerator p‖ ≤ gammaBound * (1 + ‖p‖) := by
  have hslash : ‖slashV p‖ ≤ ‖p‖ * (∑ μ : Fin 4, ‖gamma μ‖) := by
    rw [slashV, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (metric_sum_norm p μ) (norm_nonneg _)
  have hnum : ‖sdUnitNumerator p‖ ≤ 1 + ‖slashV p‖ := by
    simpa [sdUnitNumerator] using norm_sub_le (1 : SeSpinMatrix) (slashV p)
  unfold gammaBound
  nlinarith only [hnum, hslash, norm_nonneg p, Finset.sum_nonneg (s := Finset.univ)
    (f := fun μ : Fin 4 => ‖gamma μ‖) (fun _ _ => norm_nonneg _)]

/-- The zero-transfer propagator has inverse-linear decay in the open loop sum. -/
private theorem norm_propagator_le (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    ‖(dotV p p + 1)⁻¹ • sdUnitNumerator p‖ ≤ (8 * gammaBound / b) / (1 +
        ‖openMomentum u (i+1) x‖) := by
  let p := lineMomentum u z (shiftedMomenta u.w b x) i
  let t := 1 + ‖openMomentum u (i+1) x‖
  have ht : 0 < t := by dsimp [t]; positivity
  have hD := denominator_lower hgap hu hb hb' hz x hi
  have hnum : ‖sdUnitNumerator p‖ ≤ (2 * gammaBound) * t := by
    refine (norm_unitNumerator_le p).trans ?_
    have h := mul_le_mul_of_nonneg_left (mom_norm_le hu hb hb' hz x hi)
      (zero_le_one.trans one_le_gammaBound)
    change gammaBound * ‖p‖ ≤ gammaBound * t at h
    have ht' : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
    calc
      gammaBound * (1 + ‖p‖) ≤ gammaBound * t + gammaBound * t := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left ht' (zero_le_one.trans one_le_gammaBound)) h
      _ = _ := by ring
  change ‖(dotV p p + 1)⁻¹ • sdUnitNumerator p‖ ≤ (8 * gammaBound / b) / t
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  calc
    _ ≤ (2 * gammaBound * t) / ((b/4) * t^2) := by
      have hbase : 0 < (b/4) * t^2 := by positivity
      have hden : 0 < ‖dotV p p + 1‖ := hbase.trans_le hD
      exact (div_le_div_of_nonneg_right hnum hden.le).trans
        (div_le_div_of_nonneg_left (by positivity [zero_le_one.trans one_le_gammaBound]) hbase hD)
    _ = _ := by field_simp; ring

/-- The transfer coefficient has norm at most one on every line. -/
private theorem eta_norm_le (u : PlacedWord) (i : ℕ) : ‖transferCoeff u i‖ ≤ 1 := by
  unfold transferCoeff
  split
  · simp
  · split <;> norm_num [norm_div]

/-- The dual propagator has the same inverse-linear bound as its value component. -/
private theorem dual_propagator_bound (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z, |z - 1| < b/2 → ∀ (x : Reference.PhotonMomenta u.w) i,
      i+1 < u.sites.length → ∀ j : Fin 3,
      dualNorm (-seCtProp (transferCoeff u i) (lineMomentum u z (shiftedMomenta u.w b x) i) j) ≤
        K / (1 + ‖openMomentum u (i+1) x‖) := by
  let L := 8 * gammaBound / b
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans one_le_gammaBound))
      hb.le
  have hg : 0 ≤ gammaBound := zero_le_one.trans one_le_gammaBound
  refine ⟨1 + L + L * gammaBound * L, by nlinarith [mul_nonneg (mul_nonneg hL hg) hL], ?_⟩
  intro z hz x i hi j
  let p := lineMomentum u z (shiftedMomenta u.w b x) i
  let A := (dotV p p + 1)⁻¹ • sdUnitNumerator p
  let t := 1 + ‖openMomentum u (i+1) x‖
  have ht : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hA : ‖A‖ ≤ L / t := norm_propagator_le hgap hu hb hb' hz x hi
  have hA' : ‖A‖ ≤ L := hA.trans (div_le_self hL ht)
  have hm : ‖A * gamma j.succ * A‖ ≤ (L * gammaBound) * (L / t) := by
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hA' (norm_gamma_le _) (norm_nonneg _) hL)) hA (norm_nonneg _)
      (mul_nonneg hL hg)
  change ‖-A‖ + ‖-(-(transferCoeff u i • (A * gamma j.succ * A)))‖ ≤
    (1 + L + L * gammaBound * L) / t
  rw [norm_neg, neg_neg, norm_smul (transferCoeff u i)]
  calc
    ‖A‖ + ‖transferCoeff u i‖ * ‖A * gamma j.succ * A‖ ≤ L / t + (L * gammaBound) * (L / t) :=
      add_le_add hA ((mul_le_of_le_one_left (norm_nonneg _) (eta_norm_le _ _)).trans hm)
    _ = (L + L * gammaBound * L) / t := by ring
    _ ≤ (1 + L + L * gammaBound * L) / t :=
      div_le_div_of_nonneg_right (by linarith) ht₀.le

/-- A positive integer power of a bounded propagator retains at least one decaying factor. -/
private theorem dualNorm_pow_decay {K t : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t)
    {A : SeCtDual} (hA : dualNorm A ≤ K/t) {n : ℕ} (hn : n ≤ 4) :
    dualNorm (A^(n+1)) ≤ K^5/t := by
  have hA' : dualNorm A ≤ K := hA.trans (div_le_self (zero_le_one.trans hK) ht)
  rw [pow_succ']
  calc
    _ ≤ dualNorm A * dualNorm (A^n) := dualNorm_mul _ _
    _ ≤ (K/t) * K^n :=
      mul_le_mul hA ((dualNorm_pow A n).trans (pow_le_pow_left₀ (dualNorm_nonneg _) hA' n))
        (dualNorm_nonneg _) (div_nonneg (zero_le_one.trans hK) (zero_le_one.trans ht))
    _ = K^(n+1) / t := by rw [pow_succ']; ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (zero_le_one.trans ht)

/-- Triangle inequality for a finite contraction of dual matrices. -/
private theorem dualNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → SeCtDual) :
    dualNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualNorm (f i) := by
  simpa only [dualNorm, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
    using add_le_add (norm_sum_le s fun i => (f i).fst) (norm_sum_le s fun i => (f i).snd)

/-- Multiplicative bound for an ordered product of dual matrices. -/
private theorem dualNorm_list_prod (xs : List SeCtDual) :
    dualNorm xs.prod ≤ (xs.map dualNorm).prod := by
  induction xs with
  | nil => simp [dualNorm]
  | cons A xs ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (dualNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (dualNorm_nonneg A))

/-- The scale of a vertex: one for the last vertex, and the scale of the following line for all
others. -/
def gapScale (u : PlacedWord) (x : Reference.PhotonMomenta u.w) (i : Fin u.sites.length) : ℝ :=
  if i.val+1 = u.sites.length then 1 else 1 + ‖openMomentum u (i+1) x‖

/-- All scales are at least one. -/
private theorem gapScale_ge_one (u : PlacedWord) (x : Reference.PhotonMomenta u.w) (i :
    Fin u.sites.length) :
    1 ≤ gapScale u x i := by
  unfold gapScale
  split
  · rfl
  · exact le_add_of_nonneg_right (norm_nonneg _)

/-- The product of the scales is at least half the scale of all loop momenta. -/
theorem size_le_gap_prod {q : Projection} {u : PlacedWord} (hu : u.IsFor q) (x :
    Reference.PhotonMomenta u.w) :
    momentumSize u.w x ≤ 2 * ∏ i, gapScale u x i := by
  obtain ⟨i, hi, hx⟩ := large_gap hu x
  let j : Fin u.sites.length := ⟨i, by omega⟩
  have hj : 1 + ‖openMomentum u (i+1) x‖ ≤ ∏ i, gapScale u x i := by
    have h := Finset.le_prod_max_one (Finset.mem_univ j) (gapScale u x)
    simp_rw [max_eq_left (gapScale_ge_one u x _)] at h
    simpa only [gapScale, j, ite_eq_right hi.ne] using h
  unfold momentumSize
  linarith

/-- Each site is bounded by a uniform constant divided by its line scale. -/
private theorem site_bound (u : PlacedWord) (a : u.Insertions) (z b : ℝ) (x :
    Reference.PhotonMomenta u.w)
    (j : Fin 3) {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ i, i+1 < u.sites.length →
      dualNorm (-seCtProp (transferCoeff u i) (lineMomentum u z (shiftedMomenta u.w b x) i) j) ≤
        K / (1 + ‖openMomentum u (i+1) x‖))
    (i : Fin u.sites.length) (μ : Fin 4) :
    let G : SeCtDual := TrivSqZeroExt.inl (gamma μ)
    dualNorm (if i.val+1 = u.sites.length then G else
      bareLine u a i (lineMomentum u z (shiftedMomenta u.w b x) i) (transferCoeff u i) j * G) ≤
      K^5 * gammaBound / gapScale u x i := by
  let G : SeCtDual := TrivSqZeroExt.inl (gamma μ)
  have hG : dualNorm G ≤ gammaBound := by simpa [G, dualNorm] using norm_gamma_le μ
  change dualNorm (if i.val+1 = u.sites.length then G else
    bareLine u a i (lineMomentum u z (shiftedMomenta u.w b x) i) (transferCoeff u i) j * G) ≤
      K^5 * gammaBound / gapScale u x i
  by_cases hi : i.val+1 = u.sites.length
  · simp only [ite_eq_left hi, gapScale, div_one]
    have hpow : 1 ≤ K^5 := by simpa using pow_le_pow_left₀ zero_le_one hK 5
    exact hG.trans (le_mul_of_one_le_left (zero_le_one.trans one_le_gammaBound) hpow)
  · have hi' : i.val+1 < u.sites.length := by have := i.isLt; omega
    simp only [gapScale, ite_eq_right hi, bareLine, dite_eq_left i.isLt, Fin.eta]
    have hn : (a i).val ≤ 4 := by have := (a i).isLt; omega
    have ht : 1 ≤ 1 + ‖openMomentum u (i+1) x‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine (dualNorm_mul _ _).trans ?_
    calc
      _ ≤ (K^5 / (1 + ‖openMomentum u (i+1) x‖)) * gammaBound :=
        mul_le_mul (dualNorm_pow_decay hK ht (h i hi') hn) hG (dualNorm_nonneg G)
          (div_nonneg (pow_nonneg (zero_le_one.trans hK) _) (zero_le_one.trans ht))
      _ = _ := by ring

/-- The bounds on the individual sites multiply along the ordered line. -/
private theorem ordered_line_bound {n : ℕ} (S : Fin n → SeCtDual) (ρ : Fin n → ℝ)
    (B : ℝ) (h : ∀ i, dualNorm (S i) ≤ B / ρ i) :
    dualNorm (List.ofFn S).reverse.prod ≤ B^n / ∏ i, ρ i := by
  refine (dualNorm_list_prod _).trans ?_
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
  calc
    _ ≤ ∏ i, B / ρ i := Finset.prod_le_prod₀ (fun _ _ => dualNorm_nonneg _) fun i _ => h i
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A contraction with unit-norm weights multiplies the bound by the number of terms. -/
private theorem contraction_bound {ι : Type} [Fintype ι] (S : ι → SeCtDual)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (B : ℝ) (h : ∀ i, dualNorm (S i) ≤ B) :
    dualNorm (∑ i, c i • S i) ≤ (Fintype.card ι : ℝ) * B := by
  have hs (i : ι) : dualNorm (c i • S i) = dualNorm (S i) := by
    simp only [dualNorm, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
      norm_smul, hc i, one_mul]
  calc
    _ ≤ ∑ i, dualNorm (c i • S i) := dualNorm_sum_le _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (hs i).trans_le (h i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The product along the line and the contraction with the metric keep the product of the decays of
the lines. -/
private theorem matrix_bound (u : PlacedWord) (a : u.Insertions) (z b : ℝ) (x :
    Reference.PhotonMomenta u.w)
    (j : Fin 3) (μ : Fin 4) {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ i, i+1 < u.sites.length →
      dualNorm (-seCtProp (transferCoeff u i) (lineMomentum u z (shiftedMomenta u.w b x) i) j) ≤
        K / (1 + ‖openMomentum u (i+1) x‖)) :
    dualNorm (lineMatrix u z (shiftedMomenta u.w b x) 1 (bareLine u a) j μ) ≤
      (Fintype.card (↥u.photons → Fin 4) : ℝ) * (K^5 * gammaBound)^u.sites.length /
        (∏ i, gapScale u x i) := by
  let B := K^5 * gammaBound
  let D := ∏ i, gapScale u x i
  let label (r : ↥u.photons → Fin 4) (i : Fin u.sites.length) : Fin 4 :=
    match u.sites.get i with
    | none => μ
    | some l => if hl : l ∈ u.photons then r ⟨l, hl⟩ else μ
  let site (r : ↥u.photons → Fin 4) (i : Fin u.sites.length) : SeCtDual :=
    let G : SeCtDual := TrivSqZeroExt.inl (gamma (label r i))
    if i.val+1 = u.sites.length then G else
      bareLine u a i (lineMomentum u z (shiftedMomenta u.w b x) i) (transferCoeff u i) j * G
  have hsign (ν : Fin 4) : ‖sdTraceMetricSign ν‖ = 1 := by
    unfold sdTraceMetricSign
    split <;> simp
  have hweight (r : ↥u.photons → Fin 4) : ‖∏ l, sdTraceMetricSign (r l)‖ = 1 := by
    simp only [norm_prod, hsign, Finset.prod_const_one]
  have hline (r : ↥u.photons → Fin 4) : dualNorm (List.ofFn (site r)).reverse.prod ≤
      B^u.sites.length / D :=
    ordered_line_bound (site r) (gapScale u x) B fun i =>
      site_bound u a z b x j hK h i (label r i)
  unfold lineMatrix
  simp only [Pi.one_apply, one_smul]
  change dualNorm (∑ r : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (r l)) •
    (List.ofFn (site r)).reverse.prod) ≤ (Fintype.card (↥u.photons → Fin 4) :
        ℝ) * B^u.sites.length / D
  rw [mul_div_assoc]
  exact contraction_bound (fun r => (List.ofFn (site r)).reverse.prod) _ hweight _ hline

/-- The input to the projection consists of the value and derivative matrices. -/
private abbrev ProjectionInput := Fin 3 → Fin 4 → SeSpinMatrix × SeSpinMatrix

/-- Both projections are complex-linear in the value and derivative matrices. -/
private def projectLinear (q : Projection) : ProjectionInput →ₗ[ℂ] ℂ where
  toFun f := projection q fun b μ => ((f b μ).1, (f b μ).2)
  map_add' f g := by
    by_cases h : q = Projection.pauli
    · simp only [projection, ite_eq_left h, seCovPauliValue, Pi.add_apply, Prod.fst_add,
        Prod.snd_add, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, mul_add, Matrix.trace_add,
        Finset.sum_add_distrib]
      ring
    · simp only [projection, ite_eq_right h, Pi.add_apply, Prod.fst_add, TrivSqZeroExt.fst_mk,
        mul_add, Matrix.trace_add, add_div]
  map_smul' r f := by
    by_cases h : q = Projection.pauli
    · simp only [projection, ite_eq_left h, seCovPauliValue, Pi.smul_apply, Prod.smul_fst,
        Prod.smul_snd, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
        Matrix.trace_smul, mul_smul_comm, ← smul_add, ← Finset.smul_sum, ← smul_sub,
        smul_div_assoc, RingHom.id_apply]
    · simp only [projection, ite_eq_right h, Pi.smul_apply, Prod.smul_fst, TrivSqZeroExt.fst_mk,
        Matrix.mul_smul, Matrix.trace_smul, smul_div_assoc, RingHom.id_apply]

/-- The projection is bounded because its linear domain is finite-dimensional. -/
private theorem projection_bound (q : Projection) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Fin 3 → Fin 4 → SeCtDual) (R : ℝ),
      (∀ j μ, dualNorm (f j μ) ≤ R) → ‖projection q f‖ ≤ C * R := by
  let L : ProjectionInput →L[ℂ] ℂ := (projectLinear q).toContinuousLinearMap
  obtain ⟨C, hC, hL⟩ := ContinuousLinearMap.bound L
  refine ⟨C, hC, ?_⟩
  intro f R hf
  have hR : 0 ≤ R := (dualNorm_nonneg (f 0 0)).trans (hf 0 0)
  let g : ProjectionInput := fun j μ => ((f j μ).fst, (f j μ).snd)
  have hg : ‖g‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => (pi_norm_le_iff_of_nonneg hR).mpr fun μ => ?_
    exact norm_prod_le_iff.mpr
      ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hf j μ),
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hf j μ)⟩
  have heq : L g = projection q f := rfl
  rw [← heq]
  exact (hL g).trans (mul_le_mul_of_nonneg_left hg hC.le)

/-- Decay of the electron line: it is bounded by a constant over the size of the largest momentum;
from the statements it depends on. -/
theorem norm_spinFactor_le_of : HalfShiftLeReDenominator → NormSpinFactorLe := by
  intro hgap P hP q u hu a _ha
  obtain ⟨hb, hb', _⟩ := contourShift_bounds P hP
  obtain ⟨K, hK, hprop⟩ := dual_propagator_bound hgap hu hb hb'
  obtain ⟨C, hC, hproj⟩ := projection_bound q
  let N := (Fintype.card (↥u.photons → Fin 4) : ℝ) * (K^5 * gammaBound)^u.sites.length
  have hgb : 0 ≤ gammaBound := zero_le_one.trans one_le_gammaBound
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨2*C*N + 1, by positivity, ?_⟩
  intro z hz x
  have hsize : 0 < momentumSize u.w x := by unfold momentumSize; positivity
  have hD : momentumSize u.w x / 2 ≤ ∏ i, gapScale u x i := by linarith [size_le_gap_prod hu x]
  let f := lineMatrix u z (shiftedMomenta u.w (contourShift P) x) 1 (bareLine u a)
  have h (j : Fin 3) (μ : Fin 4) : dualNorm (f j μ) ≤ 2*N / momentumSize u.w x := by
    calc
      _ ≤ N / ∏ i, gapScale u x i :=
        matrix_bound u a z (contourShift P) x j μ hK fun i hi => hprop z hz.1 x i hi j
      _ ≤ N / (momentumSize u.w x / 2) := div_le_div_of_nonneg_left hN (by positivity) hD
      _ = _ := by ring
  calc
    ‖spinFactor q u a z (contourShift P) x‖ ≤ C * (2*N / momentumSize u.w x) := hproj f _ h
    _ = 2*C*N / momentumSize u.w x := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hsize.le

end

end QED.FourLoop.GroupV.Link
