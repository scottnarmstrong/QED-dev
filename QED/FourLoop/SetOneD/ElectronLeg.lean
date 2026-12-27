/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronSchwinger
public import QED.FourLoop.SetOneD.ShiftWard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops at an arbitrary real external momentum

`loop_integrable`: at fixed positive photon parameters the integrand of every loop of
`EuclideanForm` is integrable at every real external momentum. For loops with photons this holds for
each word and each flavour (`word_integrable`); without photons it is proved only for the sum over
the flavours. `leg_vanishes`: the component along
the external momentum is zero if this momentum is not zero.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n r : ℕ} {M : ℝ} {X : Params}

/-! ### Lines at a real external momentum -/

theorem pole_move (M : ℝ) (v : Vec) (κ : ℝ) : poleZ M v κ = poleZ M (v + legVec κ) 0 := by
  rw [poleZ, poleZ, den_moved, den_moved]
  simp [legVec]

theorem lineOf_real_le (hM : 1 ≤ M) (κ : ℝ) (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    ‖lineOf M x κ q l‖ ≤ lineBound M * (1 + ‖legVec κ‖) * decay (x + carried q l) := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by norm_num
  have hB := lineBound_nonneg hM
  have hd := decay_pos (x + carried q l)
  unfold lineOf
  split_ifs
  · refine (line_le hM h0 _).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    exact le_mul_of_one_le_right hB (by linarith [norm_nonneg (legVec κ)])
  · rw [line_move, mul_assoc]
    exact (line_le hM h0 _).trans (mul_le_mul_of_nonneg_left (decay_add_le _ _) hB)

theorem lineOf_real_cont (hM : 1 ≤ M) (κ : ℝ) (l : List (Letter n)) :
    Continuous fun p : Vec × (Fin n → Vec) => lineOf M p.1 κ p.2 l := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by norm_num
  have hc : Continuous fun p : Vec × (Fin n → Vec) => p.1 + carried p.2 l :=
    continuous_fst.add ((carried_cont l).comp continuous_snd)
  unfold lineOf
  split_ifs
  · exact (line_cont hM h0).comp hc
  · simp only [line_move]
    exact (line_cont hM h0).comp (hc.add continuous_const)

theorem loopZ_real_cont (hX : Regulated X) (a : Fin 4) (κ : ℝ) :
    Continuous fun p : Vec × (Fin n → Vec) => loopZ a X n r κ p := by
  unfold loopZ
  exact continuous_finsetSum _ fun f _ => continuous_const.mul (continuous_finsetSum _ fun l _ =>
    trace_cont_of a l fun _ => lineOf_real_cont (relMass_ge hX f) κ _)

/-! ### Absolute convergence -/

/-- **Absolute convergence of a single word with photons**, at electron mass `M`. -/
theorem word_integrable (hM : 1 ≤ M) (a : Fin 4) {l : List (Letter n)} (ho : ∀ i, Opens l i)
    (hl : 4 < ((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8)) (hn : (n : ℝ) ≤ 8) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (κ : ℝ) : Integrable fun p : Vec × (Fin n → Vec) =>
      ((Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) : ℝ) : ℂ) *
        wordTraceAt a M p.1 ![0, κ, 0, 0] p.2 l := by
  choose C hC hp using fun i => Electron.photon_le (ht i)
  set B : ℝ := 4 ^ n * (4 * ((1 + ChainProof.RepsIntBB.gammaBound) *
    (lineBound M * (1 + ‖legVec κ‖))) ^ (l.length + 1)) with hB
  simp only [← traceZ_real]
  refine ((majorant ho hl hn).const_mul ((∏ i, C i) * B)).mono' ?_ (ae_of_all _ fun p => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) ?_)
    exact trace_cont_of a l fun _ => lineOf_real_cont hM κ _
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have hE : Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) ≤
        (∏ i, C i) * ∏ i, decay (p.2 i) ^ 4 := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => hp i _
    have hZ : ‖traceZ a M p.1 κ p.2 l‖ ≤ B * wordDecay p.1 p.2 l := trace_le_of a
      (mul_nonneg (lineBound_nonneg hM) (by positivity)) p.1 p.2 (lineOf_real_le hM κ p.1 p.2) l
    refine (mul_le_mul hE hZ (norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun i _ => hC i)
      (Finset.prod_nonneg fun i _ => pow_nonneg (decay_pos _).le 4))).trans (le_of_eq ?_)
    ring

theorem loopIntegrand_words (a : Fin 4) (X : Params) (t : Fin n → ℝ) (κ : ℝ) :
    loopIntegrandAt a X n r t κ = fun p => ∑ f, ((flavors X).coeff f : ℂ) *
      (-(relMass X f : ℂ)) ^ r * ∑ l ∈ loopWords n r,
        ((Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) : ℝ) : ℂ) *
          wordTraceAt a (relMass X f) p.1 ![0, κ, 0, 0] p.2 l := by
  funext p
  simp only [loopIntegrandAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun l _ => by ring

/-- The loops with photons converge absolutely. -/
theorem photon_integrable (hX : Regulated X) (a : Fin 4)
    (h : ∀ l ∈ loopWords n r, (∀ i, Opens l i) ∧
      4 < ((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8)) (hn : (n : ℝ) ≤ 8) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (κ : ℝ) : Integrable (loopIntegrandAt a X n r t κ) := by
  rw [loopIntegrand_words]
  exact integrable_finsetSum _ fun f _ => (integrable_finsetSum _ fun l hl =>
    word_integrable (relMass_ge hX f) a (h l hl).1 (h l hl).2 hn ht κ).const_mul _

/-- The loops without photons converge absolutely after the sum over the flavours. -/
theorem no_photon_integrable (hX : Regulated X) (a : Fin 4) (hr : r = 1 ∨ r = 2) (t : Fin 0 → ℝ)
    (κ : ℝ) : Integrable (loopIntegrandAt a X 0 r t κ) := by
  have hS {M : ℝ} (hM : 1 ≤ M) : Near 1 (fun x (_ : ℂ) => lineZ M (x + legVec κ) 0)
      (fun x _ => lineZ 1 (x + legVec κ) 0) := (line_near hM false).shift (legVec κ)
  have hS' {M : ℝ} (hM : 1 ≤ M) : Near 1 (fun x (_ : ℂ) => lineZ M x 0) (fun x _ => lineZ 1 x 0) :=
    line_near hM false
  have hP {M : ℝ} (hM : 1 ≤ M) : Near 2 (fun x (_ : ℂ) => poleZ M (x + legVec κ) 0)
      (fun x _ => poleZ 1 (x + legVec κ) 0) := (pole_near hM false).shift (legVec κ)
  have hP' {M : ℝ} (hM : 1 ≤ M) : Near 2 (fun x (_ : ℂ) => poleZ M x 0) (fun x _ => poleZ 1 x 0) :=
    pole_near hM false
  have key : ∃ C, 0 ≤ C ∧ ∀ p : Vec × (Fin 0 → Vec),
      ‖loopZ a X 0 r κ p‖ ≤ C * decay p.1 ^ 5 := by
    rcases hr with rfl | rfl
    · obtain ⟨C, hC, h⟩ := flavour_decays hX (F := fun M x _ => oneMassOf a
        (lineZ M (x + legVec κ) 0) (lineZ M x 0) (poleZ M (x + legVec κ) 0) (poleZ M x 0))
        fun M hM => oneMassOf_near a (hS hM) (hS' hM) (hP hM) (hP' hM)
      refine ⟨C, hC, fun p => ?_⟩
      rw [loopZ_one hX a fun M hM v => den_real hM κ v, norm_neg]
      refine (le_of_eq (congrArg _ ?_)).trans (h p.1 0 (by norm_num))
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [oneMass, leg, ite_true, Bool.false_eq_true, ite_false]
      rw [line_move, pole_move]
    · obtain ⟨C, hC, h⟩ := flavour_decays hX (F := fun M x _ => twoMassOf a
        (lineZ M (x + legVec κ) 0) (lineZ M x 0))
        fun M hM => twoMassOf_near a (hS hM) (hS' hM)
      refine ⟨C, hC, fun p => ?_⟩
      rw [loopZ_two]
      refine (le_of_eq (congrArg _ ?_)).trans (h p.1 0 (by norm_num))
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [twoMass, leg, ite_true, Bool.false_eq_true, ite_false]
      rw [line_move]
  obtain ⟨C, hC, hb⟩ := key
  have hG : Integrable fun p : Vec × (Fin 0 → Vec) => C * decay p.1 ^ 5 := by
    have := line_integrable (n := 0) (p := 5) (r := 5) (c := fun _ => 0) (by norm_num)
      (by norm_num) continuous_const
    refine (this.const_mul C).congr (ae_of_all _ fun p => ?_)
    simp only [add_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    norm_cast
  have he : loopIntegrandAt a X 0 r t κ = fun p => loopZ a X 0 r κ p := by
    funext p
    rw [loopIntegrand_eq]
    simp
  rw [he]
  exact hG.mono' (loopZ_real_cont hX a κ).aestronglyMeasurable (ae_of_all _ hb)

/-- **Absolute convergence of the loops at every real external momentum.** -/
theorem loop_integrable (hX : Regulated X) (a : Fin 4)
    (h : (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)]) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (κ : ℝ) :
    Integrable (loopIntegrandAt a X n r t κ) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact photon_integrable hX a words_two (by norm_num) ht κ
  · exact photon_integrable hX a words_one (by norm_num) ht κ
  · exact no_photon_integrable hX a (.inl rfl) t κ
  · exact no_photon_integrable hX a (.inr rfl) t κ

/-- **The component along the external momentum is zero** for every external momentum that is not
zero. -/
theorem leg_vanishes (hX : Regulated X) (h : (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)])
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) {κ : ℝ} (hκ : κ ≠ 0) : loopTensorAt 1 X n r t κ = 0 := by
  have hi := loop_integrable hX 1 h ht κ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact leg_zero hX inserts_two (plainLoop_long hX long_two) hκ hi
  · exact leg_zero hX inserts_one (plainLoop_long hX long_one) hκ hi
  · exact leg_zero hX inserts_mass (plainLoop_mass hX) hκ hi
  · exact leg_zero hX inserts_masses (plainLoop_masses hX) hκ hi

end

end QED.FourLoop.QuenchedLoop
end
