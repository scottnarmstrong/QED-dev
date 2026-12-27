/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftZero
public import QED.FourLoop.SetOneD.ShiftSurface
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The component of the closed loop along the external momentum

Every loop of `EuclideanForm` with the external polarization along the external momentum vanishes
(`leg_zero`). The external vertex is inserted at all places of a word without it. The sum of these
insertions telescopes (`insert_sum`): times the external momentum it is the trace without the
insertion minus the same trace translated by the external momentum. After the sum over the flavours
the trace decays like the fourth power of the loop momentum, so that the integral of this difference
is zero by `surface`.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open Metric
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n r : ℕ} {M : ℝ} {X : Params}

/-! ### Insertions of the external vertex -/

/-- The product of the vertices of a word without the external vertex and of the lines after them,
all lines at the external momentum `z`. -/
def plainZ (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (ν : Fin n → Fin 4) :
    List (Letter n) → List (Letter n) → Spin4
  | _, [] => 1
  | done, b :: l => letterMatrixAt 1 ν b * lineZ M (x + carried q (done ++ [b])) z *
      plainZ M x z q ν (done ++ [b]) l

theorem carried_congr (q : Fin n → Vec) {l l' : List (Letter n)}
    (h : ∀ i, l.count (.light i) = l'.count (.light i)) : carried q l = carried q l' := by
  unfold carried
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- After the external vertex the lines have no external momentum. -/
theorem wordZ_after (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done done' : List (Letter n)) (h : ∀ i, done.count (.light i) = done'.count (.light i))
    (hl : Letter.leg ∈ done) : wordZ 1 M x z q ν done l = plainZ M x 0 q ν done' l := by
  induction l generalizing done done' with
  | nil => rfl
  | cons b l ih =>
    have h' : ∀ i, (done ++ [b]).count (.light i) = (done' ++ [b]).count (.light i) := fun i => by
      rw [List.count_append, List.count_append, h i]
    have hl' : Letter.leg ∈ done ++ [b] := List.mem_append_left _ hl
    rw [wordZ, plainZ, ih _ _ h' hl', lineOf, ite_eq_left hl', carried_congr q h']

/-- The external vertex first. -/
theorem wordZ_first (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) : lineZ M (x + carried q done) z *
      wordZ 1 M x z q ν done (.leg :: l) = lineZ M (x + carried q done) z * Dirac.gamma 1 *
        lineZ M (x + carried q done) 0 * plainZ M x 0 q ν done l := by
  have hin : Letter.leg ∈ done ++ [Letter.leg] := by simp
  have hc : ∀ i, (done ++ [Letter.leg]).count (Letter.light i) = done.count (Letter.light i) :=
    fun i => by
      rw [List.count_append, List.count_eq_zero_of_not_mem (l := [Letter.leg]) (by simp), add_zero]
  rw [wordZ, wordZ_after M x z q ν l _ done hc hin, lineOf, ite_eq_left hin, carried_congr q hc]
  simp only [letterMatrixAt, Matrix.mul_assoc]

/-- **The sum over all insertions of the external vertex telescopes.** -/
theorem insert_sum (hM : 1 ≤ M) {z : ℂ}
    (hz : ∀ v, ChainProof.RepsIntBB.denC M 0 (moved v z) ≠ 0) (x : Vec) (q : Fin n → Vec)
    (ν : Fin n → Fin 4) (l done : List (Letter n)) (hl : Letter.leg ∉ l)
    (hd : Letter.leg ∉ done) :
    z • (lineZ M (x + carried q done) z *
        ((List.permutations'Aux .leg l).map (wordZ 1 M x z q ν done)).sum) =
      lineZ M (x + carried q done) 0 * plainZ M x 0 q ν done l -
        lineZ M (x + carried q done) z * plainZ M x z q ν done l := by
  induction l generalizing done with
  | nil =>
    simp only [List.permutations'Aux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [wordZ_first, plainZ, plainZ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
      line_leg hM (hz _)]
  | cons b l ih =>
    have hb : Letter.leg ≠ b := fun h => hl (h ▸ List.mem_cons_self)
    have hl' : Letter.leg ∉ l := fun h => hl (List.mem_cons_of_mem _ h)
    have hd' : Letter.leg ∉ done ++ [b] := by
      rw [List.mem_append, List.mem_singleton]
      exact fun h => h.elim hd hb
    have ih' := ih (done ++ [b]) hl' hd'
    set S := lineZ M (x + carried q done) z
    set S₀ := lineZ M (x + carried q done) 0
    set V := letterMatrixAt 1 ν b
    set T := lineZ M (x + carried q (done ++ [b])) z
    set R := ((List.permutations'Aux .leg l).map (wordZ 1 M x z q ν (done ++ [b]))).sum
    have e : (((List.permutations'Aux .leg l).map (List.cons b)).map
        (wordZ 1 M x z q ν done)).sum = V * T * R := by
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun l' _ => ?_
      rw [Function.comp_apply, wordZ, lineOf, ite_eq_right hd']
    rw [List.permutations'Aux, List.map_cons, List.sum_cons, e, Matrix.mul_add, smul_add,
      wordZ_first, ← Matrix.smul_mul, line_leg hM (hz _)]
    have e2 : z • (S * (V * T * R)) = S * V * (z • (T * R)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [e2, ih']
    simp only [plainZ]
    noncomm_ring

/-! ### The trace without the external vertex -/

/-- The trace of a word without the external vertex, all lines at the external momentum `z`. -/
def plainTrace (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (l : List (Letter n)) : ℂ :=
  ∑ ν : Fin n → Fin 4, (∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)) *
    (Dirac.gamma 1 * (lineZ M (x + carried q []) z * plainZ M x z q ν [] l)).trace

theorem insert_trace (hM : 1 ≤ M) {z : ℂ}
    (hz : ∀ v, ChainProof.RepsIntBB.denC M 0 (moved v z) ≠ 0) (x : Vec) (q : Fin n → Vec)
    (l : List (Letter n)) (hl : Letter.leg ∉ l) :
    z * ((List.permutations'Aux .leg l).map (traceZ 1 M x z q)).sum =
      plainTrace M x 0 q l - plainTrace M x z q l := by
  have hsum (L : List (List (Letter n))) : (L.map (traceZ 1 M x z q)).sum =
      ∑ ν : Fin n → Fin 4, (∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)) *
        (Dirac.gamma 1 * (lineZ M (x + carried q []) z *
          (L.map (wordZ 1 M x z q ν [])).sum)).trace := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, traceZ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, mul_add,
        Matrix.mul_assoc]
      congr 3
  rw [hsum, plainTrace, plainTrace, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_left_comm, ← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub,
    ← insert_sum hM hz x q ν l [] hl (by simp), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem line_move (M : ℝ) (v : Vec) (κ : ℝ) : lineZ M v κ = lineZ M (v + legVec κ) 0 := by
  have h0 : legVec 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [lineZ_real, ← Complex.ofReal_zero, lineZ_real, h0, add_zero]

/-- The external momentum is a translation of the momentum of the loop. -/
theorem plainTrace_move (M : ℝ) (x : Vec) (κ : ℝ) (q : Fin n → Vec) (l : List (Letter n)) :
    plainTrace M x κ q l = plainTrace M (x + legVec κ) 0 q l := by
  have h (ν : Fin n → Fin 4) (l done : List (Letter n)) :
      plainZ M x κ q ν done l = plainZ M (x + legVec κ) 0 q ν done l := by
    induction l generalizing done with
    | nil => rfl
    | cons b l ih => rw [plainZ, plainZ, ih, line_move, add_right_comm]
  simp only [plainTrace, h, line_move, add_right_comm]

theorem plainTrace_cont (hM : 1 ≤ M) (q : Fin n → Vec) (l : List (Letter n)) :
    Continuous fun x => plainTrace M x 0 q l := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by norm_num
  have hl (l : List (Letter n)) : Continuous fun x => lineZ M (x + carried q l) 0 :=
    (line_cont hM h0).comp (continuous_id.add continuous_const)
  have h (ν : Fin n → Fin 4) (l done : List (Letter n)) :
      Continuous fun x => plainZ M x 0 q ν done l := by
    induction l generalizing done with
    | nil => exact continuous_const
    | cons b l ih => exact (continuous_const.mul (hl _)).mul (ih _)
  exact continuous_finsetSum _ fun ν _ => continuous_const.mul
    (continuous_const.mul ((hl _).mul (h ν l []))).matrix_trace

theorem plainTrace_decays (hM : 1 ≤ M) (q : Fin n → Vec) (l : List (Letter n)) :
    Decays (l.length + 1) fun x z => plainTrace M x z q l := by
  have hl (l : List (Letter n)) : Decays 1 fun x z => lineZ M (x + carried q l) z := by
    refine ⟨lineBound M * (1 + ‖carried q l‖), mul_nonneg (lineBound_nonneg hM) (by positivity),
      fun x z hz => (line_le hM hz _).trans ?_⟩
    rw [pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_add_le _ _) (lineBound_nonneg hM)
  have h (ν : Fin n → Fin 4) (l done : List (Letter n)) :
      Decays l.length fun x z => plainZ M x z q ν done l := by
    induction l generalizing done with
    | nil => exact .const 1
    | cons b l ih =>
      exact (((Decays.const _).mul (hl _)).mul (ih _)).mono (by rw [List.length_cons]; omega)
  refine Decays.sum _ fun ν _ => ?_
  exact ((Decays.const _).mul ((Decays.const _).mul ((hl _).mul (h ν l []))).trace).mono
    (by omega)

/-! ### Words -/

/-- The words without the external vertex. -/
def plainWords (n r : ℕ) : List (List (Letter n)) := ((letters n r).tail.permutations').dedup

/-- Every word arises exactly once by an insertion of the external vertex. -/
def Inserts (n r : ℕ) : Prop :=
  loopWords n r = ((plainWords n r).flatMap (List.permutations'Aux .leg)).toFinset ∧
    ((plainWords n r).flatMap (List.permutations'Aux .leg)).Nodup ∧
      ∀ l ∈ plainWords n r, Letter.leg ∉ l

theorem inserts_two : Inserts 2 0 := by unfold Inserts; decide +kernel

theorem inserts_one : Inserts 1 1 := by unfold Inserts; decide +kernel

theorem inserts_mass : Inserts 0 1 := by unfold Inserts; decide +kernel

theorem inserts_masses : Inserts 0 2 := by unfold Inserts; decide +kernel

/-- The traces without the external vertex, summed over the flavours and the words. -/
def plainLoop (X : Params) (n r : ℕ) (q : Fin n → Vec) (x : Vec) (z : ℂ) : ℂ :=
  ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
    ((plainWords n r).map (plainTrace (relMass X f) x z q)).sum

theorem insert_loop (hX : Regulated X) (h : Inserts n r) (κ : ℝ) (x : Vec)
    (q : Fin n → Vec) :
    κ * loopZ 1 X n r κ (x, q) = plainLoop X n r q x 0 - plainLoop X n r q (x + legVec κ) 0 := by
  unfold loopZ plainLoop
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hM := relMass_ge hX f
  rw [mul_left_comm, ← mul_sub]
  congr 1
  rw [h.1, List.sum_toFinset _ h.2.1]
  have key (L : List (List (Letter n))) (hL : ∀ l ∈ L, Letter.leg ∉ l) :
      (κ : ℂ) * ((L.flatMap (List.permutations'Aux .leg)).map
        (traceZ 1 (relMass X f) x κ q)).sum =
      (L.map (plainTrace (relMass X f) x 0 q)).sum -
        (L.map (plainTrace (relMass X f) (x + legVec κ) 0 q)).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, mul_add,
        ih fun l hl => hL l (List.mem_cons_of_mem _ hl),
        insert_trace hM (den_real hM κ) x q a (hL a List.mem_cons_self), plainTrace_move]
      simp only [List.map_cons, List.sum_cons]
      ring
  exact key _ h.2.2

theorem plainLoop_cont (hX : Regulated X) (q : Fin n → Vec) :
    Continuous fun x => plainLoop X n r q x 0 := by
  unfold plainLoop
  refine continuous_finsetSum _ fun f _ => continuous_const.mul ?_
  induction plainWords n r with
  | nil => simpa using continuous_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (plainTrace_cont (relMass_ge hX f) q a).add ih

/-! ### Decay -/

theorem plainLoop_long (hX : Regulated X) (h : ∀ l ∈ plainWords n r, 3 ≤ l.length)
    (q : Fin n → Vec) : Decays 4 (plainLoop X n r q) := by
  refine Decays.sum _ fun f _ => ?_
  refine ((Decays.const _).mul (k := 0) (l := 4) ?_).mono (by omega)
  revert h
  induction plainWords n r with
  | nil => exact fun _ => ⟨0, le_rfl, fun x z _ => by simp⟩
  | cons a L ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact ((plainTrace_decays (relMass_ge hX f) q a).mono
      (by have := h a List.mem_cons_self; omega)).add
        (ih fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem plainTrace_none (M : ℝ) (x : Vec) (z : ℂ) (q : Fin 0 → Vec) (l : List (Letter 0)) :
    plainTrace M x z q l =
      (Dirac.gamma 1 * (lineZ M x z * plainZ M x z q (fun i => i.elim0) [] l)).trace := by
  rw [plainTrace, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, carried_zero, add_zero]
  congr 4

theorem gamma_trace (i : Fin 4) : (Dirac.gamma i).trace = 0 := by
  fin_cases i <;> simp [Dirac.gamma, Matrix.trace, Fin.sum_univ_four]

theorem plainLoop_mass (hX : Regulated X) (q : Fin 0 → Vec) : Decays 4 (plainLoop X 0 1 q) := by
  have hw : plainWords 0 1 = [[.mass]] := by decide +kernel
  have hn (M : ℝ) (hM : 1 ≤ M) :
      Near 3 (fun x z => 2 * (poleZ M x (leg true z) *
          (Dirac.gamma 1 * lineZ M x (leg true z)).trace))
        (fun x z => 2 * (poleZ 1 x (leg true z) *
          (Dirac.gamma 1 * lineZ 1 x (leg true z)).trace)) :=
    (Near.const (2 : ℂ)).mul ((pole_near hM true).mul
      ((Near.const (Dirac.gamma 1)).mul (line_near hM true)).trace)
  obtain ⟨C, hC, h⟩ := (flavour_decays hX (F := fun M x z => 2 * (poleZ M x (leg true z) *
          (Dirac.gamma 1 * lineZ M x (leg true z)).trace)) hn).neg
  refine ⟨C, hC, fun x z hz => (le_of_eq (congrArg _ ?_)).trans (h x z hz)⟩
  simp only
  rw [plainLoop, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hw]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plainTrace_none,
    plainZ, carried_zero, letterMatrixAt, Matrix.one_mul, Matrix.mul_one, leg, ite_true]
  rw [line_sq (den_ne (relMass_ge hX f) hz x), Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, gamma_trace]
  simp only [smul_eq_mul]
  ring

theorem plainLoop_masses (hX : Regulated X) (q : Fin 0 → Vec) : Decays 4 (plainLoop X 0 2 q) := by
  have hw : plainWords 0 2 = [[.mass, .mass]] := by decide +kernel
  have hn (M : ℝ) (hM : 1 ≤ M) :
      Near 3 (fun x z => (Dirac.gamma 1 * (lineZ M x (leg true z) * (lineZ M x (leg true z) *
          lineZ M x (leg true z)))).trace)
        (fun x z => (Dirac.gamma 1 * (lineZ 1 x (leg true z) * (lineZ 1 x (leg true z) *
          lineZ 1 x (leg true z)))).trace) :=
    ((Near.const (Dirac.gamma 1)).mul ((line_near hM true).mul
      ((line_near hM true).mul (line_near hM true)))).trace
  obtain ⟨C, hC, h⟩ := flavour_decays hX (F := fun M x z => (Dirac.gamma 1 *
    (lineZ M x (leg true z) * (lineZ M x (leg true z) * lineZ M x (leg true z)))).trace) hn
  refine ⟨C, hC, fun x z hz => (le_of_eq (congrArg _ ?_)).trans (h x z hz)⟩
  rw [plainLoop]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hw]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plainTrace_none,
    plainZ, carried_zero, letterMatrixAt, Matrix.one_mul, Matrix.mul_one, leg, ite_true, neg_sq]

/-! ### The integral -/

/-- **The component along the external momentum vanishes.** -/
theorem leg_zero (hX : Regulated X) (h : Inserts n r) (hd : ∀ q, Decays 4 (plainLoop X n r q))
    {t : Fin n → ℝ} {κ : ℝ} (h0 : κ ≠ 0)
    (hi : Integrable (loopIntegrandAt 1 X n r t κ)) : loopTensorAt 1 X n r t κ = 0 := by
  have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have e (x : Vec) (q : Fin n → Vec) : loopIntegrandAt 1 X n r t κ (x, q) =
      (((Real.exp (-∑ i, t i * ∑ j, q i j ^ 2) : ℝ) : ℂ) * (κ : ℂ)⁻¹) *
        (plainLoop X n r q x 0 - plainLoop X n r q (x + legVec κ) 0) := by
    rw [loopIntegrand_eq, ← insert_loop hX h]
    field_simp
  have hi' : Integrable (loopIntegrandAt 1 X n r t κ) (volume.prod volume) := hi
  have key : ∫ p, loopIntegrandAt 1 X n r t κ p = 0 := by
    refine (integral_prod_symm _ hi').trans ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi'.prod_left_ae] with q hq
    simp only [e] at hq ⊢
    rw [Pi.zero_apply, integral_const_mul]
    have hc : ((Real.exp (-∑ i, t i * ∑ j, q i j ^ 2) : ℝ) : ℂ) * (κ : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (inv_ne_zero hκ)
    obtain ⟨C, hC, hb⟩ := hd q
    have h2 (x : Vec) : ‖plainLoop X n r q x 0‖ ≤ C * (1 + ‖x‖) ^ (-4 : ℝ) := by
      refine (hb x 0 (by norm_num)).trans (le_of_eq ?_)
      rw [decay, inv_pow, Real.rpow_neg (by positivity)]
      norm_cast
    have h3 : Integrable fun x : Vec =>
        plainLoop X n r q x 0 - plainLoop X n r q (x + legVec κ) 0 := by
      refine (hq.const_mul (((Real.exp (-∑ i, t i * ∑ j, q i j ^ 2) : ℝ) : ℂ) *
        (κ : ℂ)⁻¹)⁻¹).congr (ae_of_all _ fun x => ?_)
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [surface (f := fun x => plainLoop X n r q x 0) (plainLoop_cont hX q).aestronglyMeasurable h2
      h3, mul_zero]
  rw [loopTensorAt, key, Complex.zero_re, mul_zero]

theorem long_two : ∀ l ∈ plainWords 2 0, 3 ≤ l.length := by decide +kernel

theorem long_one : ∀ l ∈ plainWords 1 1, 3 ≤ l.length := by decide +kernel

end

end QED.FourLoop.QuenchedLoop
end
