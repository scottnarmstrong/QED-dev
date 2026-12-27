/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops without photons

A single flavour of the closed loop with one or two mass insertions and no photon does not
converge absolutely. The sum over the flavours does, because the squared masses of the electron and
its two copies, with their signs, add up to zero: `loopZ_one_le`, `loopZ_two_le`.
`no_photon_jet`: the integrals are twice differentiable in the external momentum at zero.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open Metric
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {X : Params}

/-! ### Orders of decay -/

section Orders
variable {E : Type*} [NormedAddCommGroup E]

/-- `F` decays like the power `k` of the momentum, uniformly in `z`. -/
def Decays (k : ℕ) (F : Vec → ℂ → E) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x z, ‖z‖ ≤ 1 / 4 → ‖F x z‖ ≤ C * decay x ^ k

variable {F G : Vec → ℂ → E} {k l : ℕ}

theorem Decays.add (hF : Decays k F) (hG : Decays k G) : Decays k fun x z => F x z + G x z := by
  obtain ⟨C, hC, h1⟩ := hF
  obtain ⟨D, hD, h2⟩ := hG
  refine ⟨C + D, add_nonneg hC hD, fun x z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 x z hz) (h2 x z hz))

theorem Decays.neg (hF : Decays k F) : Decays k fun x z => -F x z := by
  obtain ⟨C, hC, h1⟩ := hF
  exact ⟨C, hC, fun x z hz => by rw [norm_neg]; exact h1 x z hz⟩

theorem Decays.sub (hF : Decays k F) (hG : Decays k G) : Decays k fun x z => F x z - G x z := by
  simp only [sub_eq_add_neg]
  exact hF.add hG.neg

theorem Decays.mono (hF : Decays k F) (h : l ≤ k) : Decays l F := by
  obtain ⟨C, hC, h1⟩ := hF
  exact ⟨C, hC, fun x z hz => (h1 x z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (decay_pos x).le (decay_le_one x) h) hC)⟩

theorem Decays.sum {ι : Type*} (s : Finset ι) {F : ι → Vec → ℂ → E}
    (h : ∀ i ∈ s, Decays k (F i)) : Decays k fun x z => ∑ i ∈ s, F i x z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun x z _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Decays.mul {R : Type*} [NormedRing R] {F G : Vec → ℂ → R} (hF : Decays k F)
    (hG : Decays l G) : Decays (k + l) fun x z => F x z * G x z := by
  obtain ⟨C, hC, h1⟩ := hF
  obtain ⟨D, hD, h2⟩ := hG
  refine ⟨C * D, mul_nonneg hC hD, fun x z hz => ?_⟩
  refine (norm_mul_le _ _).trans ((mul_le_mul (h1 x z hz) (h2 x z hz) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (decay_pos x).le _))).trans (le_of_eq ?_))
  rw [pow_add]
  ring

theorem Decays.const (c : E) : Decays 0 fun _ _ => c :=
  ⟨‖c‖, norm_nonneg _, fun _ _ _ => by simp⟩

theorem Decays.trace {F : Vec → ℂ → Spin4} (hF : Decays k F) :
    Decays k fun x z => (F x z).trace := by
  obtain ⟨C, hC, h1⟩ := hF
  refine ⟨4 * C, by positivity, fun x z hz => ?_⟩
  refine (QED.ChainProof.RepsIntBB.norm_trace_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 x z hz) (by norm_num)

end Orders

/-- `F` and `G` decay like the power `k`, and their difference like the power `k + 1`. -/
structure Near {R : Type*} [NormedRing R] (k : ℕ) (F G : Vec → ℂ → R) : Prop where
  left : Decays k F
  right : Decays k G
  diff : Decays (k + 1) fun x z => F x z - G x z

section Near
variable {R : Type*} [NormedRing R] {F G F' G' : Vec → ℂ → R} {k l : ℕ}

theorem Near.mul (h : Near k F G) (h' : Near l F' G') :
    Near (k + l) (fun x z => F x z * F' x z) (fun x z => G x z * G' x z) where
  left := h.left.mul h'.left
  right := h.right.mul h'.right
  diff := by
    have h1 := (h.diff.mul h'.left).mono (show k + l + 1 ≤ k + 1 + l by omega)
    have h2 := (h.right.mul h'.diff).mono (show k + l + 1 ≤ k + (l + 1) by omega)
    obtain ⟨C, hC, h3⟩ := h1.add h2
    refine ⟨C, hC, fun x z hz => (le_of_eq (congrArg _ ?_)).trans (h3 x z hz)⟩
    noncomm_ring

theorem Near.add (h : Near k F G) (h' : Near k F' G') :
    Near k (fun x z => F x z + F' x z) (fun x z => G x z + G' x z) where
  left := h.left.add h'.left
  right := h.right.add h'.right
  diff := by
    obtain ⟨C, hC, h3⟩ := h.diff.add h'.diff
    refine ⟨C, hC, fun x z hz => (le_of_eq (congrArg _ ?_)).trans (h3 x z hz)⟩
    simp only
    abel

theorem Near.const (c : R) : Near 0 (fun _ _ => c) (fun _ _ => c) :=
  ⟨.const c, .const c, ⟨0, le_rfl, fun x z _ => by simp⟩⟩

theorem Near.trace {F G : Vec → ℂ → Spin4} (h : Near k F G) :
    Near k (fun x z => (F x z).trace) (fun x z => (G x z).trace) where
  left := h.left.trace
  right := h.right.trace
  diff := by
    obtain ⟨C, hC, h3⟩ := h.diff.trace
    exact ⟨C, hC, fun x z hz => by
      simp only [← Matrix.trace_sub]
      exact h3 x z hz⟩

end Near

theorem Decays.shift {E : Type*} [NormedAddCommGroup E] {F : Vec → ℂ → E} {k : ℕ}
    (h : Decays k F) (d : Vec) : Decays k fun x z => F (x + d) z := by
  obtain ⟨C, hC, h1⟩ := h
  refine ⟨C * (1 + ‖d‖) ^ k, by positivity, fun x z hz => (h1 _ z hz).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (decay_pos _).le (decay_add_le x d) k) hC

theorem Near.shift {R : Type*} [NormedRing R] {F G : Vec → ℂ → R} {k : ℕ} (h : Near k F G)
    (d : Vec) : Near k (fun x z => F (x + d) z) (fun x z => G (x + d) z) :=
  ⟨h.left.shift d, h.right.shift d, h.diff.shift d⟩

/-! ### Lines and poles -/

/-- The external momentum, present or not. -/
def leg (b : Bool) (z : ℂ) : ℂ := if b then z else 0

theorem leg_le (b : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖leg b z‖ ≤ 1 / 4 := by
  cases b
  · norm_num [leg]
  · exact hz

variable {M : ℝ}

theorem line_near (hM : 1 ≤ M) (b : Bool) :
    Near 1 (fun x z => lineZ M x (leg b z)) (fun x z => lineZ 1 x (leg b z)) := by
  have h (M : ℝ) (hM : 1 ≤ M) : Decays 1 fun x z => lineZ M x (leg b z) :=
    ⟨lineBound M, lineBound_nonneg hM, fun x z hz => by
      rw [pow_one]; exact line_le hM (leg_le b hz) x⟩
  refine ⟨h M hM, h 1 le_rfl, ?_⟩
  obtain ⟨C, hC, h3⟩ := (h M hM).mul (h 1 le_rfl)
  refine ⟨‖((1 : ℝ) : ℂ) - M‖ * C, by positivity, fun x z hz => ?_⟩
  simp only
  rw [line_mass hM le_rfl (leg_le b hz), norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3 x z hz) (norm_nonneg _)

theorem pole_near (hM : 1 ≤ M) (b : Bool) :
    Near 2 (fun x z => poleZ M x (leg b z)) (fun x z => poleZ 1 x (leg b z)) := by
  have h (M : ℝ) (hM : 1 ≤ M) : Decays 2 fun x z => poleZ M x (leg b z) :=
    ⟨4, by norm_num, fun x z hz => pole_le hM (leg_le b hz) x⟩
  refine ⟨h M hM, h 1 le_rfl, ?_⟩
  obtain ⟨C, hC, h3⟩ := ((h M hM).mul (h 1 le_rfl)).mono (show 2 + 1 ≤ 2 + 2 by norm_num)
  refine ⟨‖((1 : ℝ) : ℂ) ^ 2 - M ^ 2‖ * C, by positivity, fun x z hz => ?_⟩
  simp only
  rw [pole_mass hM le_rfl (leg_le b hz), norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3 x z hz) (norm_nonneg _)

/-! ### The flavours -/

theorem flavour_moment (hX : Regulated X) :
    ∑ f, ((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 2 = 0 := by
  have h := GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep
    GradedProof.RPi4.leptonRep_idem _ (DressedLoop.PolarizationValue.block_mass hX)
  have e : ∑ f, (flavors X).coeff f * relMass X f ^ 2 = 0 := by
    have : ∑ f, (flavors X).coeff f * relMass X f ^ 2 =
        (X.m ^ 2)⁻¹ * ∑ f, (flavors X).coeff f * (flavors X).mass f ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [relMass, div_pow]
      ring
    rw [this, h, mul_zero]
  exact_mod_cast e

/-- **The gain from the sum over the flavours**: one more power of decay. -/
theorem flavour_decays (hX : Regulated X) {k : ℕ} {F : ℝ → Vec → ℂ → ℂ}
    (h : ∀ M, 1 ≤ M → Near k (F M) (F 1)) : Decays (k + 1) fun x z =>
      ∑ f, ((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 2 * F (relMass X f) x z := by
  have h1 := Decays.sum Finset.univ fun (f : Fields) _ =>
    (Decays.const (((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 2)).mul
      (h _ (relMass_ge hX f)).diff
  obtain ⟨C, hC, h3⟩ := h1
  refine ⟨C, hC, fun x z hz => ?_⟩
  have h4 := h3 x z hz
  rw [zero_add] at h4
  refine (le_of_eq (congrArg _ ?_)).trans h4
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, flavour_moment hX, zero_mul, sub_zero]

/-! ### The words without photons -/

theorem carried_zero (q : Fin 0 → Vec) (l : List (Letter 0)) : carried q l = 0 := by
  simp [carried]

theorem trace_none (a : Fin 4) (M : ℝ) (x : Vec) (z : ℂ) (q : Fin 0 → Vec)
    (l : List (Letter 0)) : traceZ a M x z q l = (Dirac.gamma a * lineZ M x z *
      wordZ a M x z q (fun i => i.elim0) [] l).trace := by
  rw [traceZ, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have : lineOf M x z q [] = lineZ M x z := by simp [lineOf, carried_zero]
  rw [this]
  congr 3

theorem words_mass_one : loopWords 0 1 = {[.leg, .mass], [.mass, .leg]} := by decide +kernel

theorem words_mass_two :
    loopWords 0 2 = {[.leg, .mass, .mass], [.mass, .leg, .mass], [.mass, .mass, .leg]} := by
  decide +kernel

/-- The traces with two mass insertions, for the lines `S` before and `S'` after the vertex where
the external momentum leaves. -/
def twoMassOf (a : Fin 4) (S S' : Spin4) : ℂ :=
  (Dirac.gamma a * S * (Dirac.gamma a * S' * (S' * S'))).trace +
    ((Dirac.gamma a * S * (S * (Dirac.gamma a * S' * S'))).trace +
      (Dirac.gamma a * S * (S * (S * (Dirac.gamma a * S')))).trace)

theorem twoMassOf_near (a : Fin 4) {S S' T T' : Vec → ℂ → Spin4} (s : Near 1 S T)
    (s' : Near 1 S' T') :
    Near 4 (fun x z => twoMassOf a (S x z) (S' x z)) (fun x z => twoMassOf a (T x z) (T' x z)) := by
  have g : Near 0 (fun (_ : Vec) (_ : ℂ) => Dirac.gamma a) (fun _ _ => Dirac.gamma a) := .const _
  exact ((g.mul s).mul ((g.mul s').mul (s'.mul s'))).trace.add
    (((g.mul s).mul (s.mul ((g.mul s').mul s'))).trace.add
      ((g.mul s).mul (s.mul (s.mul (g.mul s')))).trace)

/-- The traces with two mass insertions. -/
def twoMass (a : Fin 4) (M : ℝ) (x : Vec) (z : ℂ) : ℂ :=
  twoMassOf a (lineZ M x (leg true z)) (lineZ M x (leg false z))

theorem twoMass_near (a : Fin 4) (hM : 1 ≤ M) : Near 4 (twoMass a M) (twoMass a 1) :=
  twoMassOf_near a (line_near hM true) (line_near hM false)

theorem loopZ_two (a : Fin 4) (z : ℂ) (p : Vec × (Fin 0 → Vec)) : loopZ a X 0 2 z p =
    ∑ f, ((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 2 * twoMass a (relMass X f) p.1 z := by
  unfold loopZ
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [neg_sq, words_mass_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [trace_none, wordZ, lineOf, carried_zero, letterMatrixAt, twoMass, twoMassOf, leg]

/-- The traces with one mass insertion, without a factor of the mass, for the lines `S`, `S'` and
their inverse denominators `d`, `d'`. -/
def oneMassOf (a : Fin 4) (S S' : Spin4) (d d' : ℂ) : ℂ :=
  2 * ((d + d') * (Dirac.gamma a * S * (Dirac.gamma a * S')).trace) +
    8 * Minkowski.metric a a * (d * d')

theorem oneMassOf_near (a : Fin 4) {S S' T T' : Vec → ℂ → Spin4} {d d' u u' : Vec → ℂ → ℂ}
    (s : Near 1 S T) (s' : Near 1 S' T') (p : Near 2 d u) (p' : Near 2 d' u') :
    Near 4 (fun x z => oneMassOf a (S x z) (S' x z) (d x z) (d' x z))
      (fun x z => oneMassOf a (T x z) (T' x z) (u x z) (u' x z)) := by
  have g : Near 0 (fun (_ : Vec) (_ : ℂ) => Dirac.gamma a) (fun _ _ => Dirac.gamma a) := .const _
  exact ((Near.const (2 : ℂ)).mul ((p.add p').mul ((g.mul s).mul (g.mul s')).trace)).add
    ((Near.const (8 * Minkowski.metric a a : ℂ)).mul (p.mul p'))

/-- The traces with one mass insertion, without a factor of the mass. -/
def oneMass (a : Fin 4) (M : ℝ) (x : Vec) (z : ℂ) : ℂ :=
  oneMassOf a (lineZ M x (leg true z)) (lineZ M x (leg false z)) (poleZ M x (leg true z))
    (poleZ M x (leg false z))

theorem oneMass_near (a : Fin 4) (hM : 1 ≤ M) : Near 4 (oneMass a M) (oneMass a 1) :=
  oneMassOf_near a (line_near hM true) (line_near hM false) (pole_near hM true)
    (pole_near hM false)

theorem gamma_sq (a : Fin 4) :
    Dirac.gamma a * Dirac.gamma a = (-Minkowski.metric a a : ℂ) • (1 : Spin4) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Dirac.gamma, Minkowski.metric, Matrix.mul_apply, Fin.sum_univ_four]

theorem line_trace (M : ℝ) (x : Vec) (z : ℂ) : (lineZ M x z).trace = 4 * M * poleZ M x z := by
  have h (i : Fin 4) : (Dirac.gamma i).trace = 0 := by
    fin_cases i <;> simp [Dirac.gamma, Matrix.trace, Fin.sum_univ_four]
  rw [lineZ, ChainProof.RepsIntBB.epC, ChainProof.RepsIntBB.numC, ChainProof.RepsIntBB.slashC,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum]
  have h' : ∑ i, ((∑ ν, (Minkowski.metric i ν : ℂ) * moved x z ν) • Dirac.gamma i).trace = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [Matrix.trace_smul, h, smul_zero]
  rw [h', sub_zero, smul_eq_mul, smul_eq_mul, Fintype.card_fin, poleZ]
  push_cast
  ring

theorem loopZ_one (hX : Regulated X) (a : Fin 4) {z : ℂ}
    (hz : ∀ M, 1 ≤ M → ∀ v, ChainProof.RepsIntBB.denC M 0 (moved v z) ≠ 0)
    (p : Vec × (Fin 0 → Vec)) : loopZ a X 0 1 z p =
      -∑ f, ((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 2 *
        oneMass a (relMass X f) p.1 z := by
  unfold loopZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  set M := relMass X f
  have hM : 1 ≤ M := relMass_ge hX f
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by norm_num
  rw [pow_one, words_mass_one, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [trace_none, wordZ, lineOf, carried_zero, letterMatrixAt, oneMass, oneMassOf, leg]
  simp only [add_zero, List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil,
    or_false, reduceCtorEq, or_true, ite_true, ite_false, Matrix.one_mul, Matrix.mul_one,
    Bool.false_eq_true]
  set S := lineZ M p.1 z with hS
  set S' := lineZ M p.1 0 with hS'
  set G := Dirac.gamma a
  have e1 : (G * S * (G * S' * S')).trace = poleZ M p.1 0 *
      (2 * M * (G * S * (G * S')).trace + 4 * M * Minkowski.metric a a * poleZ M p.1 z) := by
    have : G * S * (G * S' * S') = poleZ M p.1 0 • ((2 * M : ℂ) • (G * S * (G * S')) -
        G * S * G) := by
      rw [show G * S * (G * S' * S') = G * S * G * (S' * S') by simp only [Matrix.mul_assoc],
        hS', line_sq (den_ne hM h0 _), Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_comm (G * S) G, ← Matrix.mul_assoc G G S, gamma_sq, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, line_trace]
    simp only [smul_eq_mul]
    ring
  have e2 : (G * S * (S * (G * S'))).trace = poleZ M p.1 z *
      (2 * M * (G * S * (G * S')).trace + 4 * M * Minkowski.metric a a * poleZ M p.1 0) := by
    have : G * S * (S * (G * S')) = poleZ M p.1 z • ((2 * M : ℂ) • (G * S * (G * S')) -
        G * G * S') := by
      rw [show G * S * (S * (G * S')) = G * (S * S) * (G * S') by simp only [Matrix.mul_assoc],
        hS, line_sq (hz M hM _), Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, gamma_sq, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, line_trace]
    simp only [smul_eq_mul]
    ring
  rw [e1, e2]
  ring

/-! ### The integrals -/

theorem loopZ_decays (hX : Regulated X) (a : Fin 4) {r : ℕ} (hr : r = 1 ∨ r = 2) :
    ∃ C, 0 ≤ C ∧ ∀ (p : Vec × (Fin 0 → Vec)) (z : ℂ), ‖z‖ ≤ 1 / 4 →
      ‖loopZ a X 0 r z p‖ ≤ C * decay p.1 ^ 5 := by
  rcases hr with rfl | rfl
  · obtain ⟨C, hC, h⟩ := flavour_decays hX (F := oneMass a) fun M hM => oneMass_near a hM
    refine ⟨C, hC, fun p z hz => ?_⟩
    rw [loopZ_one hX a fun M hM => den_ne hM hz, norm_neg]
    exact h p.1 z hz
  · obtain ⟨C, hC, h⟩ := flavour_decays hX (F := twoMass a) fun M hM => twoMass_near a hM
    refine ⟨C, hC, fun p z hz => ?_⟩
    rw [loopZ_two]
    exact h p.1 z hz

/-- **The loops without photons.** -/
theorem no_photon_jet (hX : Regulated X) (a : Fin 4) {r : ℕ} (hr : r = 1 ∨ r = 2) :
    (∀ κ : ℝ, |κ| < 1 / 4 → Integrable (loopIntegrandAt a X 0 r ![] κ)) ∧
      Jet (loopTensorAt a X 0 r ![]) (iteratedDeriv 2 (loopTensorAt a X 0 r ![]) 0) := by
  obtain ⟨C, hC, hb⟩ := loopZ_decays hX a hr
  have hG : Integrable fun p : Vec × (Fin 0 → Vec) => C * decay p.1 ^ 5 := by
    have := line_integrable (n := 0) (p := 5) (r := 5) (c := fun _ => 0) (by norm_num)
      (by norm_num) continuous_const
    refine (this.const_mul C).congr (ae_of_all _ fun p => ?_)
    simp only [add_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    norm_cast
  have hF : Family volume (fun (p : Vec × (Fin 0 → Vec)) z => loopZ a X 0 r z p)
      (fun p => C * decay p.1 ^ 5) (1 / 4) :=
    { loopZ_family hX a with
      bound := fun p z hz => hb p z (mem_ball_zero_iff.mp hz).le }
  have e (κ : ℝ) : loopIntegrandAt a X 0 r ![] κ = fun p => loopZ a X 0 r κ p := by
    funext p
    rw [loopIntegrand_eq]
    simp
  have hj := (hF.jet hG).const_mul (-((Nat.factorial 0 : ℝ) * (4 * Real.pi ^ 2) ^ (0 + 1))⁻¹)
  have e2 : loopTensorAt a X 0 r ![] = fun κ : ℝ =>
      -((Nat.factorial 0 : ℝ) * (4 * Real.pi ^ 2) ^ (0 + 1))⁻¹ *
        (∫ p, loopZ a X 0 r κ p).re := by
    funext κ
    rw [loopTensorAt, e]
  rw [← e2] at hj
  refine ⟨fun κ hκ => by rw [e]; exact hF.integrable hG hκ, ?_⟩
  rw [hj.second]
  exact hj

end

end QED.FourLoop.QuenchedLoop
end
