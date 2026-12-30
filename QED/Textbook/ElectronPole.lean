/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.DiskTrace
public import QED.WickModel.LszLegs
import Mathlib.Analysis.Analytic.Order

@[expose] public section

open Filter Topology Matrix QED.PowerCounting QED.Dirac QED.OneLoop
open QED.GradedProof.GEx2 QED.WickModel
open QED.Minkowski (dot)
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

/-- The spin matrices: complex matrices with four rows and four columns. -/
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- A matrix function is regular at the mass shell if near each on-shell momentum
it agrees off shell with a matrix function analytic in the real momentum. -/
def RegularAtShell (m : ℝ) (F : Vec → SpinMatrix) : Prop :=
  ∀ p : Vec, dot p p = -m ^ 2 → ∃ G : Vec → SpinMatrix,
    (∀ i j : Fin 4, AnalyticAt ℝ (fun q => G q i j) p) ∧
    ∀ᶠ q in 𝓝 p, dot q q ≠ -m ^ 2 → F q = G q

private theorem analytic_dot (p : Vec) : AnalyticAt ℝ (fun q : Vec => dot q q) p := by
  unfold dot
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hi := (ContinuousLinearMap.proj (R := ℝ) i : Vec →L[ℝ] ℝ).analyticAt p
  have hj := (ContinuousLinearMap.proj (R := ℝ) j : Vec →L[ℝ] ℝ).analyticAt p
  exact (analyticAt_const.mul hi).mul hj

private theorem analytic_axis (s : ℝ) : AnalyticAt ℝ axis s := by
  apply AnalyticAt.pi
  intro i
  fin_cases i <;> simp [axis] <;> fun_prop

private theorem analytic_slash (p : Vec) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => slash q i j) p := by
  unfold slash Minkowski.lower
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  have h : AnalyticAt ℝ (fun q : Vec => ∑ l : Fin 4, Minkowski.metric k l * q l) p :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) l : Vec →L[ℝ] ℝ).analyticAt p)
  exact ((Complex.ofRealCLM.analyticAt _).comp h).mul analyticAt_const

private theorem analytic_matrix_mul {U V : Vec → SpinMatrix} {p : Vec}
    (hu : ∀ i j, AnalyticAt ℝ (fun q => U q i j) p)
    (hv : ∀ i j, AnalyticAt ℝ (fun q => V q i j) p) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => (U q * V q) i j) p := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hu i k).mul (hv k j)

private theorem analytic_form {m : ℝ} {a b : ℝ → ℂ} {p : Vec}
    (ha : AnalyticAt ℝ a (dot p p)) (hb : AnalyticAt ℝ b (dot p p)) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => form m a b q i j) p := by
  have hA := ha.comp (f := fun q => dot q q) (analytic_dot p)
  have hB := hb.comp (f := fun q => dot q q) (analytic_dot p)
  have h := analytic_slash p i j
  unfold form
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hA.mul h).add ((hB.mul analyticAt_const).mul analyticAt_const)

/-- The inverse of the free propagator off the electron mass shell. -/
def freeInverse (m : ℝ) (p : Vec) : SpinMatrix := (m : ℂ) • 1 + slash p

private theorem free_mul_inverse {m : ℝ} {p : Vec} (hp : dot p p ≠ -m ^ 2) :
    electronPropagator m 0 p * freeInverse m p = 1 := by
  simpa [freeInverse, add_comm] using
    electronPropagator_zero_mul_selfEnergyForm hp (1 : ℂ) (1 : ℂ)

private theorem inverse_mul_free {m : ℝ} {p : Vec} (hp : dot p p ≠ -m ^ 2) :
    freeInverse m p * electronPropagator m 0 p = 1 := by
  simpa [freeInverse, add_comm] using
    selfEnergyForm_mul_electronPropagator_zero hp (1 : ℂ) (1 : ℂ)

/-- At positive mass the numerator `m - slash p` of the free propagator is nonzero.
Hence at the physical shell the free propagator has a genuine simple pole in `p² + m²`. -/
theorem free_pole_numerator (m : ℝ) (hm : 0 < m) (p : Vec) :
    (m : ℂ) • (1 : SpinMatrix) - slash p ≠ 0 := by
  intro h
  have ht := congrArg trace h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [trace_sub, trace_smul, trace_one, trace_slash, sub_zero, trace_zero,
    smul_eq_mul, Fintype.card_fin] at ht
  exact (mul_ne_zero hm' (by norm_num)) ht

private def delta (m s : ℝ) : ℂ := ((s + m ^ 2 : ℝ) : ℂ)

private def numeratorA (m : ℝ) (A B : ℝ → ℂ) (s : ℝ) : ℂ :=
  -delta m s * A s - 2 * (m : ℂ)^2 * (B s - A s)

private def numeratorB (m : ℝ) (A B : ℝ → ℂ) (s : ℝ) : ℂ :=
  -numeratorA m A B s - delta m s * (B s - A s)

private theorem numerator_identity (m : ℝ) (A B : ℝ → ℂ) (p : Vec) :
    electronPropagator m 0 p * form m A B p * electronPropagator m 0 p =
      (delta m (dot p p) ^ 2)⁻¹ •
        form m (numeratorA m A B) (numeratorB m A B) p := by
  simp only [electronPropagator_zero_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, delta, ← pow_two, ← inv_pow]
  congr 1
  simp only [form, numeratorA, numeratorB, delta, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Dirac.slash_mul_slash, smul_smul]
  push_cast
  module

private theorem delta_deriv (m : ℝ) : HasDerivAt (delta m) 1 (-m^2) := by
  exact ((hasDerivAt_id' (-m^2)).add_const (m^2)).ofReal_comp.congr_deriv (by norm_num)

private theorem numerator_deriv {m : ℝ} {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2)) :
    HasDerivAt (numeratorA m A B)
      (-A (-m^2) - 2 * (m : ℂ)^2 * (deriv B (-m^2) - deriv A (-m^2))) (-m^2) := by
  have h₁ := (delta_deriv m).neg.mul ha.differentiableAt.hasDerivAt
  have h₂ := (hb.differentiableAt.hasDerivAt.sub ha.differentiableAt.hasDerivAt).const_mul
    (2 * (m : ℂ)^2)
  convert h₁.sub h₂ using 1
  · rfl
  · simp [delta]

private theorem shell_deriv {m : ℝ} {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2)) :
    HasDerivAt (shellFun A B m)
      (A (-m^2) + 2 * (m : ℂ)^2 * (deriv B (-m^2) - deriv A (-m^2))) (-m) := by
  have hz : HasDerivAt (fun z : ℝ => -z^2) (2*m) (-m) := by
    convert ((hasDerivAt_id' (-m)).pow 2).neg using 1
    ring
  have hv : (fun z : ℝ => -z^2) (-m) = -m^2 := by ring
  rw [← hv] at ha hb
  have hA := ha.differentiableAt.hasDerivAt.scomp (-m) (h := fun z : ℝ => -z^2) hz
  have hB := hb.differentiableAt.hasDerivAt.scomp (-m) (h := fun z : ℝ => -z^2) hz
  have hid : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 (-m) := by
    simpa using (hasDerivAt_id' (-m)).ofReal_comp
  have h := (hA.mul hid).add (hB.mul_const (m : ℂ))
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, hv, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_neg, mul_one]
    ring

private theorem numerator_zero_iff {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2)) :
    (shellFun A B m (-m) = 0 ∧ HasDerivAt (shellFun A B m) 0 (-m)) ↔
      (numeratorA m A B (-m^2) = 0 ∧ HasDerivAt (numeratorA m A B) 0 (-m^2)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN := numerator_deriv ha hb
  have hS := shell_deriv ha hb
  have hmag : shellFun A B m (-m) = (m : ℂ) * (B (-m^2) - A (-m^2)) := by
    simp [shellFun]
    ring
  have hnum : numeratorA m A B (-m^2) =
      (-2 * (m : ℂ)^2) * (B (-m^2) - A (-m^2)) := by
    simp [numeratorA, delta]
  have hne : (-2 * (m : ℂ)^2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hm')
  simp only [hmag, hnum, mul_eq_zero, hm', hne, false_or]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨h, hN.congr_deriv ?_⟩
    linear_combination -hS.unique hd
  · rintro ⟨h, hd⟩
    refine ⟨h, hS.congr_deriv ?_⟩
    linear_combination -hN.unique hd

private theorem analytic_numerator {m s : ℝ} {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A s) (hb : AnalyticAt ℝ B s) :
    AnalyticAt ℝ (numeratorA m A B) s := by
  have hd : AnalyticAt ℝ (delta m) s :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  exact (hd.neg.mul ha).sub (analyticAt_const.mul (hb.sub ha))

private theorem numerator_factor {m : ℝ} {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2))
    (h0 : numeratorA m A B (-m^2) = 0)
    (h1 : HasDerivAt (numeratorA m A B) 0 (-m^2)) :
    ∃ u : ℝ → ℂ, AnalyticAt ℝ u (-m^2) ∧
      ∀ᶠ s in 𝓝 (-m^2), numeratorA m A B s = delta m s ^ 2 * u s := by
  have hn := analytic_numerator (m := m) ha hb
  have ho : (2 : ℕ) ≤ analyticOrderAt (numeratorA m A B) (-m^2) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hn]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1.deriv
  obtain ⟨u, hu, he⟩ := (natCast_le_analyticOrderAt hn).mp ho
  refine ⟨u, hu, ?_⟩
  filter_upwards [he] with s hs
  simpa [delta, sub_neg_eq_add, Complex.real_smul, Complex.ofReal_pow] using hs

private theorem numerator_factors {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2))
    (h0 : numeratorA m A B (-m^2) = 0)
    (h1 : HasDerivAt (numeratorA m A B) 0 (-m^2)) :
    ∃ u v : ℝ → ℂ, AnalyticAt ℝ u (-m^2) ∧ AnalyticAt ℝ v (-m^2) ∧
      ∀ᶠ s in 𝓝 (-m^2), numeratorA m A B s = delta m s ^ 2 * u s ∧
        numeratorB m A B s = delta m s ^ 2 * v s := by
  obtain ⟨u, hu, he⟩ := numerator_factor ha hb h0 h1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let v (s : ℝ) := -u s + (delta m s * u s + A s) / (2 * (m : ℂ)^2)
  have hv : AnalyticAt ℝ v (-m^2) := by
    have hd : AnalyticAt ℝ (delta m) (-m^2) :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.add analyticAt_const)
    exact hu.neg.add (((hd.mul hu).add ha).div_const)
  have he' : ∀ᶠ s in 𝓝 (-m^2), numeratorA m A B s = delta m s ^ 2 * u s ∧
      numeratorB m A B s = delta m s ^ 2 * v s := by
    filter_upwards [he] with s hs
    refine ⟨hs, ?_⟩
    have hC : 2 * (m : ℂ)^2 * (B s - A s) =
        -delta m s ^ 2 * u s - delta m s * A s := by
      unfold numeratorA at hs
      linear_combination -hs
    dsimp [v, numeratorB]
    rw [hs]
    field_simp
    linear_combination -delta m s * hC
  exact ⟨u, v, hu, hv, he'⟩

private theorem forward_insertion {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2))
    (h0 : numeratorA m A B (-m^2) = 0)
    (h1 : HasDerivAt (numeratorA m A B) 0 (-m^2)) :
    RegularAtShell m (fun p => electronPropagator m 0 p * form m A B p *
      electronPropagator m 0 p) := by
  obtain ⟨u, v, hu, hv, he'⟩ := numerator_factors hm ha hb h0 h1
  intro p hp
  refine ⟨form m u v, analytic_form (m := m) (a := u) (b := v) (p := p)
    (by rwa [hp]) (by rwa [hp]), ?_⟩
  have hc := (analytic_dot p).continuousAt.tendsto
  rw [hp] at hc
  filter_upwards [hc.eventually he'] with q hq hne
  have hd : delta m (dot q q) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    intro h
    apply hne
    linarith)
  rw [numerator_identity m A B q, form, form, hq.1, hq.2, smul_add,
    smul_smul, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero 2 hd)]
  rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hd)]

private theorem backward_insertion {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2))
    (h : RegularAtShell m (fun p => electronPropagator m 0 p * form m A B p *
      electronPropagator m 0 p)) :
    numeratorA m A B (-m^2) = 0 ∧ HasDerivAt (numeratorA m A B) 0 (-m^2) := by
  obtain ⟨G, hG, he⟩ := h (axis (-m^2)) (axis_sq _)
  have hh (i j : Fin 4) : AnalyticAt ℝ (fun s => G (axis s) i j) (-m^2) :=
    (hG i j).comp (f := axis) (analytic_axis _)
  have ht : AnalyticAt ℝ (coeffA G) (-m^2) := by
    unfold coeffA trace
    apply AnalyticAt.div_const
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    change AnalyticAt ℝ (fun s => ∑ j : Fin 4, slash ray i j * G (axis s) j i) (-m^2)
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hh j i)
  have haxis := (analytic_axis (-m^2)).continuousAt.tendsto
  have he' : numeratorA m A B =ᶠ[𝓝[≠] (-m^2)]
      (fun s => delta m s ^ 2 * coeffA G s) := by
    filter_upwards [(haxis.eventually he).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with s hs hne
    have hn : dot (axis s) (axis s) ≠ -m^2 := by simpa [axis_sq] using hne
    have hd : delta m s ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      intro h
      apply hn
      rw [axis_sq]
      linarith)
    have hform : G (axis s) =
        form m (fun t => (delta m t ^ 2)⁻¹ * numeratorA m A B t)
          (fun t => (delta m t ^ 2)⁻¹ * numeratorB m A B t) (axis s) := by
      rw [← hs hn, numerator_identity m A B _]
      simp only [form, smul_add, smul_smul, mul_assoc]
    have hc := (read_coeffs hm hform).1
    rw [hc, mul_inv_cancel_left₀ (pow_ne_zero 2 hd)]
  have hd : HasDerivAt (fun s => delta m s ^ 2 * coeffA G s) 0 (-m^2) := by
    convert ((delta_deriv m).pow 2).mul ht.differentiableAt.hasDerivAt using 1
    simp [delta]
  have hn := analytic_numerator (m := m) ha hb
  have hv : numeratorA m A B (-m^2) = (delta m (-m^2))^2 * coeffA G (-m^2) :=
    tendsto_nhds_unique_of_eventuallyEq hn.continuousAt.continuousWithinAt
      hd.continuousAt.continuousWithinAt he'
  refine ⟨by simpa [delta] using hv, hd.congr_of_eventuallyEq ?_⟩
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE he' hv

/-- For analytic electron form factors, the value and derivative on the mass shell vanish
exactly when the first propagator correction has an analytic continuation through every shell
momentum. Thus the correction has no pole on either branch. -/
theorem single_insertion_regular_iff {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2)) :
    (shellFun A B m (-m) = 0 ∧ HasDerivAt (shellFun A B m) 0 (-m)) ↔
      RegularAtShell m (fun p => electronPropagator m 0 p * form m A B p *
        electronPropagator m 0 p) := by
  rw [numerator_zero_iff hm ha hb]
  exact ⟨fun h => forward_insertion hm ha hb h.1 h.2, backward_insertion hm ha hb⟩


/-- The two on-shell conditions on the eigenvalue of an analytic self-energy,
written directly as equations for the two invariant form factors. -/
theorem electron_shell_conditions {m : ℝ} (hm : 0 < m) {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2)) :
    (shellFun A B m (-m) = 0 ∧ HasDerivAt (shellFun A B m) 0 (-m)) ↔
      A (-m^2) = B (-m^2) ∧
        A (-m^2) + ((2 * m^2 : ℝ) : ℂ) * (deriv B (-m^2) - deriv A (-m^2)) = 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hS := shell_deriv ha hb
  have hmag : shellFun A B m (-m) = (m : ℂ) * (B (-m^2) - A (-m^2)) := by
    simp [shellFun]
    ring
  rw [hmag, mul_eq_zero]
  simp only [hm', false_or, sub_eq_zero, eq_comm (a := B (-m^2)), Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨h, hS.unique hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨h, hS.congr_deriv hd⟩

/-- The two on-shell conditions imply an analytic double zero of the self-energy
as a function of the slashed-momentum eigenvalue at the physical mass. -/
theorem electron_shell_double_zero {m : ℝ} {A B : ℝ → ℂ}
    (ha : AnalyticAt ℝ A (-m^2)) (hb : AnalyticAt ℝ B (-m^2))
    (h0 : shellFun A B m (-m) = 0) (h1 : HasDerivAt (shellFun A B m) 0 (-m)) :
    ∃ H : ℝ → ℂ, AnalyticAt ℝ H (-m) ∧ ∀ᶠ z in 𝓝 (-m),
      shellFun A B m z = ((z + m : ℝ) : ℂ)^2 * H z := by
  have hz : AnalyticAt ℝ (fun z : ℝ => -z^2) (-m) := (analyticAt_id.pow 2).neg
  have hv : (fun z : ℝ => -z^2) (-m) = -m^2 := by ring
  rw [← hv] at ha hb
  have hA := ha.comp (f := fun z : ℝ => -z^2) hz
  have hB := hb.comp (f := fun z : ℝ => -z^2) hz
  have h : AnalyticAt ℝ (shellFun A B m) (-m) :=
    (hA.mul (Complex.ofRealCLM.analyticAt _)).add (hB.mul analyticAt_const)
  have ho : (2 : ℕ) ≤ analyticOrderAt (shellFun A B m) (-m) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1.deriv
  obtain ⟨H, hH, he⟩ := (natCast_le_analyticOrderAt h).mp ho
  exact ⟨H, hH, by simpa [sub_neg_eq_add, Complex.real_smul, Complex.ofReal_pow] using he⟩

private theorem quotient_extension {m s : ℝ} {U u : ℝ → ℂ} (hU : AnalyticAt ℝ U s)
    (hu : AnalyticAt ℝ u (-m^2)) (he : ∀ᶠ t in 𝓝 (-m^2), U t = delta m t ^ 2 * u t) :
    AnalyticAt ℝ (fun t => if t = -m^2 then u t else (delta m t ^ 2)⁻¹ * U t) s := by
  by_cases hs : s = -m^2
  · subst s
    apply hu.congr
    filter_upwards [he] with t ht
    by_cases h : t = -m^2
    · simp [h]
    · have hd : delta m t ≠ 0 := Complex.ofReal_ne_zero.mpr (by
        intro h'
        apply h
        linarith)
      rw [ite_eq_right h, ht, inv_mul_cancel_left₀ (pow_ne_zero 2 hd)]
  · have hd : delta m s ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      intro h'
      apply hs
      linarith)
    have hδ : AnalyticAt ℝ (delta m) s :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.add analyticAt_const)
    have hq : AnalyticAt ℝ (fun t => (delta m t ^ 2)⁻¹ * U t) s :=
      ((hδ.pow 2).inv (pow_ne_zero 2 hd)).mul hU
    apply hq.congr
    filter_upwards [eventually_ne_nhds hs] with t ht
    simp [ht]

/-- For analytic form factors on a region containing the shell, the first propagator
correction has a single analytic continuation throughout that region when the two
on-shell conditions hold. -/
theorem insertion_extension {m : ℝ} (hm : 0 < m) {J : Set ℝ} (hJ : -m^2 ∈ J)
    {A B : ℝ → ℂ} (ha : AnalyticOnNhd ℝ A J) (hb : AnalyticOnNhd ℝ B J)
    (h0 : shellFun A B m (-m) = 0) (h1 : HasDerivAt (shellFun A B m) 0 (-m)) :
    ∃ F : Vec → SpinMatrix,
      (∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) {p | dot p p ∈ J}) ∧
      ∀ p, dot p p ∈ J → dot p p ≠ -m^2 →
        F p = electronPropagator m 0 p * form m A B p * electronPropagator m 0 p := by
  have h := (numerator_zero_iff hm (ha _ hJ) (hb _ hJ)).mp ⟨h0, h1⟩
  obtain ⟨u, v, hu, hv, he⟩ := numerator_factors hm (ha _ hJ) (hb _ hJ) h.1 h.2
  let a (t : ℝ) := if t = -m^2 then u t else (delta m t ^ 2)⁻¹ * numeratorA m A B t
  let b (t : ℝ) := if t = -m^2 then v t else (delta m t ^ 2)⁻¹ * numeratorB m A B t
  have hA : AnalyticOnNhd ℝ a J := fun s hs =>
    quotient_extension (analytic_numerator (m := m) (ha s hs) (hb s hs)) hu
      (he.mono fun _ h => h.1)
  have hB : AnalyticOnNhd ℝ b J := by
    intro s hs
    have hd : AnalyticAt ℝ (delta m) s :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.add analyticAt_const)
    have hN : AnalyticAt ℝ (numeratorB m A B) s :=
      (analytic_numerator (m := m) (ha s hs) (hb s hs)).neg.sub
        (hd.mul ((hb s hs).sub (ha s hs)))
    exact quotient_extension hN hv (he.mono fun _ h => h.2)
  refine ⟨form m a b, fun i j p hp => analytic_form (hA _ hp) (hB _ hp) i j, ?_⟩
  intro p _ hp
  rw [numerator_identity]
  simp only [form, a, b, ite_eq_right hp, smul_add, smul_smul, mul_assoc]

/-- The corrections of degrees one, two and three in the Dyson expansion, with the
free propagator `(m - slash p)/(p²+m²)`. The formal variable counts powers of the
charge squared, and each self-energy already includes its own power of the charge. -/
def dysonCorrections (m : ℝ) (p : Vec) (sigma : Fin 3 → SpinMatrix) : Fin 3 → SpinMatrix :=
  let S := electronPropagator m 0 p
  ![S * sigma 0 * S,
    S * sigma 1 * S + S * sigma 0 * S * sigma 0 * S,
    S * sigma 2 * S + S * sigma 0 * S * sigma 1 * S +
      S * sigma 1 * S * sigma 0 * S + S * sigma 0 * S * sigma 0 * S * sigma 0 * S]

/-- The three coefficients of the propagator minus the free propagator are analytic
through the mass shell. This expresses the physical pole and unit residue order by order. -/
def ElectronUnitResidue (m : ℝ) (sigma : Fin 3 → Vec → SpinMatrix) : Prop :=
  ∀ j, RegularAtShell m (fun p => dysonCorrections m p (fun i => sigma i p) j)

/-- The single insertion of the indicated order of self-energy between two free propagators. -/
def singleInsertion (m : ℝ) (sigma : Fin 3 → Vec → SpinMatrix) (j : Fin 3) (p : Vec) : SpinMatrix :=
  electronPropagator m 0 p * sigma j p * electronPropagator m 0 p

private def combine (L : SpinMatrix) (F : Fin 3 → SpinMatrix) : Fin 3 → SpinMatrix :=
  ![F 0,
    F 1 + F 0 * L * F 0,
    F 2 + F 0 * L * F 1 + F 1 * L * F 0 + F 0 * L * F 0 * L * F 0]

private theorem dyson_combine {m : ℝ} {p : Vec} (hp : dot p p ≠ -m^2)
    (sigma : Fin 3 → Vec → SpinMatrix) (j : Fin 3) :
    dysonCorrections m p (fun i => sigma i p) j =
      combine (freeInverse m p) (fun i => singleInsertion m sigma i p) j := by
  let S := electronPropagator m 0 p
  let L := freeInverse m p
  have h : S * L = 1 := free_mul_inverse hp
  have join (X Y : SpinMatrix) : X * S * L * (S * Y * S) = X * S * Y * S := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S L (S * (Y * S)), h, Matrix.one_mul]
  fin_cases j
  · rfl
  · change S * sigma 1 p * S + S * sigma 0 p * S * sigma 0 p * S =
      S * sigma 1 p * S + (S * sigma 0 p * S) * L * (S * sigma 0 p * S)
    rw [join]
  · change S * sigma 2 p * S + S * sigma 0 p * S * sigma 1 p * S +
        S * sigma 1 p * S * sigma 0 p * S + S * sigma 0 p * S * sigma 0 p * S * sigma 0 p * S =
      S * sigma 2 p * S + (S * sigma 0 p * S) * L * (S * sigma 1 p * S) +
        (S * sigma 1 p * S) * L * (S * sigma 0 p * S) +
        (S * sigma 0 p * S) * L * (S * sigma 0 p * S) * L * (S * sigma 0 p * S)
    rw [join, join, join, join]

private theorem regular_add {m : ℝ} {F G : Vec → SpinMatrix}
    (hf : RegularAtShell m F) (hg : RegularAtShell m G) :
    RegularAtShell m (fun p => F p + G p) := by
  intro p hp
  obtain ⟨U, hu, he⟩ := hf p hp
  obtain ⟨V, hv, ht⟩ := hg p hp
  refine ⟨fun q => U q + V q, fun i j => (hu i j).add (hv i j), ?_⟩
  filter_upwards [he, ht] with q hq hq' hne
  rw [hq hne, hq' hne]

private theorem regular_sub {m : ℝ} {F G : Vec → SpinMatrix}
    (hf : RegularAtShell m F) (hg : RegularAtShell m G) :
    RegularAtShell m (fun p => F p - G p) := by
  intro p hp
  obtain ⟨U, hu, he⟩ := hf p hp
  obtain ⟨V, hv, ht⟩ := hg p hp
  refine ⟨fun q => U q - V q, fun i j => (hu i j).sub (hv i j), ?_⟩
  filter_upwards [he, ht] with q hq hq' hne
  rw [hq hne, hq' hne]

private theorem regular_mul {m : ℝ} {F G : Vec → SpinMatrix}
    (hf : RegularAtShell m F) (hg : RegularAtShell m G) :
    RegularAtShell m (fun p => F p * G p) := by
  intro p hp
  obtain ⟨U, hu, he⟩ := hf p hp
  obtain ⟨V, hv, ht⟩ := hg p hp
  refine ⟨fun q => U q * V q, analytic_matrix_mul hu hv, ?_⟩
  filter_upwards [he, ht] with q hq hq' hne
  rw [hq hne, hq' hne]

private theorem analytic_freeInverse (m : ℝ) (p : Vec) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => freeInverse m q i j) p :=
  analyticAt_const.add (analytic_slash p i j)

private theorem regular_freeInverse (m : ℝ) : RegularAtShell m (freeInverse m) :=
  fun p _ => ⟨freeInverse m, analytic_freeInverse m p, Eventually.of_forall fun _ _ => rfl⟩

/-- Regularity is unchanged if two matrix functions agree off shell in a neighborhood
of every on-shell momentum. -/
theorem regularAtShell_congr {m : ℝ} {F G : Vec → SpinMatrix}
    (h : ∀ p, dot p p = -m^2 → ∀ᶠ q in 𝓝 p, dot q q ≠ -m^2 → F q = G q) :
    RegularAtShell m F ↔ RegularAtShell m G := by
  constructor
  · intro hf p hp
    obtain ⟨U, hu, he⟩ := hf p hp
    refine ⟨U, hu, ?_⟩
    filter_upwards [h p hp, he] with q hq ht hn
    exact (hq hn).symm.trans (ht hn)
  · intro hg p hp
    obtain ⟨U, hu, he⟩ := hg p hp
    refine ⟨U, hu, ?_⟩
    filter_upwards [h p hp, he] with q hq ht hn
    exact (hq hn).trans (ht hn)

/-- Each of the three Dyson corrections is regular exactly when each individual
self-energy insertion between two free propagators is regular. -/
theorem dyson_regular_iff (m : ℝ) (sigma : Fin 3 → Vec → SpinMatrix) :
    ElectronUnitResidue m sigma ↔ ∀ j, RegularAtShell m (singleInsertion m sigma j) := by
  let F := singleInsertion m sigma
  let L := freeInverse m
  have hL : RegularAtShell m L := regular_freeInverse m
  have hc (j : Fin 3) : RegularAtShell m (fun p => dysonCorrections m p (fun i => sigma i p) j) ↔
      RegularAtShell m (fun p => combine (L p) (fun i => F i p) j) :=
    regularAtShell_congr (fun _ _ => Eventually.of_forall fun _ h => dyson_combine h sigma j)
  constructor
  · intro h
    have h0 : RegularAtShell m (F 0) := (hc 0).mp (h 0)
    have h1' : RegularAtShell m (fun p => F 1 p + F 0 p * L p * F 0 p) :=
      (hc 1).mp (h 1)
    have h1 : RegularAtShell m (F 1) := by
      have hh := regular_sub h1' (regular_mul (regular_mul h0 hL) h0)
      simpa only [add_sub_cancel_right] using hh
    have h2' : RegularAtShell m (fun p => F 2 p + F 0 p * L p * F 1 p +
        F 1 p * L p * F 0 p + F 0 p * L p * F 0 p * L p * F 0 p) :=
      (hc 2).mp (h 2)
    have h2 : RegularAtShell m (F 2) := by
      have ha := regular_mul (regular_mul h0 hL) h1
      have hb := regular_mul (regular_mul h1 hL) h0
      have hd := regular_mul (regular_mul (regular_mul (regular_mul h0 hL) h0) hL) h0
      simpa only [add_sub_cancel_right] using regular_sub (regular_sub (regular_sub h2' hd) hb) ha
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · intro h j
    apply (hc j).mpr
    fin_cases j
    · exact h 0
    · exact regular_add (h 1) (regular_mul (regular_mul (h 0) hL) (h 0))
    · exact regular_add (regular_add (regular_add (h 2)
        (regular_mul (regular_mul (h 0) hL) (h 1)))
        (regular_mul (regular_mul (h 1) hL) (h 0)))
        (regular_mul (regular_mul (regular_mul (regular_mul (h 0) hL) (h 0)) hL) (h 0))

/-- The Dyson corrections have analytic continuations on the entire specified region
if each single insertion has an analytic continuation there. -/
theorem dyson_extension (m : ℝ) (sigma F : Fin 3 → Vec → SpinMatrix) (J : Set Vec)
    (hF : ∀ j i k, AnalyticOnNhd ℝ (fun p => F j p i k) J)
    (he : ∀ p ∈ J, dot p p ≠ -m^2 → ∀ j, F j p = singleInsertion m sigma j p) :
    ∃ R : Fin 3 → Vec → SpinMatrix,
      (∀ j i k, AnalyticOnNhd ℝ (fun p => R j p i k) J) ∧
      ∀ p ∈ J, dot p p ≠ -m^2 → ∀ j,
        R j p = dysonCorrections m p (fun i => sigma i p) j := by
  refine ⟨fun j p => combine (freeInverse m p) (fun i => F i p) j, ?_, ?_⟩
  · intro j i k p hp
    have hL := analytic_freeInverse m p
    have h (j : Fin 3) (i k : Fin 4) := hF j i k p hp
    have h0 := analytic_matrix_mul (analytic_matrix_mul (h 0) hL) (h 0)
    have h1 := analytic_matrix_mul (analytic_matrix_mul (h 0) hL) (h 1)
    have h2 := analytic_matrix_mul (analytic_matrix_mul (h 1) hL) (h 0)
    have h3 := analytic_matrix_mul (analytic_matrix_mul h0 hL) (h 0)
    fin_cases j
    · exact h 0 i k
    · exact (h 1 i k).add (h0 i k)
    · exact (((h 2 i k).add (h1 i k)).add (h2 i k)).add (h3 i k)
  · intro p hp hn j
    rw [dyson_combine hn]
    simp only [he p hp hn]

end

end QED.GradedProof.Bridge

end
