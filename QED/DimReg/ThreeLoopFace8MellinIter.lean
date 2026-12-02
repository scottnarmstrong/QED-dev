/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFaceThm
import Mathlib.Data.List.Infix

/-!
# Iterated Mellin integration by parts on the positive orthant

A word of coordinates specifies the order of differentiation and the
corresponding exponent shifts. Full reciprocal Gamma normalization makes the
single-step formula composable, including repeated occurrences of the same
coordinate. This is the convergent-integral identity used before continuation
in the parameters on a face.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

/-- The Mellin weight in the positive orthant. -/
noncomputable def mellinWeightIter (ν : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∏ i, (x i : ℂ) ^ (ν i - 1)

/-- The exponent vector after one shift per occurrence in a word. -/
def mellinShiftIter (ν : Fin N → ℂ) (w : List (Fin N)) : Fin N → ℂ :=
  fun i => ν i + (w.count i : ℂ)

private theorem mellinShiftIter_append (ν : Fin N → ℂ) (w : List (Fin N)) (b : Fin N) :
    mellinShiftIter ν (w ++ [b]) =
      Function.update (mellinShiftIter ν w) b (mellinShiftIter ν w b + 1) := by
  funext i
  by_cases hi : i = b
  · subst i
    simp [mellinShiftIter, List.count_append, add_assoc]
  · simp [mellinShiftIter, hi, Ne.symm hi, List.count_append]

private theorem mellinWeightIter_update (ν : Fin N → ℂ) (x : Fin N → ℝ) (b : Fin N) (t : ℝ) :
    mellinWeightIter ν (Function.update x b t) =
      (t : ℂ) ^ (ν b - 1) * ∏ i ∈ Finset.univ.erase b, (x i : ℂ) ^ (ν i - 1) := by
  unfold mellinWeightIter
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem mellinWeightIter_update_exponent (ν : Fin N → ℂ) (b : Fin N)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    (x b : ℂ) * mellinWeightIter ν x =
      mellinWeightIter (Function.update ν b (ν b + 1)) x := by
  have hx0 : (x b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_posOrthant.mp hx b).ne'
  unfold mellinWeightIter
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (fun i => (x i : ℂ) ^ (Function.update ν b (ν b + 1) i - 1))
      (Finset.mem_univ b)]
  have he : ∏ i ∈ Finset.univ.erase b, (x i : ℂ) ^ (Function.update ν b (ν b + 1) i - 1) =
      ∏ i ∈ Finset.univ.erase b, (x i : ℂ) ^ (ν i - 1) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he, Function.update_self, show ν b + 1 - 1 = (ν b - 1) + 1 by ring,
    cpow_add _ _ hx0, cpow_one]
  ring

private theorem mellinWeightIter_step (ν : Fin N → ℂ) (b : Fin N)
    (f f' : (Fin N → ℝ) → ℂ)
    (hd : ∀ x ∈ posOrthant N,
      HasDerivAt (fun t => f (Function.update x b t)) (f' x) (x b))
    (hf : IntegrableOn (fun x => mellinWeightIter ν x * f x) (posOrthant N))
    (hf' : IntegrableOn (fun x => (x b : ℂ) * mellinWeightIter ν x * f' x) (posOrthant N)) :
    ν b * ∫ x in posOrthant N, mellinWeightIter ν x * f x =
      -∫ x in posOrthant N, (x b : ℂ) * mellinWeightIter ν x * f' x := by
  set φ : (Fin N → ℝ) → ℂ := fun x => (x b : ℂ) * mellinWeightIter ν x * f x
  set φ' : (Fin N → ℝ) → ℂ := fun x => ν b * (mellinWeightIter ν x * f x) +
    (x b : ℂ) * mellinWeightIter ν x * f' x
  have hder : ∀ x ∈ posOrthant N,
      HasDerivAt (fun t => φ (Function.update x b t)) (φ' x) (x b) := by
    intro x hx
    set R : ℂ := ∏ i ∈ Finset.univ.erase b, (x i : ℂ) ^ (ν i - 1)
    have hxb : (x b : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (mem_posOrthant.mp hx b)
    have hP := ((hasDerivAt_id (x b : ℂ)).cpow_const (c := ν b - 1) hxb).comp_ofReal
    have hI := (hasDerivAt_id (x b)).ofReal_comp
    have hmul := ((hI.fun_mul hP).mul_const R).fun_mul (hd x hx)
    have he : (fun t => φ (Function.update x b t)) = fun t : ℝ =>
        ((t : ℂ) * (t : ℂ) ^ (ν b - 1)) * R * f (Function.update x b t) := by
      funext t
      simp only [φ, mellinWeightIter_update, Function.update_self, R]
      ring
    have hpow : (x b : ℂ) ^ (ν b - 1) = (x b : ℂ) ^ (ν b - 1 - 1) * x b := by
      have hh := cpow_add (x := (x b : ℂ)) (ν b - 1 - 1) 1 (slitPlane_ne_zero hxb)
      rw [cpow_one, sub_add_cancel] at hh
      exact hh
    have hw : mellinWeightIter ν x = (x b : ℂ) ^ (ν b - 1) * R := by
      rw [← mellinWeightIter_update, Function.update_eq_self]
    rw [he]
    convert hmul using 1
    · rfl
    · simp only [φ', hw, id, ofReal_one, Function.update_eq_self]
      rw [hpow]
      ring
  have hφ' : IntegrableOn φ' (posOrthant N) := (hf.const_mul (ν b)).add hf'
  have hφ : IntegrableOn (fun x => (x b)⁻¹ • φ x) (posOrthant N) := by
    refine hf.congr_fun (fun x hx => ?_) (measurableSet_posOrthant N)
    have hxb0 : (x b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_posOrthant.mp hx b).ne'
    simp only [φ, Complex.real_smul, ofReal_inv]
    field_simp
  have h0 := integral_posOrthant_eq_zero_of_hasDerivAt b hder hφ' hφ
  simp only [φ'] at h0
  rw [integral_add (hf.const_mul _) hf', integral_const_mul] at h0
  linear_combination h0

private theorem mellinWeightIter_step_normalized (ν : Fin N → ℂ) (b : Fin N)
    (f f' : (Fin N → ℝ) → ℂ)
    (hd : ∀ x ∈ posOrthant N,
      HasDerivAt (fun t => f (Function.update x b t)) (f' x) (x b))
    (hf : IntegrableOn (fun x => mellinWeightIter ν x * f x) (posOrthant N))
    (hf' : IntegrableOn (fun x =>
      mellinWeightIter (Function.update ν b (ν b + 1)) x * f' x) (posOrthant N)) :
    (∏ i, (Gamma (ν i))⁻¹) * (∫ x in posOrthant N, mellinWeightIter ν x * f x) =
      -((∏ i, (Gamma (Function.update ν b (ν b + 1) i))⁻¹) *
        ∫ x in posOrthant N, mellinWeightIter (Function.update ν b (ν b + 1)) x * f' x) := by
  have ha : IntegrableOn (fun x => (x b : ℂ) * mellinWeightIter ν x * f' x) (posOrthant N) :=
    hf'.congr_fun (fun x hx => by rw [mellinWeightIter_update_exponent ν b hx])
      (measurableSet_posOrthant N)
  have he := mellinWeightIter_step ν b f f' hd hf ha
  have hI : ∫ x in posOrthant N, (x b : ℂ) * mellinWeightIter ν x * f' x =
      ∫ x in posOrthant N, mellinWeightIter (Function.update ν b (ν b + 1)) x * f' x :=
    setIntegral_congr_fun (measurableSet_posOrthant N) fun x hx => by
      rw [mellinWeightIter_update_exponent ν b hx]
  rw [hI] at he
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (fun i => (Gamma (Function.update ν b (ν b + 1) i))⁻¹)
      (Finset.mem_univ b)]
  have hr : ∏ i ∈ Finset.univ.erase b, (Gamma (Function.update ν b (ν b + 1) i))⁻¹ =
      ∏ i ∈ Finset.univ.erase b, (Gamma (ν i))⁻¹ :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hr, Function.update_self, ← TwoLoopSESector.mul_inv_Gamma_add_one]
  linear_combination
    ((Gamma (ν b + 1))⁻¹ * ∏ i ∈ Finset.univ.erase b, (Gamma (ν i))⁻¹) * he

/-- Iterate normalized Mellin integration by parts along a word of coordinates, assuming
integrability of the weighted derivative at each prefix. -/
theorem integral_mellinWeight_iterated (f : List (Fin N) → (Fin N → ℝ) → ℂ)
    (ν : Fin N → ℂ) (w : List (Fin N))
    (hd : ∀ u b, u ++ [b] <+: w → ∀ x ∈ posOrthant N,
      HasDerivAt (fun t => f u (Function.update x b t)) (f (u ++ [b]) x) (x b))
    (hi : ∀ u, u <+: w → IntegrableOn (fun x =>
      mellinWeightIter (mellinShiftIter ν u) x * f u x) (posOrthant N)) :
    (∏ i, (Gamma (ν i))⁻¹) * (∫ x in posOrthant N, mellinWeightIter ν x * f [] x) =
      (-1) ^ w.length * ((∏ i, (Gamma (mellinShiftIter ν w i))⁻¹) *
        ∫ x in posOrthant N, mellinWeightIter (mellinShiftIter ν w) x * f w x) := by
  induction w using List.reverseRecOn with
  | nil =>
    have he : mellinShiftIter ν [] = ν := by funext i; simp [mellinShiftIter]
    rw [he, List.length_nil, pow_zero, one_mul]
  | append_singleton w b ih =>
    have hw : w <+: w ++ [b] := ⟨[b], rfl⟩
    rw [ih (fun u c hp => hd u c (hp.trans hw)) (fun u hp => hi u (hp.trans hw))]
    have hLast := hi (w ++ [b]) List.prefix_rfl
    rw [mellinShiftIter_append] at hLast ⊢
    rw [mellinWeightIter_step_normalized (mellinShiftIter ν w) b (f w) (f (w ++ [b]))
      (hd w b List.prefix_rfl) (hi w hw) hLast, List.length_append, List.length_singleton, pow_succ]
    ring

end QED.DimReg.ThreeLoop
