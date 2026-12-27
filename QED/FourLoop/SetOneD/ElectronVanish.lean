/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLeg
public import QED.FourLoop.SetOneD.ElectronZero
public import QED.FourLoop.SetOneD.TraceComponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops at zero external momentum

`tensor_jet`: at fixed positive photon parameters every component of the loops is differentiable
near zero external momentum and twice differentiable at zero. `vanishStatement`: the loops vanish at
zero external momentum. The component along the external momentum vanishes at every momentum that is
not zero, hence also at zero, where all four components agree up to the sign of the metric.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.OrderNine QED.PowerCounting
open QED.Numerical.Level

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n r : ℕ} {X : Params}

theorem jet_family {a : Fin 4} {G : Vec × (Fin n → Vec) → ℝ} {t : Fin n → ℝ}
    (h : Family volume (fun (p : Vec × (Fin n → Vec)) z => loopZ a X n r z p) G (1 / 4))
    (hG : Integrable fun p : Vec × (Fin n → Vec) =>
      Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) * G p) :
    ∃ c, Jet (loopTensorAt a X n r t) c := by
  have hc : Continuous fun p : Vec × (Fin n → Vec) =>
      Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) := by fun_prop
  have hj := (h.mul_left hc.aestronglyMeasurable fun _ => (Real.exp_pos _).le).jet hG
  have e : loopTensorAt a X n r t = fun κ : ℝ =>
      -((n.factorial : ℝ) * (4 * Real.pi ^ 2) ^ (n + 1))⁻¹ * (∫ p : Vec × (Fin n → Vec),
        ((Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) : ℝ) : ℂ) * loopZ a X n r κ p).re := by
    funext κ
    simp only [loopTensorAt, loopIntegrand_eq]
  rw [e]
  exact ⟨_, hj.const_mul _⟩

theorem photon_jet (hX : Regulated X) (a : Fin 4)
    (h : ∀ l ∈ loopWords n r, (∀ i, Opens l i) ∧
      4 < ((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8)) (hn : (n : ℝ) ≤ 8) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) : ∃ c, Jet (loopTensorAt a X n r t) c := by
  refine jet_family (loopZ_family hX a) ?_
  choose C hC hp using fun i => Electron.photon_le (ht i)
  have h1 : Integrable fun p : Vec × (Fin n → Vec) =>
      (∏ i, C i) * ((∏ i, decay (p.2 i) ^ 4) * loopMajor X n r p) := by
    refine Integrable.const_mul ?_ _
    simp only [loopMajor, Finset.mul_sum]
    refine integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun l hl => ?_
    refine ((majorant (h l hl).1 (h l hl).2 hn).const_mul
      (|(flavors X).coeff f| * relMass X f ^ r * traceBound n (relMass X f) l)).congr
        (ae_of_all _ fun p => ?_)
    ring
  have h0 (p : Vec × (Fin n → Vec)) : 0 ≤ loopMajor X n r p :=
    (loopZ_family (r := r) hX 0).nonneg p
  have hc : Continuous fun p : Vec × (Fin n → Vec) =>
      Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) := by fun_prop
  refine h1.mono' (hc.mul (loopMajor_cont X n r)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (h0 p), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 p)
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => hp i _

theorem free_jet (hX : Regulated X) (a : Fin 4) (hr : r = 1 ∨ r = 2) (t : Fin 0 → ℝ) :
    ∃ c, Jet (loopTensorAt a X 0 r t) c := by
  have ht : t = ![] := Subsingleton.elim _ _
  rw [ht]
  exact ⟨_, (no_photon_jet hX a hr).2⟩

/-- **The loops are twice differentiable at zero external momentum**, at all positive photon
parameters. -/
theorem tensor_jet (hX : Regulated X) (a : Fin 4) (h : (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)])
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : ∃ c, Jet (loopTensorAt a X n r t) c := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact photon_jet hX a words_two (by norm_num) ht
  · exact photon_jet hX a words_one (by norm_num) ht
  · exact free_jet hX a (.inl rfl) t
  · exact free_jet hX a (.inr rfl) t

theorem tensor_cont (hX : Regulated X) (a : Fin 4) (h : (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)])
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : ContinuousAt (loopTensorAt a X n r t) 0 := by
  obtain ⟨_, _, h1, _⟩ := tensor_jet hX a h ht
  exact h1.self_of_nhds.continuousAt

/-- **The loops vanish at zero external momentum.** -/
theorem Electron.vanishStatement : Electron.VanishStatement := by
  intro X hX n r h t ht
  rw [← loopTensorAt_two, ← Trace.component_zero]
  refine tendsto_nhds_unique
    ((tensor_cont hX 1 h ht).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with κ hκ using (leg_vanishes hX h ht hκ).symm

end

end QED.FourLoop.QuenchedLoop
end
