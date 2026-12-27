/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphRest

/-!
# Loop momenta which move with the transfer

`Integrand.reroute F w` is the integrand `F` in the loop momenta `ℓ s - t w s` with the transfer `t`
along the same axis. The rows, the offsets at rest and the masses of the lines stay, and the
coefficient of the transfer in the line `i` becomes `c i + ∑ s, row i s * w s`. So `w` can be chosen
such that chosen lines do not depend on the transfer.

* `reroute_c`: the new coefficients;
* `gap_reroute`: the admissible shifts of the energies stay;
* `entry_reroute`: the entries;
* `integral_reroute`, `integrable_reroute`: the energy-first integrals of the entries stay.
-/

@[expose] public section

open Complex MeasureTheory
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.ChainProof.SetECtProj

/-- The same lines in loop momenta which move with the transfer. -/
def QED.ChainProof.SetECtProj.ProjLines.reroute {L : ℕ} {ι : Type*} (S : ProjLines L ι)
    (w : Fin L → ℝ) : ProjLines L ι where
  row := S.row
  q := S.q
  c i := S.c i + ∑ s, (S.row i s : ℝ) * w s
  M := S.M

namespace QED.FourLoop.Ring

/-- The loop momenta moved by `t w` along the axis `a`. -/
def slide {L : ℕ} (w : Fin L → ℝ) (a : Fin 3) (t : ℂ) (v : Fin L → Fin 4 → ℂ) :
    Fin L → Fin 4 → ℂ := fun s μ => v s μ + t * w s * if μ = a.succ then 1 else 0

section Lines

variable {L : ℕ} {ι : Type*} (S : ProjLines L ι) (w : Fin L → ℝ)

theorem reroute_row (i : ι) : (S.reroute w).row i = S.row i := rfl

theorem reroute_q (i : ι) : (S.reroute w).q i = S.q i := rfl

theorem reroute_M (i : ι) : (S.reroute w).M i = S.M i := rfl

theorem reroute_c (i : ι) : (S.reroute w).c i = S.c i + ∑ s, (S.row i s : ℝ) * w s := rfl

theorem gap_reroute {b : Fin L → ℝ} : (S.reroute w).Gap b ↔ S.Gap b := Iff.rfl

theorem qx_reroute (a : Fin 3) (t : ℂ) (v : Fin L → Fin 4 → ℂ) (i : ι) :
    (S.reroute w).qx a t v i = S.qx a t (slide w a t v) i := by
  funext μ
  have e : ∑ s, (S.row i s : ℂ) * (t * w s * if μ = a.succ then 1 else 0) =
      t * ((∑ s, (S.row i s : ℝ) * w s : ℝ) : ℂ) * if μ = a.succ then 1 else 0 := by
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [ProjLines.qx, ProjLines.reroute, slide, mul_add, Finset.sum_add_distrib, e]
  push_cast
  ring

theorem den_reroute (a : Fin 3) (ε : ℝ) (t : ℂ) (v : Fin L → Fin 4 → ℂ) (i : ι) :
    (S.reroute w).den a ε t v i = S.den a ε t (slide w a t v) i := by
  rw [ProjLines.den, qx_reroute]
  rfl

end Lines

namespace Integrand

variable (F : Integrand) (w : Fin F.L → ℝ)

/-- **The integrand in loop momenta which move with the transfer.** -/
noncomputable def reroute : Integrand where
  L := F.L
  ι := F.ι
  lines := F.lines.reroute w
  deg := F.deg
  num a μ i j t v := F.num a μ i j t (slide w a t v)
  numer a μ i j := by
    obtain ⟨h, C, hC, hg⟩ := F.numer a μ i j
    refine ⟨fun x => ?_, C, hC, fun t v ht => ?_⟩
    · have e : AnalyticAt ℂ (fun x : ℂ × (Fin F.L → Fin 4 → ℂ) => (x.1, slide w a x.1 x.2)) x := by
        refine analyticAt_fst.prod (AnalyticAt.pi fun s => AnalyticAt.pi fun μ => ?_)
        have h1 : AnalyticAt ℂ (fun x : ℂ × (Fin F.L → Fin 4 → ℂ) => x.2 s μ) x :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin F.L => Fin 4 → ℂ) s).comp
              (ContinuousLinearMap.snd ℂ ℂ (Fin F.L → Fin 4 → ℂ)))).analyticAt x
        exact h1.add ((analyticAt_fst.mul analyticAt_const).mul analyticAt_const)
      exact AnalyticAt.comp (g := fun x : ℂ × (Fin F.L → Fin 4 → ℂ) => F.num a μ i j x.1 x.2)
        (f := fun x : ℂ × (Fin F.L → Fin 4 → ℂ) => (x.1, slide w a x.1 x.2)) (h _) e
    · simp only [qx_reroute]
      exact hg t _ ht
  power := F.power

theorem entry_reroute (a : Fin 3) (μ i j : Fin 4) (ε : ℝ) (t : ℂ) (v : Fin F.L → Fin 4 → ℂ) :
    (F.reroute w).entry a μ i j ε t v = F.entry a μ i j ε t (slide w a t v) := by
  simp only [entry, ProjLines.ratF]
  change _ * ∏ x, ((F.lines.reroute w).den a ε t v x)⁻¹ = _
  simp only [den_reroute]
  rfl

theorem gap_reroute {b : Fin F.L → ℝ} : (F.reroute w).lines.Gap b ↔ F.lines.Gap b := Iff.rfl

/-- The translation of the spatial loop momenta. -/
theorem slide_cons (a : Fin 3) (t : ℝ) (τ : Fin F.L → ℝ) (v : Fin F.L → Fin 3 → ℝ) :
    slide w a t (fun s ν => (((Fin.cons (τ s) (v s) : Fin 4 → ℝ) ν : ℝ) : ℂ)) = fun s ν =>
      (((Fin.cons (τ s) ((v + fun s j => t * w s * if j = a then 1 else 0) s) : Fin 4 → ℝ) ν : ℝ) :
        ℂ) := by
  funext s ν
  refine Fin.cases ?_ (fun j => ?_) ν
  · simp [slide, (Fin.succ_ne_zero a).symm]
  · by_cases h : j = a <;> simp [slide, h]

/-- The translation which belongs to the transfer `t`. -/
def drift (a : Fin 3) (t : ℝ) : Fin F.L → Fin 3 → ℝ := fun s j => t * w s * if j = a then 1 else 0

theorem entry_drift (a : Fin 3) (μ i j : Fin 4) (ε t : ℝ) (v : Fin F.L → Fin 3 → ℝ)
    (τ : Fin F.L → ℝ) : (F.reroute w).entry a μ i j ε t
      (fun s ν => (((Fin.cons (τ s) (v s) : Fin 4 → ℝ) ν : ℝ) : ℂ)) = F.entry a μ i j ε t
        fun s ν => (((Fin.cons (τ s) ((v + F.drift w a t) s) : Fin 4 → ℝ) ν : ℝ) : ℂ) :=
  (F.entry_reroute w a μ i j ε t _).trans
    (congrArg (F.entry a μ i j ε t) (F.slide_cons w a t τ v))

theorem integrable_reroute (a : Fin 3) (μ i j : Fin 4) (ε t : ℝ)
    (h : jointEnergyFirstIntegrable F.L fun ℓ =>
      F.entry a μ i j ε t fun s ν => (ℓ s ν : ℂ)) :
    jointEnergyFirstIntegrable F.L fun ℓ =>
      (F.reroute w).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) :=
  ⟨fun v => (h.1 (v + F.drift w a t)).congr (.of_forall fun τ =>
      (F.entry_drift w a μ i j ε t v τ).symm),
    (h.2.comp_add_right (F.drift w a t)).congr (.of_forall fun v =>
      integral_congr_ae (.of_forall fun τ => (F.entry_drift w a μ i j ε t v τ).symm))⟩

/-- **The energy-first integral does not change.** -/
theorem integral_reroute (a : Fin 3) (μ i j : Fin 4) (ε t : ℝ) :
    (jointEnergyFirstIntegral F.L fun ℓ =>
      (F.reroute w).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ)) =
        jointEnergyFirstIntegral F.L fun ℓ => F.entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) :=
  (integral_congr_ae (.of_forall fun v => integral_congr_ae (.of_forall fun τ =>
    F.entry_drift w a μ i j ε t v τ))).trans
      (integral_add_right_eq_self (fun v : Fin F.L → Fin 3 → ℝ => ∫ τ : Fin F.L → ℝ,
        F.entry a μ i j ε t fun s ν => (((Fin.cons (τ s) (v s) : Fin 4 → ℝ) ν : ℝ) : ℂ))
        (F.drift w a t))

end Integrand

end QED.FourLoop.Ring

end
