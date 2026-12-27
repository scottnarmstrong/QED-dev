/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphInsideBC
public import QED.FourLoop.SetFour.GraphCounter
public import QED.FourLoop.SetFour.LinkValue

/-!
# The amplitudes of IV(b), IV(c), IV(d) with counterterms renormalized on shell

At admissible regulators and for counterterms that are renormalized on shell through order `e⁴`
(`lower P D`):

* `amplitudeIVb_law`, `amplitudeIVc_law`, `amplitudeIVd_law`: covariance, mirror symmetry and
  reality of the three amplitudes;
* `even_of_lower`, `d₁_eq_d₂_of_lower`: the level-`0` counterterms are the same for the electron and
  its regulator fermions, and `d₁ = d₂`;
* `countertermsB`, `countertermsC`: the splitting of the counterterms of `GraphCounter` under these
  conditions, at every `ε > 0`.
-/

@[expose] public section

open QED.WickModel
open QED.ChainPilot.Mixed (Ends)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.FourLoop.QuenchedLoop.Rows (unitMass massShift Even)
open QED.GradedProof.RPi4 (d₁_eq_d₂_of_renormalized leptonRep_idem)
open Complex

namespace QED.FourLoop.Ring

variable {P : Params} {D : Ct}

theorem amplitudeIVb_law (hp : Regulated P) (hd : lower P D) : Soft.Law amplitudeIVb P D := by
  rw [← shapeAmplitude_IVb, ← raw_IVb]
  exact Soft.job hp hd (by decide) (by decide)

theorem amplitudeIVc_law (hp : Regulated P) (hd : lower P D) : Soft.Law amplitudeIVc P D := by
  rw [← shapeAmplitude_IVc, ← raw_IVc]
  exact Soft.job hp hd (by decide) (by decide)

theorem amplitudeIVd_law (hp : Regulated P) (hd : lower P D) : Soft.Law amplitudeIVd P D := by
  rw [← shapeAmplitude_IVd, ← raw_IVd]
  exact Soft.job hp hd (by decide) (by decide)

theorem even_of_lower (hd : lower P D) : Even D := fun f =>
  (PowerCounting.uniform hd (flavors P) f 0 (by norm_num)).2

theorem mass_pos (hp : Regulated P) (f : Fields) : 0 < (flavors P).mass f := by
  have h₁ := hp.hm.trans hp.h₁
  have h₂ := hp.hm.trans hp.h₂
  have hm := hp.hm
  rcases f with f | ⟨f, -⟩
  · fin_cases f <;> assumption
  · exact f.elim0

theorem d₁_eq_d₂_of_lower (hp : Regulated P) (hd : lower P D) (f : Fields) :
    D.d₁ f 0 = D.d₂ f 0 :=
  d₁_eq_d₂_of_renormalized P (flavors P) D one_le_two hp.he (mass_pos hp) hp.hγ hp.hΛ
    leptonRep_idem hd f

/-- **The counterterms of IV(b)** at each place `v` of the loop. -/
theorem countertermsB (hp : Regulated P) (hd : lower P D) {ε : ℝ} (hε : 0 < ε) (i : Fin 6)
    (v : Fin 4) (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) :
    raw { P with ε } D (currentB i v) p' p t ℓ + raw { P with ε } D (massB i v) p' p t ℓ =
      massShift D * raw { P with ε } unitMass (massB i v) p' p t ℓ -
        I * ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * scalarB { P with ε } D i v p' p t ℓ :=
  raw_countertermsB (P := { P with ε }) hε.ne' (d₁_eq_d₂_of_lower hp hd) (even_of_lower hd) ..

/-- **The counterterms of IV(c)**, summed over the places on the open line. -/
theorem countertermsC (hp : Regulated P) (hd : lower P D) {ε : ℝ} (hε : 0 < ε) (i : Fin 6)
    (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) :
    ∑ v, raw { P with ε } D (currentC i v) p' p t ℓ +
        ∑ v, raw { P with ε } D (massC i v) p' p t ℓ =
      ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * raw { P with ε } D (plain i) p' p t ℓ +
        massShift D * ∑ v, raw { P with ε } unitMass (massC i v) p' p t ℓ -
        I * ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) *
          ∑ v, scalarC { P with ε } D i v p' p t ℓ :=
  raw_countertermsC (P := { P with ε }) hε.ne' (d₁_eq_d₂_of_lower hp hd _) ..

end QED.FourLoop.Ring

end
