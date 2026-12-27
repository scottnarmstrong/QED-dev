/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopFive
public import QED.FourLoop.SetFour.LoopGaussB

/-!
# Group IV(b): the inner photon at a fixed parameter, renormalized

The momentum `l` of the inner photon is integrated with the weight `exp (-s l²) / (4 π²)` before
the momentum `L` of the loop. Three pieces remain in a loop with five sites:

* `selfRen s p`: the self-energy without its terms `fieldLoop s * (1 + p̸) + massLoop s`;
* `vertRen s μ p p'`: the vertex correction without its value at zero momenta;
* `pairE s μ σ p q r`: the inner photon around two sites, without subtraction.

The terms with `fieldLoop` cancel between the five lines and the five sites. `massLoop s` is left,
and the counterterm `massOne s` is subtracted from it: `massRen`.

* `radFive`: the sum over the fifteen places of the inner photon and the five mass insertions, for
  a loop with the sites `γ (m 0), …, γ (m 4)` and the line momenta `P 0, …, P 4`;
* `wordSite`, `wordMom`, `wordCoeff`: the sites, the line momenta without `L` and the coefficient
  of the loop with the order `i` of the photons and the derivative on the line `t`;
* `radRing`: the sum over these loops.

These are definitions only.
-/

@[expose] public section

open MeasureTheory
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The pieces -/

/-- The integral over the momentum of the inner photon, entry by entry. -/
noncomputable def innerMean (s : ℝ) (F : E4 → Mat) : Mat := Matrix.of fun i j =>
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ l : E4, (gaussE s l : ℂ) * F l i j

/-- The coefficient of `1 + p̸` in the self-energy at zero momentum. -/
noncomputable def fieldLoop (s : ℝ) : ℝ :=
  -((4 * Real.pi ^ 2)⁻¹ * ∫ l : E4, gaussE s l * ((sqE l + 2) / (sqE l + 1) ^ 2))

/-- The coefficient of the unit matrix in the self-energy at zero momentum, next to `1 + p̸`. -/
noncomputable def massLoop (s : ℝ) : ℝ :=
  -((4 * Real.pi ^ 2)⁻¹ * ∫ l : E4, gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2))

/-- The self-energy at the momentum `p` without its terms at zero momentum. -/
noncomputable def selfRen (s : ℝ) (p : E4) : Mat :=
  innerMean s (selfE p) - (fieldLoop s : ℂ) • (1 + slashE (castE p)) - (massLoop s : ℂ) • 1

/-- The correction of the vertex `γ_μ` between the momenta `p` and `p'` without its value at zero
momenta. -/
noncomputable def vertRen (s : ℝ) (μ : Fin 4) (p p' : E4) : Mat :=
  innerMean s (vertE (gammaE μ) p p') + (fieldLoop s : ℂ) • gammaE μ

/-- The inner photon around the vertices `γ_μ` and `γ_σ`. -/
noncomputable def pairE (s : ℝ) (μ σ : Fin 4) (p q r : E4) : Mat := innerMean s fun l =>
  ∑ ν, gammaE ν * propE (p + l) * gammaE μ * propE (q + l) * gammaE σ * propE (r + l) * gammaE ν

/-- The mass insertion that is left after renormalization. -/
noncomputable def massRen (s : ℝ) : ℝ := massLoop s - massOne s

/-! ### The loop with five sites -/

/-- The renormalized self-energy on the line `j`. -/
noncomputable def selfRad (s : ℝ) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (j : Fin 5) : ℂ :=
  five (fun i => gammaE (m i))
    (Function.update (props P) j (propE (P j) * selfRen s (P j) * propE (P j)))

/-- The renormalized vertex correction at the site `j`. -/
noncomputable def vertRad (s : ℝ) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (j : Fin 5) : ℂ :=
  five (Function.update (fun i => gammaE (m i)) j (vertRen s (m j) (P (j - 1)) (P j))) (props P)

/-- The inner photon around the sites `j` and `j + 1`. Its matrix stands at the site `j`; the line
`j` and the site `j + 1` have the unit matrix. -/
noncomputable def pairRad (s : ℝ) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (j : Fin 5) : ℂ :=
  five (Function.update (Function.update (fun i => gammaE (m i)) j
    (pairE s (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1)))) (j + 1) 1)
    (Function.update (props P) j 1)

/-- **The renormalized loop with five sites** at the parameter `s`. -/
noncomputable def radFive (s : ℝ) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) : ℂ :=
  ∑ j, (selfRad s m P j + vertRad s m P j + pairRad s m P j) +
    (massRen s : ℂ) * massFive (fun i => gammaE (m i)) P

/-! ### The loops of the group -/

/-- The momenta of the photons `0`, `1`, `2`, which leave the loop. -/
def outMom (k₁ k₃ : E4) : Fin 3 → E4 := ![k₁, k₃ - k₁, -k₃]

/-- The momentum, without `L`, of the line `t` of the loop with four sites and the order `i`: the
photons at the later sites are still to be emitted. -/
def baseMom (i : Fin 6) (k₁ k₃ : E4) (t : Fin 4) : E4 :=
  -∑ r : Fin 3, if t.val ≤ r.val then outMom k₁ k₃ (source i r) else 0

/-- The five sites: the external photon, the photons in the order `i`, and `γ_ρ` on the line
`t`. -/
def wordSite (i : Fin 6) (t : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Fin 5 → Fin 4 :=
  Fin.insertNth (α := fun _ => Fin 4) t.succ ρ (Fin.cons u fun r => a (source i r))

/-- The momenta of the five lines, without `L`. The line `t` occurs twice. -/
def wordMom (i : Fin 6) (t : Fin 4) (k₁ k₃ : E4) (j : Fin 5) : E4 :=
  baseMom i k₁ k₃ (t.predAbove j)

/-- The line `t` contains the external momentum if it comes before the photon `2`. -/
def wordCoeff (i : Fin 6) (t : Fin 4) : ℂ := if ∃ r, source i r = 2 ∧ t.val ≤ r.val then 1 else 0

/-- **The renormalized integrand of the loop momentum** at the parameter `s` of the inner
photon. -/
noncomputable def radRing (s : ℝ) (k₁ k₃ L : E4) : SoftTensor := fun a u ρ =>
  ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
    radFive s (wordSite i t a u ρ) fun j => L + wordMom i t k₁ k₃ j

end QED.FourLoop.LoopB

end
