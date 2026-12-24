/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLinks
public import QED.ThreeLoopE.SetECtBridge
public import QED.ThreeLoopE.SetEF3aBareVal
public import QED.ThreeLoopE.SetEF3bBareVal
public import QED.ThreeLoopE.SetEF3dBareVal
import QED.ThreeLoopE.SetEF3dTerm
public import QED.ThreeLoopE.SetEF3gBareVal
public import QED.ThreeLoopE.SetEF3hBareTarget
public import QED.ThreeLoopE.SetEF3iBareVal
public import QED.ThreeLoopE.SetEF3jBareVal

/-!
# The comparison of the two schemes from one dominated density (conditional)
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.DimReg QED.DimReg.DilVal QED.Algebra.IBPCert QED.ThreeLoopE QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetEThree QED.ChainProof.SetECtProj
open QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossDom

/-! ### The density -/

/-- A density integrated over the electron parameters. -/
noncomputable def eInt {q : ℕ} (f : (Fin (3 + q) → ℝ) → ℂ) (a : Fin 3 → ℝ) : ℂ :=
  ∫ y in orth (Fin q), f (Fin.append a y)

/-- **The bare densities of the ten families** in the photon parameters, with `1 / ∏ Γ(νᵢ)`. As in
`aSetE`, f3e is f3b and f3f is f3d. -/
noncomputable def bareRho (d : ℂ) : Fin 10 → (Fin 3 → ℝ) → ℂ :=
  let b := fun a => 1 / 2 * eInt (q := 4) (bTerm .one false d) a
  let e := eInt (q := 5) (dTerm .one d)
  ![eInt (q := 5) (aTerm .one d), b, eInt (q := 5) (cBare d), e, b, e,
    fun a => 1 / 2 * eInt (q := 4) (fgTerm .one d) a,
    fun a => 1 / 6 * eInt (q := 3) (fhBare d) a,
    fun a => 1 / 2 * eInt (q := 4) (iTerm .one false d) a,
    fun a => 1 / 4 * eInt (q := 3) (jBare d) a]

/-- The mean over the names of the three photons. -/
noncomputable def photonSym (g : (Fin 3 → ℝ) → ℂ) (a : Fin 3 → ℝ) : ℂ :=
  1 / 6 * ∑ s : Equiv.Perm (Fin 3), g (a ∘ s)

/-- **The density `B_d`**: the mean over the photon names of the ten bare densities plus the
counterterm density `ct d`, which contains the factor `8 (d - 1) (d - 2)` of the projector. -/
noncomputable def crossB (ct : ℂ → (Fin 3 → ℝ) → ℂ) (d : ℂ) : (Fin 3 → ℝ) → ℂ :=
  photonSym fun a => ∑ f, bareRho d f a + ct d a

/-- **The values of the ten bare densities** in dimension `d`, in the normalization of the
certificates. `vc` stands for the value of f3c. -/
noncomputable def bareVal (vc : ℂ → ℂ) (d : ℂ) : Fin 10 → ℂ :=
  let b := setETargetValue f3b f3bTarget f3bVal d
  let e := setETargetValue f3d f3dTarget f3dVal d
  ![setETargetValue f3a f3aTarget f3aVal d, b, vc d, e, b, e,
    setETargetValue f3g f3gTarget f3gVal d, setETargetValue f3h f3hTarget f3hVal d,
    setETargetValue f3i f3iTarget f3iVal d, setETargetValue f3j f3jTarget f3jVal d]

/-- **The data `dr`**: `setEConst d` times the value of the family, and for f3c (`2`) also the
counterterm `setECtDR d`. -/
noncomputable def crossDr (vc : ℂ → ℂ) (f : Fin 10) (d : ℂ) : ℂ :=
  setEConst d * (bareVal vc d f + if f = 2 then setECtDR d else 0)

/-! ### The hypotheses

None of the following four statements is proved in this file. -/

/-- **Hypothesis.** The regulator times the density `B` is integrable in all `n` parameters. -/
def RegInt (P₀ : Params) {n : ℕ} (B : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m →
    IntegrableOn (fun α => (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * B α) (posT n)

/-- **Hypothesis 1.** The bare densities at `d = 4` are integrable against the regulator, jointly in
the photon and electron parameters. -/
structure BareRegInt (P₀ : Params) : Prop where
  a : RegInt P₀ (aTerm .one 4)
  b : RegInt P₀ (bTerm .one false 4)
  c : RegInt P₀ (cBare 4)
  d : RegInt P₀ (dTerm .one 4)
  g : RegInt P₀ (fgTerm .one 4)
  h : RegInt P₀ (fhBare 4)
  i : RegInt P₀ (iTerm .one false 4)
  j : RegInt P₀ (jBare 4)

/-- **Hypotheses 2 and 3: `ct` is a counterterm density.** It contains the factor
`8 (d - 1) (d - 2)`, as `setECtDR` does, and it need not be symmetric in the photons. -/
structure IsCtDensity (P₀ : Params) (ct : ℂ → (Fin 3 → ℝ) → ℂ) : Prop where
  meas : ∀ d : ℝ, Measurable (ct d)
  /-- At `d = 4` it is integrable against the regulator. -/
  integrable : ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → IntegrableOn
    (fun a => (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ct 4 a) (orth (Fin 3))
  /-- The regulated integral at `d = 4` is the counterterm total of the model. -/
  model : ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (ctCoeff P₀ mγ Λ : ℂ) = setEConst 4 *
    ∫ a in orth (Fin 3), (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ct 4 a
  /-- For irrational `d > 4` its value is the counterterm in dimension `d`. -/
  value : ∀ d : ℝ, Irr (d : ℂ) → 4 < d → HasVal (ct d) (setECtDR d)

/-- **Hypothesis 4.** The bare density of f3c has the value `vc d` for irrational `d > 4`. -/
def HasValC (vc : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, Irr (d : ℂ) → 4 < d → HasVal (eInt (q := 5) (cBare d)) (vc d)

/-- **The hypothesis on `B_d`**: one integrable majorant for irrational `d ∈ (4, 4 + r)`, and
`B_d → B_4` at each point, for `d = 4 - 2 ε → 4` along `irrNearNeg`. -/
structure CrossDominated (ct : ℂ → (Fin 3 → ℝ) → ℂ) : Prop where
  dom : ∃ r > 0, ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧ ∀ d : ℝ, Irr (d : ℂ) →
    4 < d → d < 4 + r → ∀ a ∈ orth (Fin 3), ‖crossB ct d a‖ ≤ Q a
  cont : ∀ a ∈ orth (Fin 3), Tendsto (fun ε : ℂ => crossB ct (4 - 2 * ε) a) irrNearNeg
    (𝓝 (crossB ct 4 a))

end QED.ChainProof.SetECrossDom

end
