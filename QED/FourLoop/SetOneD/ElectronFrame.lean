/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Assembly
public import QED.FourLoop.SetOneD.ElectronZero
public import QED.FourLoop.SetOneD.EuclideanForm
public import QED.FourLoop.SetOneD.ValuePhoton

/-!
# From majorants in all parameters to the removal of the photon regulators

The density of the polarization with a single closed loop is assumed to be a finite sum of
integrals over electron parameters. The integrands have majorants that are integrable over the
electron and the photon parameters together and do not depend on the photon regulators. This file
states what follows from it. It does not claim that such majorants exist.

* `MeasurableStatement`: the integrands of `SubtractedStatement` are jointly measurable
  (`measurableStatement`, ElectronMeasure.lean);
* `SplitStatement`: the density is the subtracted part with two photons plus the subtracted mass
  counterterms (`splitStatement`, ElectronMeasure.lean);
* `FrameStatement`: the regulated polarization is one integral over all parameters, its limit
  without photon regulators is the same integral without weights, and `ParameterForm` holds
  (`frameStatement`, ElectronRemoval.lean);
* `RayStatement`: bounds in all orderings of the parameters, with a positive exponent for every ray,
  give one integrable majorant (`rayStatement`, ElectronRays.lean).
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT)
open QED.FourLoop.QuenchedLoop.Euclid (pairWeight)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Measurability -/

/-- **Joint measurability in the photon parameters, the electron parameters and the external
momentum**, as a statement. The first part is for general rates and coefficients that depend on all
parameters. It is proved as `measurableStatement` in ElectronMeasure.lean. -/
def MeasurableStatement : Prop :=
  (∀ (A : Type) [MeasurableSpace A] (r : A → ℝ) (q : Fin 4 → A → ℝ), Measurable r →
    (∀ k, Measurable (q k)) →
      Measurable (fun p : ℝ × A => expCurve (r p.2) (fun k => q k p.2) (p.1 ^ 2)) ∧
      Measurable (fun a => expSlope (r a) (fun k => q k a)) ∧
      Measurable (fun p : ℝ × A => expRest (r p.2) (fun k => q k p.2) (p.1 ^ 2))) ∧
  ∀ X : Params,
    Measurable (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => twoSlope X p.1 p.2) ∧
    Measurable (fun p : ℝ × (Fin 2 → ℝ) × (Fin 6 → ℝ) => twoRest X p.2.1 p.1 p.2.2)

/-! ### The density -/

/-- A transverse component `T` at the momentum squared `s`, divided by `s`, minus its value at zero
momentum, as in `loopDensity`. -/
def subtracted (T : ℝ → ℝ) (s : ℝ) : ℝ := T √s / s - iteratedDeriv 2 T 0 / 2

/-- **The density as the part with two photons and the mass counterterms**, each subtracted by
itself, at positive photon parameters, as a statement. It is proved as `splitStatement` in
ElectronMeasure.lean. -/
def SplitStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ t ∈ quadrant, ∀ s, 0 < s → loopDensity X t s =
    (∫ α in posT 6, twoRest X ![t.1, t.2] √s α) / s +
      (massOne t.1 * subtracted (loopTensor X 1 1 ![t.2]) s +
        massOne t.2 * subtracted (loopTensor X 1 1 ![t.1]) s) / 2 +
      (massTwo t.1 t.2 + massTwo t.2 t.1) / 2 * subtracted (loopTensor X 0 1 ![]) s +
      massOne t.1 * massOne t.2 * subtracted (loopTensor X 0 2 ![]) s

/-! ### The frame -/

section Frame

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

/-- The parameters of the two photons and of `n` electron lines. -/
def allParams (n : ℕ) : Set ((ℝ × ℝ) × (Fin n → ℝ)) := quadrant ×ˢ posT n

/-- **A density `B` with majorants in all parameters**: it is a finite sum of integrals of `F i`
over the parameters of `m i` lines, and `F i` at the momentum squared `s` is bounded by
`C (1 + s) ^ r` times `G i`, which is integrable over all parameters. Single integrands need not
have a meaning of their own; only their sum is `B`. -/
structure Dominated (B : ℝ × ℝ → ℝ → ℝ) (F : (i : ι) → ℝ → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ)
    (G : (i : ι) → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ) (C r : ℝ) : Prop where
  power : r < 2
  meas : ∀ i s, 0 < s → Measurable (F i s)
  cont : ∀ i, ∀ᵐ p ∂volume.restrict (allParams (m i)), ContinuousOn (fun s => F i s p) (Ioi 0)
  major : ∀ i, IntegrableOn (G i) (allParams (m i))
  bound : ∀ i, ∀ᵐ p ∂volume.restrict (allParams (m i)), ∀ s, 0 < s →
    |F i s p| ≤ C * (1 + s) ^ r * G i p
  density : ∀ᵐ t ∂volume.restrict quadrant, ∀ s, 0 < s →
    B t s = ∑ i, ∫ α in posT (m i), F i s (t, α)

end Frame

/-- **From majorants to the polarization without photon regulators**, as a statement. If
`loopDensity X` has majorants in all parameters, then the regulated polarization is an integral over
all parameters, `decoupledPol` is the same integral without the photon weights and is a limit in the
usual sense, and the photon-parameter form holds at the regulators `X`. It is proved as
`frameStatement` in ElectronRemoval.lean. -/
def FrameStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ (ι : Type) [Fintype ι] (m : ι → ℕ)
    (F : (i : ι) → ℝ → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ)
    (G : (i : ι) → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ) (C r : ℝ), Dominated (loopDensity X) F G C r →
    (∀ a b, 0 < a → a < X.m → X.m < b → ∀ s, 0 < s →
      (∀ i, IntegrableOn (fun p => pairWeight (withPhoton X a b) p.1 * F i s p)
        (allParams (m i))) ∧
      regulatedPol (withPhoton X a b) s =
        ∑ i, ∫ p in allParams (m i), pairWeight (withPhoton X a b) p.1 * F i s p) ∧
    (∀ s, 0 < s → (∀ i, IntegrableOn (F i s) (allParams (m i))) ∧
      Tendsto (fun p : ℝ × ℝ => regulatedPol (withPhoton X p.1 p.2) s) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (∑ i, ∫ p in allParams (m i), F i s p)) ∧
      decoupledPol X s = ∑ i, ∫ p in allParams (m i), F i s p) ∧
    ParameterForm regulatedPol decoupledPol X

/-! ### Orderings and rays -/

/-- The items that are sorted: `1`, `1 / s`, the two photon parameters and the electron
parameters. -/
def item {n : ℕ} (s : ℝ) (p : (ℝ × ℝ) × (Fin n → ℝ)) : Fin (n + 4) → ℝ :=
  Fin.cons 1 (Fin.cons s⁻¹ (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)))

/-- The product of all photon and electron parameters. -/
def volumeForm {n : ℕ} (p : (ℝ × ℝ) × (Fin n → ℝ)) : ℝ := p.1.1 * p.1.2 * ∏ i, p.2 i

/-- The first `k + 1` items in the ordering `σ`. Its indicator is the ray along which exactly these
items tend to zero relative to the others. -/
def ray {n : ℕ} (σ : Equiv.Perm (Fin (n + 4))) (k : Fin (n + 3)) : Finset (Fin (n + 4)) :=
  Finset.univ.filter fun i => σ.symm i ≤ k.castSucc

/-- **Bounds in all sectors.** For every ordering `σ` of the items, the integrand times the product
of the parameters is at most `C (1 + s) ^ r` times the product of the ratios of consecutive items,
each with the exponent `e` of its ray. There are finitely many rays, the nonempty proper subsets of
the items, and all their exponents are positive. -/
def RayBound {n : ℕ} (F : ℝ → (ℝ × ℝ) × (Fin n → ℝ) → ℝ) (e : Finset (Fin (n + 4)) → ℝ)
    (C r : ℝ) : Prop :=
  0 ≤ C ∧ (∀ S : Finset (Fin (n + 4)), S.Nonempty → S ≠ Finset.univ → 0 < e S) ∧
    ∀ (σ : Equiv.Perm (Fin (n + 4))) (s : ℝ) (p : (ℝ × ℝ) × (Fin n → ℝ)), 0 < s →
      p ∈ allParams n → Monotone (item s p ∘ σ) → |F s p| * volumeForm p ≤ C * (1 + s) ^ r *
        ∏ k : Fin (n + 3), (item s p (σ k.castSucc) / item s p (σ k.succ)) ^ e (ray σ k)

/-- The factor of one parameter in the majorant with the exponent `δ`. -/
def logMajor (δ x : ℝ) : ℝ := x⁻¹ * min x x⁻¹ ^ δ

/-- The majorant with the exponent `δ` in all parameters. -/
def rayMajor (n : ℕ) (δ : ℝ) (p : (ℝ × ℝ) × (Fin n → ℝ)) : ℝ :=
  logMajor δ p.1.1 * logMajor δ p.1.2 * ∏ i, logMajor δ (p.2 i)

/-- **Bounds in all sectors give an integrable majorant**, as a statement. It is proved as
`rayStatement` in ElectronRays.lean. -/
def RayStatement : Prop :=
  ∀ (n : ℕ) (F : ℝ → (ℝ × ℝ) × (Fin n → ℝ) → ℝ) (e : Finset (Fin (n + 4)) → ℝ) (C r : ℝ),
    RayBound F e C r → ∃ δ, 0 < δ ∧ IntegrableOn (rayMajor n δ) (allParams n) ∧
      ∀ s, 0 < s → ∀ p ∈ allParams n, |F s p| ≤ C * (1 + s) ^ r * rayMajor n δ p

end

end QED.FourLoop.QuenchedLoop.Electron
end
