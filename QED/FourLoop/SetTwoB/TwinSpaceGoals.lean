/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceParam
public import QED.FourLoop.SetTwoB.TwinSpaceRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The steps from the parametric integrals to the spectral density, as separate statements

The definitions of type `Prop` in this file are the steps of the derivation, and the structure
`Steps` collects all of them except `GaussShift`. `TwinSpaceJoin` proves that together they give
the spectral form of the regulated value. All of them are proved: `gaussShift` proves `GaussShift`,
and `steps` proves `Steps`. The file also defines `readings`, `openDensity` and the spectral density
`rho` which the final formula uses.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.Integration.Feynman (simplexPoint simplexSet)
namespace QED.ChainPilot.Twin.Space
noncomputable section

/-! ### Gaussian integrals -/

/-- Completing the square: the integration contour is displaced in the direction `n`. -/
def GaussShift : Prop := ∀ p : Fin 5 → ℝ, 0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 2 → 0 < p 3 → 0 < p 4 →
  ∀ l : List (Fin 5), l.length ≤ 3 → gaussian l p =
    ((π ^ 4)⁻¹ * exp (-energy p) : ℝ) * ∫ k : Vec4 × Vec4,
      mono l (tilt (shift₁ (coefficient p)) (shift₂ (coefficient p)) (letters k)) *
        Complex.exp (-(coefficient p 0 * letters k 0 + coefficient p 1 * letters k 1 +
          coefficient p 2 * letters k 2))

/-- The Gaussian moments of at most three letters. -/
def GaussMoment : Prop := ∀ p : Fin 5 → ℝ, 0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 2 → 0 < p 3 → 0 < p 4 →
  ∀ l : List (Fin 5), l.length ≤ 3 → gaussian l p =
    (moment l (coefficient p) / det₂ (coefficient p) ^ 2 * exp (-energy p) : ℝ)

/-! ### The traces -/

/-- The ladder integrand is a Gaussian moment. -/
def TraceL : Prop := ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
  Frame.eL w = energy (wide w) ∧ 4 * coreL w = symbol ladderTerms (wide w)

/-- The self-energy integrand is a Gaussian moment. -/
def TraceS : Prop := ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
  selfE w = energy (wide w) ∧ 4 * coreS w = symbol selfRaw (wide w)

/-- The corner integrand is a Gaussian moment. -/
def TraceC : Prop := ∀ q : Fin 5 → ℝ, (∀ i, 0 < q i) →
  gCE (q 0) (q 1) (q 2) (q 3) (q 4) = energy q ∧ 4 * coreC q = symbol cornerTerms q

/-- The crossed integrand is a Gaussian moment. -/
def TraceX : Prop := ∀ z : Fin 5 → ℝ, (∀ i, 0 < z i) →
  gXE (z 0) (z 1) (z 2) (z 3) (z 4) = energy z ∧ 4 * coreX z = symbol crossTerms z

/-! ### Exchange of the parameters and the momenta -/

/-- Absolute convergence in the parameters, monomial by monomial. -/
def ParamFinite : Prop := ∀ a x b y : ℝ, 4 ≤ a → a ≤ x → 4 ≤ b → b ≤ y →
  (∀ T ∈ ladderTerms ++ selfTerms ++ selfRaw, ∀ r ∈ T.rows, IntegrableOn (fun w : Fin 4 → ℝ =>
    (load T (wide w) : ℂ) * gaussian r.2 (wide w) * pairDrop a x b y (wide w)) (orthant 4)) ∧
  ∀ T ∈ cornerTerms ++ crossTerms, ∀ r ∈ T.rows, IntegrableOn (fun p : Fin 5 → ℝ =>
    (load T p : ℂ) * gaussian r.2 p * pairDrop a x b y p) (orthant 5)

/-- Absolute convergence in the momenta, monomial by monomial. -/
def MomentumFinite : Prop := ∀ a x b y : ℝ, 4 ≤ a → a ≤ x → 4 ≤ b → b ≤ y →
  ∀ T ∈ ladderTerms ++ selfTerms ++ cornerTerms ++ crossTerms, ∀ r ∈ T.rows,
    Integrable fun k : Vec4 × Vec4 => mono r.2 (letters k) / T.den (letters k) *
      (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ)

/-- Integration over the parameters produces the propagators. -/
def Exchange : Prop := ∀ a x b y : ℝ, 4 ≤ a → a ≤ x → 4 ≤ b → b ≤ y →
  (∀ T ∈ ladderTerms ++ selfTerms, ∀ r ∈ T.rows, ∫ w in orthant 4,
    (load T (wide w) : ℂ) * gaussian r.2 (wide w) * pairDrop a x b y (wide w) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ k : Vec4 × Vec4, mono r.2 (letters k) / T.den (letters k) *
        (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ)) ∧
  ∀ T ∈ cornerTerms ++ crossTerms, ∀ r ∈ T.rows, ∫ p in orthant 5,
    (load T p : ℂ) * gaussian r.2 p * pairDrop a x b y p =
      ((π ^ 4)⁻¹ : ℝ) * ∫ k : Vec4 × Vec4, mono r.2 (letters k) / T.den (letters k) *
        (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ)

/-- One integration by parts in the first line of the self-energy graph. -/
def SelfParts : Prop := ∀ a x b y : ℝ, 4 ≤ a → a ≤ x → 4 ≤ b → b ≤ y →
  ∫ w in orthant 4, lift selfRaw (wide w) * pairDrop a x b y (wide w) =
    ∫ w in orthant 4, lift selfTerms (wide w) * pairDrop a x b y (wide w)

/-! ### From the simplex to the orthant -/

/-- Radial coordinates on the orthant. -/
def Radial : Prop := ∀ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ), IntegrableOn f (orthant (n + 1)) →
  ∫ p in orthant (n + 1), f p =
    ∫ z in simplexSet n, ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ n * f (r • simplexPoint z)

/-- The radial integral of the ladder integrand. -/
def RayL : Prop := ∀ (o : Bool) (a x b y : ℝ) (w : Fin 4 → ℝ), 0 < a → 0 < x → 0 < b → 0 < y →
  (∀ i, 0 < w i) → Frame.ladder o b y (gap a x) w = ∫ r in Ioi (0 : ℝ), r ^ 3 *
    (coreL (r • w) * exp (-Frame.eL (r • w)) *
      (if o then pairDrop a x b y (wide (r • w)) else pairDrop b y a x (wide (r • w))))

/-- The radial integral of the self-energy integrand. -/
def RayS : Prop := ∀ (o : Bool) (a x b y : ℝ) (w : Fin 4 → ℝ), 0 < a → 0 < x → 0 < b → 0 < y →
  (∀ i, 0 < w i) → Frame.self o b y (gap a x) w = ∫ r in Ioi (0 : ℝ), r ^ 3 *
    (coreS (r • w) * exp (-selfE (r • w)) *
      (if o then pairDrop a x b y (wide (r • w)) else pairDrop b y a x (wide (r • w))))

/-- The radial integral of the corner integrand. -/
def RayC : Prop := ∀ (o : Bool) (a x b y : ℝ) (q : Fin 5 → ℝ), 0 < a → 0 < x → 0 < b → 0 < y →
  (∀ i, 0 < q i) → Frame.corner o b y (gap a x) q = ∫ r in Ioi (0 : ℝ), r ^ 4 *
    (coreC (r • q) * exp (-gCE (r * q 0) (r * q 1) (r * q 2) (r * q 3) (r * q 4)) *
      (if o then pairDrop a x b y (r • q) else pairDrop b y a x (r • q)))

/-- The radial integral of the crossed integrand: the dressed photon is the second one. -/
def RayX : Prop := ∀ (a x b y : ℝ) (z : Fin 5 → ℝ), 0 < a → 0 < x → 0 < b → 0 < y →
  (∀ i, 0 < z i) → Cubic.crossAt (gap a x) b z - Cubic.crossAt (gap a x) y z =
    ∫ r in Ioi (0 : ℝ), r ^ 4 *
      (coreX (r • z) * exp (-gXE (r * z 0) (r * z 1) (r * z 2) (r * z 3) (r * z 4)) *
        pairDrop b y a x (r • z))

/-! ### Angular variables -/

/-- Squares and angles as coordinates on pairs of momenta. -/
def Polar : Prop := ∀ F : Letters → ℂ, Integrable (fun k : Vec4 × Vec4 => F (letters k)) →
  IntegrableOn (fun z : ℝ × ℝ => ((z.1 * z.2 : ℝ) : ℂ) * mean F z.1 z.2) quadrant ∧
    ∫ k : Vec4 × Vec4, F (letters k) =
      ((π ^ 4 : ℝ) : ℂ) * ∫ z in quadrant, ((z.1 * z.2 : ℝ) : ℂ) * mean F z.1 z.2

/-- The six rotations have vanishing average away from the diagonal. -/
def Rotations : Prop := ∀ (o : Fin 6) (i j k : ℤ) (s t : ℝ), 0 < s → 0 < t → s ≠ t →
  mean (rot o i j k) s t = 0

/-- An angular certificate: an identity of rational functions of the letters. -/
def Certificate (G : List Term) (L : List ((ℤ × ℤ × ℤ) × Ratio)) (C : List Row) : Prop :=
  ∀ x : Letters, x 0 ≠ 0 → x 1 ≠ 0 → x 0 + 4 ≠ 0 → x 1 + 4 ≠ 0 → x 0 + x 1 + 4 ≠ 0 →
    x 0 - x 1 ≠ 0 → x 0 + 2 ≠ 0 → lineA x ≠ 0 → lineB x ≠ 0 → lineC x ≠ 0 →
    amp G x = (L.map fun r => r.2.eval (x 0) (x 1) * power r.1.1 r.1.2.1 r.1.2.2 x).sum +
      (C.map fun r => r.q.eval (x 0) (x 1) * rot r.op r.i r.j r.k x).sum

/-- The certificate of the ladder graph. -/
def CertificateL : Prop := Certificate ladderTerms ladderCoefs ladderRows
/-- The certificate of the self-energy graph. -/
def CertificateS : Prop := Certificate selfTerms selfCoefs selfRows
/-- The certificate of the corner graph. -/
def CertificateC : Prop := Certificate cornerTerms cornerCoefs cornerRows
/-- The certificate of the crossed graph. -/
def CertificateX : Prop := Certificate crossTerms crossCoefs crossRows

/-- The averages with at most two lines which are elementary, the exchange of the two momenta, and
the reciprocal of the larger square. -/
structure Averages : Prop where
  one : ∀ s t : ℝ, 0 < s → 0 < t → average 0 0 0 s t = 1
  first : ∀ s t : ℝ, 0 < s → 0 < t → average 1 0 0 s t = phi s
  second : ∀ s t : ℝ, 0 < s → 0 < t → average 0 1 0 s t = phi t
  both : ∀ s t : ℝ, 0 < s → 0 < t → average 1 1 0 s t = phi s * phi t
  swap : ∀ (i j k : ℤ) (s t : ℝ), 0 < s → 0 < t → average i j k t s = average j i k s t
  left : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
    average (-1) 0 1 s t = (1 + (s - t) / max s t - tilted s t) / 2
  right : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
    average 0 (-1) 1 s t = (1 - (s - t) / max s t - tilted s t) / 2

/-- The functions which multiply `totalCoefs`. -/
def readings (s t : ℝ) : List ℝ :=
  [1, 1 / max s t, phi s, phi t, phi s * phi t, tilted s t, average 0 0 1 s t,
    average 0 0 2 s t, average 1 0 1 s t, average 0 1 1 s t, average 1 1 1 s t]

/-- The part of the density with both photons attached to the open electron line. -/
def openDensity (s t : ℝ) : ℝ :=
  (List.zipWith (fun q v => q.eval s t * v) totalCoefs (readings s t)).sum

/-- **The spectral density** of the two photon squares. Its value on the diagonal `s = t` is a
convention, because the integral which defines the average of `1/C²` diverges there (Lean gives it
the value `0`); the diagonal is a null set. -/
def rho (s t : ℝ) : ℝ := s * t * (openDensity s t - local₂ s t / 4)

/-- The table of averages at one point, before inserting their values. -/
def table (v : Fin 11 → ℝ) (i j k : ℤ) : ℝ :=
  if (i, j, k) = (0, 0, 0) then v 0 else if (i, j, k) = (1, 0, 0) then v 1 else
  if (i, j, k) = (0, 1, 0) then v 2 else if (i, j, k) = (1, 1, 0) then v 3 else
  if (i, j, k) = (0, 0, 1) then v 4 else if (i, j, k) = (0, 0, 2) then v 5 else
  if (i, j, k) = (-1, 0, 1) then v 6 else if (i, j, k) = (0, -1, 1) then v 7 else
  if (i, j, k) = (1, 0, 1) then v 8 else if (i, j, k) = (0, 1, 1) then v 9 else
  if (i, j, k) = (1, 1, 1) then v 10 else 0

/-- The sum of all graphs in terms of one list of functions: an identity of rational functions. -/
def Combine : Prop := ∀ s t m f g W p₁ p₂ q₁ q₂ K : ℝ, 0 < s → 0 < t → s ≠ t → m ≠ 0 →
  let v : Fin 11 → ℝ := ![1, f, g, f * g, p₁, p₂, (1 + (s - t) / m - W) / 2,
    (1 - (s - t) / m - W) / 2, q₁, q₂, K]
  let u : Fin 11 → ℝ := ![1, g, f, f * g, p₁, p₂, (1 - (s - t) / m - W) / 2,
    (1 + (s - t) / m - W) / 2, q₂, q₁, K]
  let V := fun i j k (_ _ : ℝ) => table v i j k
  let U := fun i j k (_ _ : ℝ) => table u i j k
  2 * reduced crossCoefs U t s + 2 * (reduced cornerCoefs V s t + reduced cornerCoefs U t s) +
    (reduced ladderCoefs V s t + reduced ladderCoefs U t s) +
    2 * (reduced selfCoefs V s t + reduced selfCoefs U t s) =
  (List.zipWith (fun q v => q.eval s t * v) totalCoefs
    [1, 1 / m, f, g, f * g, W, p₁, p₂, q₁, q₂, K]).sum

/-! ### The local terms -/

/-- The four one-loop readings of a photon difference as integrals over the photon square. -/
structure LocalReadings : Prop where
  charge : ∀ a x : ℝ, 0 < a → a ≤ x → IntegrableOn (fun s => s * locF s * gap a x s) (Ioi 0) ∧
    Centered.val (gap a x) = -(∫ s in Ioi (0 : ℝ), s * locF s * gap a x s) / 4
  mass : ∀ a x : ℝ, 0 < a → a ≤ x → IntegrableOn (fun s => s * locN s * gap a x s) (Ioi 0) ∧
    Centered.massVal (gap a x) = -(∫ s in Ioi (0 : ℝ), s * locN s * gap a x s) / 8
  shell : ∀ a x : ℝ, 0 < a → a ≤ x → IntegrableOn (fun s => s * locM s * gap a x s) (Ioi 0) ∧
    seShellVal (gap a x) 1 = -(∫ s in Ioi (0 : ℝ), s * locM s * gap a x s) / 2
  slope : ∀ a x : ℝ, 0 < a → a ≤ x → IntegrableOn (fun s => s * locX s * gap a x s) (Ioi 0) ∧
    seShellSlope (gap a x) 1 = (∫ s in Ioi (0 : ℝ), s * locX s * gap a x s) / 2

/-- All statements together. -/
structure Steps : Prop where
  moments : GaussMoment
  traceL : TraceL
  traceS : TraceS
  traceC : TraceC
  traceX : TraceX
  param : ParamFinite
  momentum : MomentumFinite
  exchange : Exchange
  parts : SelfParts
  radial : Radial
  rayL : RayL
  rayS : RayS
  rayC : RayC
  rayX : RayX
  polar : Polar
  rotations : Rotations
  certL : CertificateL
  certS : CertificateS
  certC : CertificateC
  certX : CertificateX
  averages : Averages
  combine : Combine
  locals : LocalReadings
end
end QED.ChainPilot.Twin.Space
end
