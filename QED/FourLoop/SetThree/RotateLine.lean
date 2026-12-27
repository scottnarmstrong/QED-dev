/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeContour
public import QED.ChainProof.SetEThreeLinks
public import QED.FourLoop.SetFour.RingLongPhoton
public import QED.FourLoop.SetFour.LinkMild

/-!
# The three-loop graphs of the open line with three free photon functions

The fifty graphs `seDiag f j` have one electron line with six propagators and three photon lines.
Here each photon line is an arbitrary covariant function of its momentum `k`,
`metric a b * Φ ε (k · k) + k_a k_b Ψ ε (k · k)` (`PhotonFun.tensor`), and the loop momenta are
complex.

* `Fast n g Φ`: the products `s ^ i Φ ε s` for `i ≤ n` are bounded and holomorphic on the path of
  the rotation.
* `openKer f j m A ε w`: the integrand at the loop momenta `w`, as a function of the external
  momenta. The photon `c` has the momentum `w c`, so that the external momenta occur only in the
  electron line.
* `openAmp f j m A`: the energy-first integral of `openKer`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.Dirac QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetEEnum QED.ChainProof.SetEThree QED.ChainProof.SetEFixed
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-- The function `Φ ε s` times each power `s ^ i` with `i ≤ n` is bounded and holomorphic on the
path of the rotation. -/
def Fast (n : ℕ) (g : ℝ) (Φ : ℝ → ℂ → ℂ) : Prop := ∀ i ≤ n, Mild g fun ε s => s ^ i * Φ ε s

/-- The two functions of a covariant photon line, of the prescription and of the square of the
momentum: the factor of the metric and the factor of the product of two momenta. -/
structure PhotonFun where
  metric : ℝ → ℂ → ℂ
  long : ℝ → ℂ → ℂ

namespace PhotonFun

/-- The decay of the difference of two propagators: both parts of the photon line decay like the
inverse fourth power of the momentum. -/
def Decays (g : ℝ) (A : PhotonFun) : Prop := Fast 2 g A.metric ∧ Fast 3 g A.long

/-- The photon line at the complex momentum `k`, with lower indices. -/
noncomputable def tensor (A : PhotonFun) (ε : ℝ) (k : Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  (Minkowski.metric a b : ℂ) * A.metric ε (dotC k k) +
    lowerC k a * lowerC k b * A.long ε (dotC k k)

/-- A photon line without longitudinal part. -/
def scalar (Φ : ℝ → ℂ → ℂ) : PhotonFun := ⟨Φ, fun _ _ => 0⟩

end PhotonFun

/-- The two places of the photon `c` on the line, among the six places of photon vertices. -/
def ends (f : Fin 10) (c : Fin 3) : Fin 6 × Fin 6 :=
  (![![(0, 2), (1, 4), (3, 5)], ![(0, 2), (1, 5), (3, 4)], ![(0, 3), (1, 4), (2, 5)],
    ![(0, 3), (1, 5), (2, 4)], ![(0, 4), (1, 2), (3, 5)], ![(0, 4), (1, 3), (2, 5)],
    ![(0, 4), (1, 5), (2, 3)], ![(0, 5), (1, 2), (3, 4)], ![(0, 5), (1, 3), (2, 4)],
    ![(0, 5), (1, 4), (2, 3)]] : Fin 10 → Fin 3 → Fin 6 × Fin 6) f c

/-- The photon `c` is attached at the two places `ends f c`, and at no other place. -/
theorem ends_iff : ∀ f v c, seTracePhotonOrder f v = c ↔ v = (ends f c).1 ∨ v = (ends f c).2 := by
  decide

theorem ends_ne : ∀ f c, (ends f c).1 ≠ (ends f c).2 := by decide

/-- The matrices at the seven vertices, for the indices `u` at the six photon vertices. -/
noncomputable def openVertex (j : Fin 5) (u : Fin 6 → Fin 4) (μ : Fin 4) (i : Fin 7) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  if i.val = j.val + 1 then gamma μ else gamma (u (j.succ.predAbove i))

/-- The row of the electron slot `i`. -/
def openRow (f : Fin 10) (j : Fin 5) (i : Fin 6) : Fin 3 → ℤ :=
  rowThree f j (.inl ((openThree f j).line i))

/-- The external momentum in the electron slot `i`. -/
def openExt (j : Fin 5) (i : Fin 6) (p' p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if i.val ≤ j.val then p else p'

/-- The electron line at the complex loop momenta `w`, with the index `μ` of the external photon. -/
noncomputable def openLine (f : Fin 10) (j : Fin 5) (m ε : ℝ) (u : Fin 6 → Fin 4) (w : CLoops) :
    VertexFun := fun p' p μ =>
  line13 (openVertex j u μ) fun i => epC m ε (lc (openRow f j i) (openExt j i p' p) w)

/-- The three photon lines at the complex loop momenta `w`. -/
noncomputable def openPhotons (f : Fin 10) (A : Fin 3 → PhotonFun) (ε : ℝ) (u : Fin 6 → Fin 4)
    (w : CLoops) : ℂ := ∏ c, (A c).tensor ε (w c) (u (ends f c).1) (u (ends f c).2)

/-- **The integrand** of the graph `seDiag f j` with the photon functions `A`, without constants, at
the complex loop momenta `w`. -/
noncomputable def openKer (f : Fin 10) (j : Fin 5) (m : ℝ) (A : Fin 3 → PhotonFun) (ε : ℝ)
    (w : CLoops) : VertexFun := fun p' p μ =>
  ∑ u : Fin 6 → Fin 4, openPhotons f A ε u w • openLine f j m ε u w p' p μ

/-- **The amplitude** of the graph `seDiag f j` with the photon functions `A`, without constants. -/
noncomputable def openAmp (f : Fin 10) (j : Fin 5) (m : ℝ) (A : Fin 3 → PhotonFun) :
    ℝ → VertexFun := fun ε p' p μ => Matrix.of fun a b =>
  jointEnergyFirstIntegral 3 fun ℓ => openKer f j m A ε (fun s => cv (ℓ s)) p' p μ a b

end QED.FourLoop.SetThree

end
