/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenKinematics

/-!
# An explicit finite spin matrix for each bare open graph
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open Families OpenPilot OpenPilot.Examples
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)

abbrev Spin := Matrix Lor Lor ℂ

namespace Index

def spin (a : Index) (Q : Params) (ℓ : Fin 4 → Vec) (p' p : Vec) (μ : Lor)
    (r : Fin 4 → Lor) : Spin :=
  lineProd 8 (fun i => (I * Q.e) • gamma (a.label μ r i.rev))
    (fun i => (1/I) • OneLoop.electronPropagator Q.m Q.ε (a.mom ℓ p' p i))

def amplitude (a : Index) (Q : Params) (ℓ : Fin 4 → Vec) (p' p : Vec) (μ : Lor) : Spin :=
  Matrix.of fun i j =>
    factor 4 * ((∏ c, (1/I) * photonScalar Q.mγ Q.Λ Q.ε (ℓ c)) *
      ∑ r : Fin 4 → Lor, (∏ c, sdTraceMetricSign (r c)) * a.spin Q ℓ p' p μ r i j)

def value (a : Index) (Q : Params) (p' p : Vec) (μ i j : Lor) : ℂ :=
  jointEnergyFirstIntegral 4 (fun ℓ => a.amplitude Q ℓ p' p μ i j)

def physical {F : Type} (P : Params) (Φ : Lepton.Flavors F) := {P with m := Φ.mass Φ.openLine}

theorem value_ignores_ct {F : Type} (a : Index)
    (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (k : ℕ)
    (p' p : Vec) (μ i j : Lor) :
    a.value (ctParamsLevel P Φ D k) p' p μ i j = a.value (physical P Φ) p' p μ i j := rfl

end Index

variable {F : Type} [Fintype F] [DecidableEq F]

namespace Match
variable {R : RepC 9} {a : Index}
variable (m : Match R a)
include m

theorem matrix (Q : Params) (ℓ : Fin 4 → Vec) :
    linkIntegrand Q R.rep (row m.labels) (external m.std) ℓ = a.amplitude Q ℓ := by
  funext p' p μ
  ext i j
  simp only [linkIntegrand,Matrix.of_apply,m.data.regulatedAmplitude_eq,m.el_mom,m.pho_mom,
    m.gauge,m.order,m.label,vtxM,Index.amplitude,Index.spin]
  rfl

theorem entry_eq (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (ℓ : Fin 4 → Vec) :
    entry (m.std.routing m.labels) P Φ D R.grad ℓ = a.amplitude (Index.physical P Φ) ℓ := by
  funext p' p μ
  rw [m.grade,m.std.uniform,m.matrix]
  rfl

theorem routed (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor) :
    original P Φ D p' p μ i j R = a.value (Index.physical P Φ) p' p μ i j := by
  unfold original
  rw [m.std.value m.labels]
  simp only [m.entry_eq]
  rfl

theorem joint (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor) (hε : 0 < P.ε) :
    jointEnergyFirstIntegrable 4 (fun ℓ => a.amplitude (Index.physical P Φ) ℓ p' p μ i j) := by
  have hi := m.std.joint m.labels P Φ D R.grad p' p μ i j hε
  simp only [m.entry_eq] at hi
  exact hi

end Match

end
end QED.OpenCatalogue.Routing
end
