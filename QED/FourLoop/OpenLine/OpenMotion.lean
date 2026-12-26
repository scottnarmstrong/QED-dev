/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtProjGraph, for vertex-dependent parameters.
-/
module


public import QED.FourLoop.OpenLine.OpenGap

/-!
# The ordered integrand with independent vertex parameters and arbitrary offsets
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
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Motion
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
  (ρ : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool)

def ordered (ε : ℝ) (ℓ : Fin L → Vec) (p' p : Vec) (μ : Lor) :=
  let k := rowMom ρ ext p p' ℓ
  Matrix.of fun i j => (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    ((∏ c, (1 / I) * photonScalar Q.mγ Q.Λ ε (k (.inr (O.phot c)))) *
      ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        lineProd n (fun l => vtxM (U (O.ord l)) (κ (O.ord l)) (O.lab μ r (O.ord l))
            (OpenData.prev p (fun u => k (.inl (O.line u))) l))
          (fun l => (1 / I) • QED.OneLoop.electronPropagator Q.m ε (k (.inl (O.line l))))
          i j)

theorem uniform (ε : ℝ) (ℓ : Fin L → Vec) :
    linkIntegrand {Q with ε:=ε} C ρ ext ℓ = ordered O Q (fun _ => Q) ρ ext ε ℓ := by
  funext p' p μ
  simp only [ordered,linkIntegrand,O.regulatedAmplitude_eq]
  have he (k : Wick.VertexKind) : vtxM {Q with ε:=ε} k = vtxM Q k := by
    cases k <;> rfl
  simp only [he]

def shifted (p' p : Vec) : ProjLines L (Fin n ⊕ Fin L × Bool) :=
  { projLines O Q ρ side with q := Sum.elim (fun i => if side i then p' else p) 0 }

noncomputable def poly (S : ProjLines L (Fin n ⊕ Fin L × Bool)) (a : Fin 3) (μ i j : Fin 4) (t : ℂ) (w : Fin L → Fin 4 → ℂ) : ℂ :=
  (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    (∏ _c : Fin L, (1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2)) *
    ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
      lineProd n (fun l => vtxC (U (O.ord l)) (κ (O.ord l)) (O.lab μ r (O.ord l))
          (OpenData.prev 0 (fun l => S.qx a t w (.inl l)) l))
        (fun l => (-(1 / I)) • slashV (S.qx a t w (.inl l)) +
          ((1 / I) * Q.m) • 1) i j

/-- The degree of the numerator in the momentum of each line. -/

theorem numer (S : ProjLines L (Fin n ⊕ Fin L × Bool)) (a : Fin 3) (μ i j : Fin 4) :
    S.Numer a (poly O Q U S a μ i j) (projDeg κ O) := by
  classical
  refine (ProjLines.Numer.sum _ fun r => ProjLines.Numer.const_mul _ ?_).const_mul _
  have hE : ∀ l : Fin n, S.NumerM a (fun t w =>
      (-(1 / I)) • slashV (S.qx a t w (.inl l)) + ((1 / I) * Q.m) • 1)
      (Pi.single (.inl l) 1) := fun l => ProjLines.NumerM.slash _ _ _
  have hG : ∀ l : Fin (n + 1), S.NumerM a (fun t w =>
      vtxC (U (O.ord l)) (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev 0 (fun l => S.qx a t w (.inl l)) l))
      (Fin.cases 0 (fun l : Fin n =>
        Pi.single (.inl l) (if κ (O.ord l.succ) = .fermionCt then 1 else 0)) l) := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · have h := O.h0
      unfold vtxC
      split
      · exact ProjLines.NumerM.const _
      · exact ProjLines.NumerM.const _
      · exact absurd ‹_› h
      · exact ProjLines.NumerM.const _
    · have h0 : ∀ M, S.NumerM a (fun _ _ => M) (Pi.single (.inl l)
          (if κ (O.ord l.succ) = .fermionCt then 1 else 0)) := fun M i j =>
        (ProjLines.NumerM.const M i j).mono zero_le
      simp only [Fin.cases_succ]
      generalize κ (O.ord l.succ) = k at h0 ⊢
      cases k
      · exact h0 _
      · exact h0 _
      · simp only [ite_true]
        exact ProjLines.NumerM.slash _ _ _
      · exact h0 _
  refine (ProjLines.NumerM.lineProd n hG hE i j).mono (le_of_eq ?_)
  rw [Fin.sum_univ_succ]
  funext x
  rcases x with x | x
  · simp [projDeg, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, add_comm]
  · simp [projDeg, Finset.sum_apply]

end Motion

end
end QED.OpenCatalogue.Routing
end
