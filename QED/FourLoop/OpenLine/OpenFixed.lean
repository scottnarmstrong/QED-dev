/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEMirror, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenCovariant
public import QED.ChainProof.SetEMirror

/-!
# The genuine on-shell order-nine open-line form factor at fixed regulators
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetEFixed (VertexFun EntryLim)
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
open SetECtSmooth

open Matrix Conj GradedMirror

theorem mirror (m : ℝ) : IsMirrorRel m (EntryLim (openLine P Φ D)) := by
  intro p' p _ V W hv hw μ
  exact chargeConj_lim_eq_of_eventually (hv μ) (hw μ) (.of_forall fun ε =>
    chargeConj_familyVertex {P with ε:=ε} Φ D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C)
      (fun _ _ h => ⟨isOnePI_ccC h.1,SetEMirror.isOpenLineOnly_ccC h.2⟩)
      (fun _ _ h => h.1) 9 p' p μ)

variable (hm : 0 < Φ.mass Φ.openLine) (he : P.e ≠ 0) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm he hg hu

theorem form {p' p : Vec} (hp : IsPairQ (Φ.mass Φ.openLine) p' p) :
    (∃! V, EntryLim (openLine P Φ D) p' p V) ∧
      ∀ V, EntryLim (openLine P Φ D) p' p V →
        ∃! A, OneLoop.IsFormFactorPair P.e (Φ.mass Φ.openLine) p' p V A := by
  have H := (regular P Φ D hm hg hu).cov
  obtain ⟨V,hV⟩ := H.exists' p' p hp
  refine ⟨⟨V,hV,fun _ hw => hw.unique hV⟩,fun W hW => ?_⟩
  exact OneLoop.existsUnique_isFormFactorPair_of_mirror he hm.ne' hp.1 hp.2.1 hp.2.2.2.2
    (H.isLittleGroupCovariant hp hW) (H.isMirrorSymmetric_of_mirrorRel (mirror P Φ D _) hp hW)

def mapped (q : ℝ) :=
  256 * (π:ℂ)^8 *
    CovFamily.pauliAtCanonical (EntryLim (openLine P Φ D)) P.e (Φ.mass Φ.openLine) q / (P.e:ℂ)^8

theorem mapped_limit :
    Tendsto (mapped P Φ D) (𝓝[>] 0) (𝓝 (result P Φ D)) := by
  obtain ⟨v,⟨hv,hr⟩,-⟩ := projection P Φ D hm he hg hu
  have ht := (regular P Φ D hm hg hu).pauli hv P.e
  have hf := (ht.const_mul (256 * (π:ℂ)^8)).div_const ((P.e:ℂ)^8)
  rw [← hr,show 256 * (π:ℂ)^8 * v / (P.e:ℂ)^9 =
      256 * (π:ℂ)^8 * ((P.e:ℂ)⁻¹ * v) / (P.e:ℂ)^8 by
    have hne := Complex.ofReal_ne_zero.mpr he
    field_simp]
  exact hf

theorem fixed (η : ℝ) (hη : 0 < η) :
    ∃ q₀ > 0, ∀ p' p, IsPairQ (Φ.mass Φ.openLine) p' p → Minkowski.dot (p'-p) (p'-p) < q₀ →
      (∃! V, EntryLim (openLine P Φ D) p' p V) ∧
      ∀ V, EntryLim (openLine P Φ D) p' p V →
        (∃! A, OneLoop.IsFormFactorPair P.e (Φ.mass Φ.openLine) p' p V A) ∧
        ∀ A, OneLoop.IsFormFactorPair P.e (Φ.mass Φ.openLine) p' p V A →
          ‖256 * (π:ℂ)^8 * A.2 / (P.e:ℂ)^8 - result P Φ D‖ < η := by
  obtain ⟨q,hq,hh⟩ := PauliZero.tendsto_nhdsWithin_Ioi_iff_uniform.mp
    (mapped_limit P Φ D hm he hg hu) η hη
  refine ⟨q,hq,fun p' p hp hk => ?_⟩
  have hf := form P Φ D hm he hg hu hp
  refine ⟨hf.1,fun V hV => ⟨hf.2 _ hV,fun A hA => ?_⟩⟩
  have hp₂ := congrArg Prod.snd (OneLoop.eq_formFactorProj_of_isFormFactorPair
    he hm.ne' hp.1 hp.2.1 hp.2.2.2.2 hA)
  simp only at hp₂
  rw [hp₂,(regular P Φ D hm hg hu).cov.formFactorProj₂_eq_pauliAtCanonical hp hV]
  exact hh _ hp.2.2.2.2 hk

end
end QED.OpenCatalogue.Routing
end
