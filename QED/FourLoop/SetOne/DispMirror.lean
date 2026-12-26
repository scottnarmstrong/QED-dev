/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispLink
public import QED.TwoLoop.CountertermMirror
public import QED.ChainProof.SetAPauliLinkGen

/-!
# Mirror symmetry and form factors of the dispersed vertex
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


open QED.TwoLoop.CountertermMirror QED.OrderNine

def flip (A : Spin) := chir * A * chir

theorem flip_mul (A B : Spin) : flip (A * B) = flip A * flip B := by
  simp only [flip,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc chir chir,chir_mul_chir, Matrix.one_mul]

theorem flip_prop (m ε : ℝ) (k : Vec) :
    flip (electronPropagator m ε k) = ccT (electronPropagator m ε k) := by
  unfold electronPropagator flip
  rw [ccT_smul,ccT_sub,ccT_smul,ccT_one,ccT_slash,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,chir_mul_chir,
    chirality_mul_slash, Matrix.neg_mul, Matrix.mul_assoc, chir_mul_chir, Matrix.mul_one]

variable {P : Params} {U : Current} {R : ℝ → ℝ} {n : ℕ}

theorem Representation.swap (hu : Representation P n U) {ε : ℝ} (he : 0 < ε) (ht : ε ≤ 1)
    (k : Vec) : (fun u v => U ε k v u) = U ε k := by
  obtain ⟨W,hw⟩ := hu
  funext u v
  rw [hw ε he ht]
  simp only [photon,gPhoton,Spectral.lower,Minkowski.metric_symm v u]
  ring

theorem Representation.point (hu : Representation P n U) {ε : ℝ} (he : 0 < ε) (ht : ε ≤ 1)
    (p' p k : Vec) (μ : Fin 4) :
    ccT (integrand P U p' p ε k μ) = flip (integrand P U p p' ε k μ) := by
  rw [integrand,integrand,ccT_vertexChain,hu.swap he ht]
  have hg (ν) : flip (gamma ν) = -gamma ν := chir_mul_gamma_mul_chir _
  have hm {ι : Type} (s : Finset ι) (f : ι → Spin) :
      flip (∑ i ∈ s, f i) = ∑ i ∈ s, flip (f i) := by
    simp only [flip, Finset.mul_sum, Finset.sum_mul]
  have hc (c : ℂ) (A : Spin) : flip (c • A) = c • flip A := by
    simp only [flip,Matrix.mul_smul,Matrix.smul_mul]
  simp only [vertexChain,hc,hm,flip_mul,hg,flip_prop,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
    smul_neg,Finset.sum_neg_distrib]

theorem Representation.mirror (hu : Representation P n U) :
    IsMirrorRel P.m (fun p' p V => Approaches (vertex P U p' p) V) := by
  intro p' p _ V W hv hw μ
  refine chargeConj_lim_eq_of_eventually (X := fun ε => vertex P U p' p ε μ)
    (Y := fun ε => vertex P U p p' ε μ) (hv μ) (hw μ) ?_
  filter_upwards [ev_pos_le_one] with ε he
  change ccT _ = flip _
  ext i j
  have h (k : Vec) := congrArg (fun X : Spin => X i j) (hu.point he.1 he.2 p' p k μ)
  let d := ![(-1:ℂ), -1, 1, 1]
  have hf (X : Spin) : flip X i j = d i * d j * X i j := by
    rw [flip,Matrix.mul_diagonal,Matrix.diagonal_mul]
    unfold d
    ring
  simp only [ccT_apply,hf] at h ⊢
  simp only [vertex,Matrix.of_apply]
  have h' := congrArg energyFirstIntegral (funext h)
  simp only [efi_const_mul] at h'
  linear_combination (1/I)*h'

theorem Representation.form (hu : Representation P n U) (hp : Positive P)
    (he : P.e ≠ 0) (hn : 1 ≤ n) (hr : MetricLimit U R)
    {p' p : Vec} (hs : IsPairQ P.m p' p) :
    (∃ V, Approaches (vertex P U p' p) V) ∧ ∀ V, Approaches (vertex P U p' p) V →
      (∃! F, IsFormFactorPair P.e P.m p' p V F) ∧
      ∀ F, IsFormFactorPair P.e P.m p' p V F →
        F.2 = ((P.e ^ 2 * outerAt P.m (qsq p' p) R : ℝ) : ℂ) := by
  have h := (hu.projects hp he hn hr).1
  have H : CovFamily P.m (fun p' p V => Approaches (vertex P U p' p) V) :=
    ⟨hp.hm,h.exists_limit,fun _ _ _ _ _ hv hw => funext fun μ =>
      Matrix.ext fun i j => tendsto_nhds_unique (hv μ i j) (hw μ i j),h.covariance⟩
  refine ⟨h.exists_limit _ _ hs,fun V hV =>
    ⟨existsUnique_isFormFactorPair_of_mirror he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2
      (H.isLittleGroupCovariant hs hV) (H.isMirrorSymmetric_of_mirrorRel hu.mirror hs hV),?_⟩⟩
  intro F hF
  rw [eq_formFactorProj_of_isFormFactorPair he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 hF]
  exact h.pauli _ _ hs _ hV
end
end QED.ChainPilot.Dispersion
end
