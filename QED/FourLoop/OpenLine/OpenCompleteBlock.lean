/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenGamma
public import QED.FourLoop.OpenLine.OpenSoftSum

/-!
# Finite sums, the contour projection, and the tree term at a common electron mass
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

open SetEFixed
def Soft (m : ℝ) (X : ℝ → VertexFun) (v : ℂ) : Prop :=
  ∃ A : VertexFun, (∀ᶠ x : Vec × Vec in 𝓝 (restMomentum m,restMomentum m),
    EntryLim X x.1 x.2 (A x.1 x.2)) ∧ Motion.Differentiated m A ∧ linkProj m A = v

namespace Soft
variable {m : ℝ} {X : ℝ → VertexFun} {v : ℂ}

theorem unique {w : ℂ} (h : Soft m X v) (g : Soft m X w) : v = w := by
  obtain ⟨A,hA,_,rfl⟩ := h
  obtain ⟨B,hB,_,rfl⟩ := g
  have he : ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum m,restMomentum m), A x.1 x.2 = B x.1 x.2 :=
    (hA.and hB).mono fun _ hx => hx.1.unique hx.2
  rw [Motion.project_jet,Motion.project_jet]
  refine congrArg seLin (funext ?_)
  rintro (⟨μ,i,j⟩|⟨a,μ,i,j⟩)
  · simp only [Motion.jet,Sum.elim_inl]
    have hu : A (restMomentum m) (restMomentum m) = B (restMomentum m) (restMomentum m) :=
      he.self_of_nhds
    rw [hu]
  · have hc : Tendsto (fun t : ℝ => (restMomentum m + (t/2) • axis a,
        restMomentum m - (t/2) • axis a)) (𝓝 0) (𝓝 (restMomentum m,restMomentum m)) := by
      have : Continuous fun t : ℝ => (restMomentum m + (t/2) • axis a,
        restMomentum m - (t/2) • axis a) := by fun_prop
      simpa using this.tendsto 0
    have hh : Motion.transfer m A a μ i j =ᶠ[𝓝 0] Motion.transfer m B a μ i j := by
      filter_upwards [hc.eventually he] with t ht
      simp only [Motion.transfer,ht]
    simp only [Motion.jet,Sum.elim_inr,hh.deriv_eq]

theorem sum {ι : Type} [Fintype ι] {Y : ι → ℝ → VertexFun} {z : ι → ℂ}
    (h : ∀ s, Soft m (Y s) (z s)) :
    Soft m (fun ε => ∑ s, Y s ε) (∑ s, z s) := by
  choose A ha hd hp using h
  refine ⟨∑ s, A s,Motion.limit_sum ha,
    fun b μ i j => (Motion.derivative_sum hd b μ i j).differentiableAt,?_⟩
  rw [Motion.project_sum hd]
  exact Finset.sum_congr rfl fun s _ => hp s

theorem smul (c : ℂ) (h : Soft m X v) :
    Soft m (fun ε => c • X ε) (c * v) := by
  obtain ⟨A,ha,hd,rfl⟩ := h
  have hh (b μ i j) : Motion.transfer m (c • A) b μ i j =
      fun t => c * Motion.transfer m A b μ i j t := rfl
  refine ⟨c • A,?_,?_,?_⟩
  · filter_upwards [ha] with x hx μ i j
    exact (hx μ i j).const_mul c
  · exact fun b μ i j => (hd b μ i j).const_mul c
  · rw [Motion.project_jet,Motion.project_jet,← smul_eq_mul,← map_smul]
    refine congrArg seLin (funext ?_)
    rintro (⟨μ,i,j⟩|⟨b,μ,i,j⟩)
    · rfl
    · have h' : DifferentiableAt ℝ (Motion.transfer m A b μ i j) 0 := hd b μ i j
      simp only [Motion.jet,Sum.elim_inr,hh,(h'.hasDerivAt.const_mul c).deriv,Pi.smul_apply,
        smul_eq_mul]
      ring

theorem element (hm : 0 < m) (c : ℂ) : Soft m (gammaVertex c) 0 :=
  ⟨fun _ _ μ => c • Dirac.gamma μ, .of_forall (fun x => entryLim_gamma c x.1 x.2),
    fun _ _ _ _ => differentiableAt_const _,tree_zero hm c⟩

end Soft

end
end QED.OpenCatalogue.Routing
end
