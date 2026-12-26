/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSmooth
public import QED.FourLoop.OpenLine.OpenAll

/-!
# The joint regularity and on-shell covariance of the whole open family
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

structure Regular (m : ℝ) (X : ℝ → VertexFun) : Prop where
  cov : CovFamily m (EntryLim X)
  smooth : SmoothVertex m X

namespace Regular
variable {m : ℝ} {X Y : ℝ → VertexFun}

theorem sum {ι : Type} [Fintype ι] {Z : ι → ℝ → VertexFun} (hm : 0 < m)
    (h : ∀ s, Regular m (Z s)) : Regular m (fun ε => ∑ s, Z s ε) := by
  constructor
  · have he : (fun ε => ∑ s, Z s ε) = (fun ε p' p μ => ∑ s, Z s ε p' p μ) := by
      funext ε p' p μ
      simp only [Finset.sum_apply]
    rw [he]
    exact SetEFixed.covFamily_sum (X:=Z) hm (fun s => (h s).cov)
  · intro μ i j
    choose G hg hd using fun s => (h s).smooth μ i j
    refine ⟨fun y => ∑ s, G s y,?_,DifferentiableAt.fun_sum (fun s _ => hd s)⟩
    filter_upwards [eventually_all.2 hg] with y hy
    simpa only [Finset.sum_apply,Matrix.sum_apply] using tendsto_finsetSum Finset.univ
      (fun s _ => hy s)

theorem smul (c : ℂ) (hx : Regular m X) : Regular m (fun ε => c • X ε) :=
  ⟨SetEFixed.covFamily_smul hx.cov c,hx.smooth.smul c⟩

theorem add (hx : Regular m X) (hy : Regular m Y) : Regular m (fun ε => X ε + Y ε) :=
  ⟨SetEFixed.covFamily_add hx.cov hy.cov,hx.smooth.add hy.smooth⟩

theorem direct (hm : 0 < m) (c : ℂ) : Regular m (SetEFixed.gammaVertex c) :=
  ⟨SetEFixed.covFamily_gamma hm c,fun μ i j => ⟨fun _ => (c • Dirac.gamma μ) i j,
    .of_forall fun _ => tendsto_const_nhds,differentiableAt_const _⟩⟩

theorem derivative {A : VertexFun} (hd : LinkDiff m A) : Motion.Differentiated m A := by
  intro a μ i j
  let g := fun t : ℝ => (restMomentum m + (t/2) • axis a,restMomentum m - (t/2) • axis a)
  have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  have he : g 0 = (restMomentum m,restMomentum m) := by simp [g]
  have hf := hd μ i j
  rw [← he] at hf
  exact hf.comp 0 hg

theorem pauli (hx : Regular m X) {v : ℂ} (hv : Soft m X v) (e : ℝ) :
    Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e m) (𝓝[>] 0) (𝓝 ((e:ℂ)⁻¹ * v)) := by
  obtain ⟨A,hd,ha,hp⟩ := hx.smooth.exists_tendsto_pauli hx.cov
  rw [hv.unique ⟨A,ha,derivative hd,rfl⟩]
  exact hp e

end Regular

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

theorem Grades.regular (n : ℕ) : Regular (Φ.mass Φ.openLine) (layer P Φ D n) := by
  by_cases hn : 0 < n
  · rw [layer_eq]
    refine Regular.sum (Z:=fun s => onEntry P Φ D (item s).rep (item s).grad) hm fun s => ?_
    let h := std s
    let O := layout hn s
    let Q := Index.physical P Φ
    rw [h.motion P Φ D h.numbering O (item s).grad]
    have hb := tilt_safe Q hm hg hu (loopCount (item s).rep)
    exact ⟨Shell.cov O Q _ _ _ h (layout_phot hn s) (h.loop_pos hn) hm (h.route O) hb,
      Shell.smooth O Q _ _ _ h (layout_phot hn s) (h.loop_pos hn) (h.route O) hb⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    let c := I * ((P.e ^ 8 * D.d₁ Φ.openLine 3 * P.e : ℝ):ℂ)
    have he : layer P Φ D 0 = SetEFixed.gammaVertex c := by
      funext ε p' p μ
      ext i j
      rw [layer,Matrix.of_apply,tree_value]
      rfl
    rw [he]
    exact Regular.direct hm c

theorem regular : Regular (Φ.mass Φ.openLine) (openLine P Φ D) := by
  have hall : allInputs (Index.physical P Φ) = Grades.layer P Φ D 8 := by
    funext ε p' p μ
    ext i j
    rw [Grades.layer,Matrix.of_apply,bare_eq]
    rfl
  rw [family_formula,hall]
  exact Regular.smul _ ((Regular.sum (Z:=fun n : Fin 8 => Grades.layer P Φ D n) hm
    fun n => Grades.regular P Φ D hm hg hu n).add (Grades.regular P Φ D hm hg hu 8))

end
end QED.OpenCatalogue.Routing
end
