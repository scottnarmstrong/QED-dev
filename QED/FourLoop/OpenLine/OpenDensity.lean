/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSamples
public import QED.FourLoop.OpenLine.OpenCovariant

/-!
# A single absolutely integrable Pauli density on the original simplex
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
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

def array (x : Fin t → ℝ) : ProjIx → ℂ :=
  Sum.elim (fun k => scale L t * density O Q U d side e k.1 k.2.1 k.2.2 (base Q.m) x)
    (fun k => (Q.m:ℂ) * (scale L t * ∑ r, coeff (bound O) r *
      density O Q U d side e k.2.1 k.2.2.1 k.2.2.2 (grid O Q.m k.1 r) x))

def pauli (x : Fin t → ℝ) := seLin (array O Q U d side e x)

variable (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
  {b : Fin L → ℝ} (hb : Safe Q b)
include h ho hl hb

theorem array_integral (k : ProjIx) :
    IntegrableOn (fun x => array O Q U d side e x k) (simplexSet t) ∧
      Motion.jet Q.m (value O Q U d side e) k =
        ∫ x in simplexSet t, array O Q U d side e x k := by
  rcases k with ⟨μ,i,j⟩|⟨a,μ,i,j⟩
  · obtain ⟨hi,he⟩ := density_integral O Q U d side e μ i j h ho hl hb (base Q.m)
    have hv := (same_value O Q U d side e μ i j h ho hl hb).self_of_nhds
    refine ⟨hi.const_mul _,?_⟩
    simp only [array,Sum.elim_inl,integral_const_mul,← he]
    exact hv
  · have hd := fun r => density_integral O Q U d side e μ i j h ho hl hb (grid O Q.m a r)
    have hi := fun r => (hd r).1.const_mul (coeff (bound O) r)
    refine ⟨((integrable_finsetSum Finset.univ fun r _ => hi r).const_mul _).const_mul _,?_⟩
    simp only [Motion.jet,array,Sum.elim_inr,integral_const_mul,
      derivative_formula O Q U d side e μ i j h ho hl hb]
    rw [integral_finsetSum _ (fun r _ => hi r)]
    simp only [integral_const_mul,fun r => (hd r).2]

theorem pauli_integral :
    IntegrableOn (pauli O Q U d side e) (simplexSet t) ∧
      linkProj Q.m (value O Q U d side e) =
      ∫ x in simplexSet t, pauli O Q U d side e x := by
  have hh := array_integral O Q U d side e h ho hl hb
  constructor
  · unfold pauli IntegrableOn
    simp only [seLin_eq_sum (array O Q U d side e _)]
    exact integrable_finsetSum _ fun k _ => (hh k).1.mul_const _
  · rw [Motion.project_jet,funext (fun k => (hh k).2),seLin_integral (fun k => (hh k).1)]
    rfl

theorem physical {ext : Line C → Fin 2 → ℤ} (r : Route O ext side) :
    let X := Motion.inputs O Q U (row d) ext
    IntegrableOn (pauli O Q U d side e) (simplexSet t) ∧
      Soft Q.m X (∫ x in simplexSet t, pauli O Q U d side e x) := by
  obtain ⟨hi,he⟩ := pauli_integral O Q U d side e h ho hl hb
  refine ⟨hi,value O Q U d side e,?_,Regular.derivative ?_,he⟩
  · obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
    let B := sys O Q d side e
    have hc₀ : Continuous (fun x : Vec × Vec => pairY x.1 x.2) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [pairY] <;> fun_prop
    have hh := SetEThree.eventually_le_symanzikV B.α B.M (linear_offset side e)
      (y₀:=base Q.m) hc hv
    filter_upwards [(hc₀.tendsto (restMomentum Q.m,restMomentum Q.m)).eventually hh] with x hx
    exact entry O Q U d side e h ho hl r (p':=x.1) (p:=x.2) (half_pos hc) hx
  · obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
    intro μ i j
    let f := fun x : Vec × Vec => pairY x.1 x.2
    have hf : DifferentiableAt ℝ f (restMomentum Q.m,restMomentum Q.m) := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact differentiableAt_fst
      · exact differentiableAt_snd
    exact (diff O Q U d side e h ho hl (y₀:=base Q.m) hc hv μ i j).comp (f:=f) (restMomentum Q.m,restMomentum Q.m) hf

end Shell

end
end QED.OpenCatalogue.Routing
end
