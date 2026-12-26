/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenHeld

/-!
# A derivative through one finite sample set, without doubling any denominator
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

variable (μ i j : Fin 4)

def grid (m : ℝ) (a : Fin 3) (r : Fin (bound O + 1)) :=
  path m a (PauliZeroLimit.node _ r)

def scale (L t : ℕ) : ℂ := (t.factorial:ℂ) * I^L

theorem exact_term (a : Fin 3) (s : ℝ) (z : TablePoint t L) :
    term O Q U d side e μ i j (path Q.m a s) (path Q.m a s) z =
    ∑ r, sample (bound O) r s * term O Q U d side e μ i j (path Q.m a s) (grid O Q.m a r) z := by
  have hh := interpolate (shifted_poly O Q U d side e μ i j z.1 z.2) Q.m a s
  simp only [term,kernelFn,component,atPair,grid]
  rw [hh,Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => mul_div_assoc _ _ _


variable (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
  {b : Fin L → ℝ} (hb : Safe Q b)
include h ho hl hb

theorem same_value :
    ∀ᶠ y in 𝓝 (base Q.m), value O Q U d side e (y 0) (y 1) μ i j =
      scale L t * held O Q U d side e μ i j y y := by
  let B := sys O Q d side e
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  filter_upwards [SetEThree.eventually_le_symanzikV B.α B.M (linear_offset side e)
    (y₀:=base Q.m) hc hv] with y hy
  exact same_panel B.α B.M (atPair side e y) (P O Q U d side (y 0) (y 1) μ i j)
    (kernel O Q U d side e h ho hl (p':=y 0) (p:=y 1) (half_pos hc) hy μ i j)

theorem expansion (a : Fin 3) :
    Motion.transfer Q.m (value O Q U d side e) a μ i j =ᶠ[𝓝 0] fun s =>
      scale L t * ∑ r, sample (bound O) r s *
        held O Q U d side e μ i j (path Q.m a s) (grid O Q.m a r) := by
  have ht : Tendsto (path Q.m a) (𝓝 0) (𝓝 (base Q.m)) := by
    rw [show base Q.m = path Q.m a 0 from (path_zero _ _).symm]
    exact (path_diff _ _).continuousAt
  have hi := eventually_all.2 fun r =>
    (hold O Q U d side e μ i j h ho hl hb (grid O Q.m a r)).1
  filter_upwards [ht.eventually hi,ht.eventually (same_value O Q U d side e μ i j h ho hl hb)]
    with s hs hv
  let y := path Q.m a s
  change value O Q U d side e (y 0) (y 1) μ i j = _
  rw [hv]
  refine congrArg (scale L t * ·) ?_
  change (∫ z, term O Q U d side e μ i j y y z ∂domain t L) =
    ∑ r, sample (bound O) r s * ∫ z, term O Q U d side e μ i j y (grid O Q.m a r) z ∂domain t L
  simp only [y,exact_term]
  rw [integral_finsetSum _ fun r _ => (hs r).const_mul _]
  simp only [integral_const_mul]

theorem derivative_formula (a : Fin 3) :
    deriv (Motion.transfer Q.m (value O Q U d side e) a μ i j) 0 =
      scale L t * ∑ r, coeff (bound O) r *
        held O Q U d side e μ i j (base Q.m) (grid O Q.m a r) := by
  rw [(expansion O Q U d side e μ i j h ho hl hb a).deriv_eq]
  have hk (r : Fin (bound O+1)) := (sample_deriv (bound O) r).mul
    (held_stationary O Q U d side e μ i j h ho hl hb (grid O Q.m a r) a)
  have ht := (HasDerivAt.fun_sum (u:=Finset.univ) (fun r _ => hk r)).const_mul (scale L t)
  simpa only [path_zero,mul_zero,add_zero,Pi.mul_apply,base] using ht.deriv

end Shell

end
end QED.OpenCatalogue.Routing
end
