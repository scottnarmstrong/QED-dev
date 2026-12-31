module

public import QED.FourLoop.MuonTau.ReduceIa.Vertex
public import QED.FourLoop.MuonTau.ReduceIa.Scalar
public import QED.FourLoop.MuonTau.ReduceIa.Rows
public import QED.FourLoop.MuonTau.ReduceIa.Sum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Real
open Filter Topology
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.ChainProof QED.ChainProof.HCValue QED.ChainProof.CovFamily
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero
open QED.ChainPilot.Words QED.ChainPilot.Spectral
open QED.GradedProof.X2 (hmParams)
open QED.ChainProof.SetECtNumLink (tendsto_pauliAtCanonical_linkProj)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- A fixed positive-transfer Pauli reading of the chain suffices to identify its soft value. -/
theorem ia_soft_of_projection (hp : Physical P H)
    (hr : Regular .Ia P H D)
    (hproj : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ V,
      Family.Ia.limit P H D (boostMomentum P.m q) (restMomentum P.m) V →
      OneLoop.formFactorProj₂ P.e P.m (boostMomentum P.m q) (restMomentum P.m) V =
        ((P.e ^ 8 / (4 * π ^ 2) ^ 3 * outerAt P.m q (iaKernel P H) : ℝ) : ℂ)) :
    Family.Ia.soft P H D = (Family.Ia.fixed P H : ℂ) := by
  have hv (p' p : Momentum) (h : IsPairQ P.m p' p) :
      Family.Ia.limit P H D p' p (Family.Ia.vertex P H D p' p) := by
    obtain ⟨V, hV⟩ := hr.covariance.exists' p' p h
    rwa [Family.vertex_eq hV]
  have ht := tendsto_pauliAtCanonical_linkProj (e := P.e) hr.covariance hr.differentiable
    (.of_forall fun x => hv x.1 x.2)
  have hn := (Complex.continuous_ofReal.tendsto _).comp
    ((iaKernel_limit hp).const_mul (P.e ^ 8 / (4 * π ^ 2) ^ 3))
  have heq : (fun q => ((P.e ^ 8 / (4 * π ^ 2) ^ 3 * outerAt P.m q (iaKernel P H) : ℝ) : ℂ))
      =ᶠ[𝓝[>] (0 : ℝ)] pauliAtCanonical (Family.Ia.limit P H D) P.e P.m := by
    filter_upwards [hproj, self_mem_nhdsWithin] with q hq (hpos : 0 < q)
    have hx := hr.covariance.exists' _ _ (isPairQ_canonical' hp.hm hpos)
    exact (hq _ (lim_canonicalLimit_of_exists hx)).symm
  have h := tendsto_nhds_unique ht (hn.congr' heq)
  unfold Family.soft
  rw [h]
  rw [← iaKernel_zero P H]
  push_cast
  have he : (P.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.he
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Positive-transfer reading of the entire order-nine selected chain. -/
theorem ia_projection (hp : Physical P H) (hd : Lower P H D)
    (hc : Family.Ia.convergent P H D) {q : ℝ} (hq : 0 < q) (V : Vertex)
    (hV : Family.Ia.limit P H D (boostMomentum P.m q) (restMomentum P.m) V) :
    OneLoop.formFactorProj₂ P.e P.m (boostMomentum P.m q) (restMomentum P.m) V =
      ((P.e ^ 8 / (4 * π ^ 2) ^ 3 * outerAt P.m q (iaKernel P H) : ℝ) : ℂ) := by
  classical
  let p' := boostMomentum P.m q
  let p := restMomentum P.m
  have hs : IsPairQ P.m p' p := isPairQ_canonical' hp.hm hq
  have hrows (r : Row QED.ChainPilot.Eight.table) := flavorRow_results hp hc r
  choose W hW using fun r => (hrows r).exists_limit p' p hs
  have hWlim : Family.Ia.limit P H D p' p (∑ r, W r) := by
    intro μ i j
    have h := tendsto_finsetSum Finset.univ fun r _ => hW r μ i j
    simpa only [flavorRow_sum, Finset.sum_apply, Matrix.sum_apply] using h
  have he : V = ∑ r, W r := by
    ext μ i j
    exact tendsto_nhds_unique (hV μ i j) (hWlim μ i j)
  change OneLoop.formFactorProj₂ P.e P.m p' p V = _
  rw [he, formFactorProj₂_sum]
  simp_rw [fun r => (hrows r).pauli p' p hs (W r) (hW r)]
  have hq' : qsq p' p = q := by
    rw [qsq]
    exact dot_boostMomentum_sub_restMomentum hp.hm hq.le
  rw [hq', ← Complex.ofReal_sum, ← Finset.mul_sum]
  have heq := (wordEquiv QED.ChainPilot.Eight.table).sum_comp
    (fun w => outerAt P.m q (wordKernel P H (hmParams P D).δ₃ w))
  change ((P.e ^ 2 * ∑ r : Row QED.ChainPilot.Eight.table,
      outerAt P.m q (wordKernel P H (hmParams P D).δ₃ (wordEquiv QED.ChainPilot.Eight.table r)) : ℝ) : ℂ) = _
  rw [heq, word_outer_sum hp hd hq.le]
  push_cast
  ring

/-- Fixed-regulator evaluation of group I(a), including all ordered flavour assignments
and local photon subtractions. -/
theorem evaluationIa : Evaluation .Ia := by
  intro n P H D hp hd hc hr
  exact ia_soft_of_projection hp hr (by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact ia_projection hp hd hc hq)

end QED.FourLoop.MuonTau
end
