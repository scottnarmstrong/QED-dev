module

public import QED.FourLoop.MuonTau.ReduceIb.Vertex

@[expose] public section

set_option autoImplicit false

open Filter Topology
open QED.ChainProof QED.ChainProof.HCValue
open QED.ChainProof.SetECtNumLink
open QED.TwoLoop.PauliZero
open QED.ChainPilot.Dispersion
open QED.ChainPilot.Spectral (qsq)

namespace QED.FourLoop.MuonTau

/-- The selected group I(b) has the real fixed-regulator coefficient of its
two ordered polarization insertions, in units of the fourth power of alpha/pi. -/
theorem reduceIb : Evaluation .Ib := by
  intro n P H D hp hd hc hr
  change Regular Family.Ib P H D at hr
  have hV (p' p : Momentum) (hs : IsPairQ P.m p' p) :
      Family.Ib.limit P H D p' p (Family.Ib.vertex P H D p' p) := by
    obtain ⟨V,hv⟩ := hr.covariance.exists' p' p hs
    rwa [Family.vertex_eq hv]
  have hsoft := tendsto_pauliAtCanonical_linkProj (e := P.e) hr.covariance hr.differentiable
    (.of_forall fun x => hV x.1 x.2)
  obtain ⟨hm, hcont, C, hb⟩ := hp.mixed_line_regular hd
  have ht := (tendsto_outerAt hp.hm hm hcont hb).const_mul (P.e ^ 2)
  have htC := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hproj := ((hp.mixed_representation hd).projects hp.positive hp.he
    (by decide) (hp.mixed_metric hd)).1
  have hcanonical : ∀ᶠ q : ℝ in 𝓝[>] 0,
      CovFamily.pauliAtCanonical (Family.Ib.limit P H D) P.e P.m q =
        ((P.e ^ 2 * outerAt P.m q (mixedLine P H) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hv := hr.covariance.lim_canonicalLimit hq
    have hs := hr.covariance.isPairQ_canonical hq
    have h := hproj.pauli _ _ hs _ (hp.mixed_approaches hd hv)
    rw [qsq, dot_boostMomentum_sub_restMomentum hp.hm hq.le] at h
    exact h
  have heq := tendsto_nhds_unique hsoft (htC.congr' (hcanonical.mono fun _ h => h.symm))
  change Family.Ib.soft P H D = (Family.Ib.fixed P H : ℂ)
  rw [Family.soft, heq]
  exact_mod_cast hp.mixed_scalar_zero

end QED.FourLoop.MuonTau

end
