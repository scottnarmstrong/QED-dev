module

public import QED.FourLoop.MuonTau.ReduceIIc.SoftSpectrum
public import QED.GradedProof.LeptonFamilies.ChargeShell

/-! The full selected flavour family is real on the external electron mass shell. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params Contraction fermionSign)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded QED.LeptonFamilies
open QED.PowerCounting.RealForm
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.GradedProof.SE2Real
open QED.ChainProof QED.ChainProof.SetECtNumLink QED.ChainProof.SetCPauli
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero
open QED.OneLoop
open Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

theorem Physical.admissibleIIc (hp : Physical P H) : Admissible P (leptonFlavors P H) leptonRep :=
  admissible_leptonFlavors hp.hm hp.photon (hp.photon.trans hp.ordered)
    hp.electron.first hp.electron.second hp.heavy (fun i => (hp.pairs i).first)
    (fun i => (hp.pairs i).second) hp.electron.charge hp.electron.mass
    (fun i => (hp.pairs i).charge) (fun i => (hp.pairs i).mass)

/-- The actual finite selection of graph limits, before the vertex normalization. -/
def selectedEntries (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (e : Pins 1 1) : ℂ :=
  ∑ N ∈ Finset.range (9 + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (9 + 1)).filter
          (fun g => gradedOrder κ g = 9),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter (fun C => G.select C g),
          ((fermionSign C : ℤ) : ℂ) * entries P (leptonFlavors P H) (G.terms P H D) C g
            (fun _ => p') (fun _ => p) (fun _ => p' - p) e

def selectedLimitIIc (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) : Vertex :=
  fun μ => Matrix.of fun i j => (1 / I) * selectedEntries G P H D p' p
    (fun _ => i, fun _ => j, fun _ => μ)

theorem selectedLimit_limit (G : Family) (hp : Physical P H) (hd : Lower P H D)
    {p' p : Momentum} (hs : IsPairQ P.m p' p) :
    G.limit P H (G.terms P H D) p' p (selectedLimitIIc G P H D p' p) := by
  have hA := hp.admissibleIIc
  have hc : VertexCone P (leptonFlavors P H) p' p :=
    hA.vertex_shell hs.1 hs.2.1 hs.2.2.2.2.le
  intro μ i j
  unfold familyVertex selectedPart selectedLimitIIc selectedEntries
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_)
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hC => Tendsto.const_mul _ ?_
  have hsel := (Finset.mem_filter.mp hC).2
  exact limitValue_tendsto _ _ _ hp.blocks (Family.blocked hsel (Finset.mem_filter.mp hg).2 hd)
    (.of_one hsel.1 (by decide)) (hA.vertex_clear hsel.1 hc)

theorem selectedSharp (G : Family) (hp : Physical P H) (hd : Lower P H D)
    {p' p : Momentum} (hs : IsPairQ P.m p' p) (μ : Fin 4) :
    sharp (G.vertex P H (G.terms P H D) p' p μ) = G.vertex P H (G.terms P H D) p' p μ := by
  rw [Family.vertex_eq (selectedLimit_limit G hp hd hs)]
  have hA := hp.admissibleIIc
  have hc : VertexCone P (leptonFlavors P H) p' p :=
    hA.vertex_shell hs.1 hs.2.1 hs.2.2.2.2.le
  have hx : Skew (selectedEntries G P H D p' p) := by
    unfold selectedEntries
    refine Skew.sum _ _ fun n _ => Skew.mul _ (by rw [map_inv₀, map_natCast]) ?_
    refine Skew.sum _ _ fun κ _ => Skew.sum _ _ fun g hg =>
      Skew.sum _ _ fun C hC => Skew.mul _ (by rw [map_intCast]) ?_
    have hsel := (Finset.mem_filter.mp hC).2
    exact limitValue_conj hA (Family.blocked hsel (Finset.mem_filter.mp hg).2 hd)
      (.of_one hsel.1 (by decide)) (hA.vertex_ray hsel.1 hc)
  have h := Skew.normalize hx
  refine Matrix.ext fun i j => ?_
  have he := h (embed (i,j,μ))
  unfold transform RealForm.mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type, embed_action] at he
  exact (vertex_sum (selectedLimitIIc G P H D p' p) μ i j).symm.trans he

theorem Family.soft_im_eq_zero (G : Family) (hp : Physical P H) (hd : Lower P H D)
    (hr : Regular G P H (G.terms P H D)) :
    (G.soft P H (G.terms P H D)).im = 0 := by
  let V := G.vertex P H (G.terms P H D)
  let c := 256 * (Real.pi : ℂ)^8 / (P.e : ℂ)^8
  have hv (p' p : Momentum) (hs : IsPairQ P.m p' p) : G.limit P H (G.terms P H D) p' p (V p' p) := by
    change G.limit P H (G.terms P H D) p' p (G.vertex P H (G.terms P H D) p' p)
    rw [Family.vertex_eq (selectedLimit_limit G hp hd hs)]
    exact selectedLimit_limit G hp hd hs
  have ht := (tendsto_pauliAtCanonical_linkProj (e := P.e) hr.covariance hr.differentiable
    (.of_forall fun x => hv x.1 x.2)).const_mul c
  have hi := Complex.continuous_im.continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique hi
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q)
  have hs := hr.covariance.isPairQ_canonical hQ
  have heq : CovFamily.canonicalLimit (G.limit P H (G.terms P H D)) P.m Q =
      V (boostMomentum P.m Q) (restMomentum P.m) :=
    hr.covariance.unique _ _ hs _ _ (hr.covariance.lim_canonicalLimit hQ) (hv _ _ hs)
  have hu := re_formFactorProj₂_of_sharp (m:=P.m) (p':=boostMomentum P.m Q)
    (p:=restMomentum P.m) (Y:=I • V (boostMomentum P.m Q) (restMomentum P.m)) P.e
    (fun μ => by rw [Pi.smul_apply,sharp_smul,selectedSharp G hp hd hs,conj_I,neg_smul])
  rw [formFactorProj₂_const_smul,I_mul_re,neg_eq_zero] at hu
  change 0 = (c * CovFamily.pauliAtCanonical (G.limit P H (G.terms P H D)) P.e P.m Q).im
  rw [CovFamily.pauliAtCanonical, heq, Complex.mul_im, hu]
  simp [c, ← ofReal_pow]

end QED.FourLoop.MuonTau

end

end
