/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispSpectrum

/-!
# The prescription limit of the outer energy-first integral

A spectral representation at positive prescription and one spacelike
tensor component give the projected integrated value. This argument
keeps the prescribed order of the energy and space integrations.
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


open QED.ChainProof.SetANestedAt QED.OrderNine

def integrand (P : Params) (U : Current) : Family := fun p' p ε k μ =>
  vertexChain P.e μ (electronPropagator P.m ε (p'+k)) (electronPropagator P.m ε (p+k)) (U ε k)

def vertex (P : Params) (U : Current) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j => (1/I) * energyFirstIntegral fun k => integrand P U p' p ε k μ i j

def MetricLimit (U : Current) (R : ℝ → ℝ) : Prop := ∀ s, 0 < s →
  Tendsto (fun ε => U ε (spVec s) 2 2) (𝓝[>] 0) (𝓝 (R s:ℂ))

def Representation (P : Params) (n : ℕ) (U : Current) : Prop :=
  ∃ W : Pair (floor P) n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, U ε k = photon P n W.F W.G ε k

variable {P : Params} {U : Current} {R : ℝ → ℝ} {n : ℕ}

theorem HasSpectrum.representation (h : HasSpectrum P n U) (hn : 1 ≤ n) :
    Representation P n (dressed P U) := by
  obtain ⟨W,hw⟩ := h
  refine ⟨W,fun ε he h1 k => ?_⟩
  rw [dressed,hw ε he h1]
  exact dressed_gap P hn W ε k

theorem photon_space (P : Params) (n : ℕ) (F G : Scalar) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    photon P n F G ε (spVec s) 2 2 =
      photonScalar P.mγ P.Λ ε (spVec s)^(n+1) * F ε s := by
  rw [photon,dot_spVec hs.le]
  simp [gPhoton,Spectral.lower,Minkowski.metric,Minkowski.lower,spVec]

theorem scalar_lim (P : Params) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε => photonScalar P.mγ P.Λ ε (spVec s)) (𝓝[>] 0)
      (𝓝 (photonD P.mγ P.Λ s:ℂ)) := by
  have hk : 0 < Minkowski.dot (spVec s) (spVec s) := by rw [dot_spVec hs.le]; exact hs
  have ht := KS.prop_lim P hk 2 2
  have he (ε : ℝ) : prop P ε (spVec s) 2 2 = photonScalar P.mγ P.Λ ε (spVec s) := by
    rw [prop,photonPropagator_eq_metric_mul]
    simp [Minkowski.metric]
  have h0 : photonScalar P.mγ P.Λ 0 (spVec s) = (photonD P.mγ P.Λ s:ℂ) := by
    simp [photonScalar,dot_spVec hs.le,photonD,one_div]
  simpa only [he,h0] using ht

theorem Representation.projects (hu : Representation P n U) (hp : Positive P)
    (he : P.e ≠ 0) (hn : 1 ≤ n) (hr : MetricLimit U R) :
    Results P (vertex P U) R ∧ Stable P.m (integrand P U) := by
  obtain ⟨W,hw⟩ := hu
  have hs : Spacelike P n W.F R := by
    intro s h
    have hf := W.metric.at_zero hp.lo h.le
    refine tendsto_nhds_unique (hr s h) ((((scalar_lim P h).pow (n+1)).mul hf).congr' ?_)
    filter_upwards [ev_pos_le_one] with ε ht
    rw [hw ε ht.1 ht.2,photon_space P n W.F W.G h]
  have hR := results hp he hn W.metric W.longitudinal hs
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p' p k μ i j,
      entry P n W.F W.G p' p ε k μ i j = integrand P U p' p ε k μ i j := by
    filter_upwards [ev_pos_le_one] with ε h p' p k μ i j
    rw [entry,integrand,hw ε h.1 h.2]
  have hv (p' p : Vec) (V : VM) :
      Approaches (integrated P n W.F W.G p' p) V ↔ Approaches (vertex P U p' p) V := by
    have hh (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) :
        integrated P n W.F W.G p' p ε = vertex P U p' p ε := by
      funext u
      ext i j
      simp only [integrated,vertex,Matrix.of_apply,integrand,entry,hw ε hε h1]
    constructor
    · exact fun h u i j => (h u i j).congr' (ev_pos_le_one.mono fun ε g => by rw [hh ε g.1 g.2])
    exact fun h u i j => (h u i j).congr' (ev_pos_le_one.mono fun ε g => by rw [← hh ε g.1 g.2])
  refine ⟨⟨?_,?_,?_⟩,(stable_entry hp hn W.metric W.longitudinal).congr
    fun a b _ => ht.mono fun _ h => h a b⟩
  · intro a b h
    obtain ⟨V,hV⟩ := hR.exists_limit _ _ h
    exact ⟨V,(hv _ _ _).mp hV⟩
  · intro L S T h a b hab h0 h1 V V' hV hV'
    exact hR.covariance _ _ _ h _ _ hab h0 h1 _ _ ((hv _ _ _).mpr hV) ((hv _ _ _).mpr hV')
  exact fun a b h _ hV => hR.pauli a b h _ ((hv _ _ _).mpr hV)
end
end QED.ChainPilot.Dispersion
end
