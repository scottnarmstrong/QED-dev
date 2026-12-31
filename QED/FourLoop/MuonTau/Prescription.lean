module

public import QED.FourLoop.MuonTau.Prescription.Mirror
public import QED.FourLoop.MuonTau.Prescription.Selected

/-! Regularity of the four selected prescription limits with arbitrary heavier leptons. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped Classical Matrix

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction)
open Lepton (HeavyLepton leptonFlavors)
open Graded (Grading leptonRep)
open LeptonFamilies
open ChainProof (CovFamily IsPairQ)
open ChainProof.SetECtNumLink (LinkDiff)
open TwoLoop.PauliZero (restMomentum)
open GradedProof.X1D (pairY)
open PowerCounting PowerCounting.Joint PowerCounting.Plane
open Minkowski (dot dot_eq)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The physical bounds and the two cancellations ensure arbitrary-flavour admissibility. -/
theorem Physical.admissible (hp : Physical P H) : Admissible P (leptonFlavors P H) leptonRep :=
  admissible_leptonFlavors hp.hm hp.photon (hp.photon.trans hp.ordered)
    hp.electron.first hp.electron.second hp.heavy (fun i => (hp.pairs i).first)
    (fun i => (hp.pairs i).second) hp.electron.charge hp.electron.mass
    (fun i => (hp.pairs i).charge) (fun i => (hp.pairs i).mass)

variable {G : Family}

/-- Each selected graph is proper, with blocked counterterms on the levels it reads. -/
theorem Family.selected_blocked (hd : Lower P H D) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (g : Grading κ) (hg : Graded.gradedOrder κ g = 9)
    (hs : G.select C g) :
    WickModel.IsOnePI C ∧ Blocked (leptonFlavors P H) (G.terms P H D) g leptonRep C :=
  ⟨hs.1, Family.blocked hs hg hd⟩

/-- The contour vertex is the prescription limit on the entire open vertex cone. -/
theorem Family.cone_limit (hp : Physical P H) (hd : Lower P H D) {p' p : Momentum}
    (h : VertexCone P (leptonFlavors P H) p' p) :
    G.limit P H (G.terms P H D) p' p
      (selectedConeVertex P (leptonFlavors P H) (G.terms P H D) G.select 9 p' p) :=
  selectedConeVertex_limit hp.admissible (Family.selected_blocked hd) h

/-- On-shell pairs with positive transfer are in the vertex cone. -/
theorem Physical.cone_of_pair (hp : Physical P H) {p' p : Momentum} (h : IsPairQ P.m p' p) :
    VertexCone P (leptonFlavors P H) p' p :=
  hp.admissible.vertex_shell h.1 h.2.1 h.2.2.2.2.le

/-- The actual selected limit exists, is unique and is Lorentz covariant. -/
theorem Family.covariance (hp : Physical P H) (hd : Lower P H D) :
    CovFamily P.m (G.limit P H (G.terms P H D)) := by
  refine ⟨hp.hm, fun p' p h => ⟨_, Family.cone_limit hp hd (hp.cone_of_pair h)⟩,
    fun _ _ _ _ _ hv hw => (Family.vertex_eq hv).symm.trans (Family.vertex_eq hw), ?_⟩
  intro M S T hM p' p hs _ _ V W hv hw μ
  have hc := hp.cone_of_pair hs
  have hc' := hc.move (Frame.spin_orth hM)
  have hv' := (Family.vertex_eq hv).symm.trans (Family.vertex_eq (Family.cone_limit hp hd hc))
  have hw' := (Family.vertex_eq hw).symm.trans (Family.vertex_eq (Family.cone_limit hp hd hc'))
  rw [hv', hw']
  exact selectedConeVertex_move hp.admissible (Family.selected_blocked hd) hM hc μ

/-- The entrywise limit representative is differentiable at the pair of rest momenta. -/
theorem Family.link (hp : Physical P H) (hd : Lower P H D) :
    LinkDiff P.m (G.vertex P H (G.terms P H D)) := by
  intro μ i j
  let W : Momentum × Momentum → Data 2 := fun x => pairY x.1 x.2
  let x := (restMomentum P.m, restMomentum P.m)
  have hw : DifferentiableAt ℝ W x := by
    apply differentiableAt_pi.mpr
    intro s
    fin_cases s
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  have hr : VertexCone P (leptonFlavors P H) (restMomentum P.m) (restMomentum P.m) := by
    apply hp.admissible.vertex_shell <;> simp [restMomentum, dot_eq, pow_two] <;> rfl
  have hc : VertexCone P (leptonFlavors P H) (W x 0) (W x 1) := hr
  have h : DifferentiableAt ℝ
      (fun y : Data 2 => G.vertex P H (G.terms P H D) (y 0) (y 1) μ i j) (W x) := by
    refine (selectedConeVertex_differentiable hp.admissible
      (Family.selected_blocked (G := G) hd) hc μ i j).congr_of_eventuallyEq ?_
    filter_upwards [cone_open hc] with y hy
    exact congrArg (fun V => V μ i j) (Family.vertex_eq (Family.cone_limit hp hd hy))
  exact h.comp x hw

/-- The regularity obligations of all four selected families at fixed regulators. -/
theorem prescription : Prescription := by
  intro G n P H D hp hd _
  exact ⟨Family.covariance hp hd, G.mirror P H (G.terms P H D), Family.link hp hd⟩

end QED.FourLoop.MuonTau

end
