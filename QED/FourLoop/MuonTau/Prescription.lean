module

public import QED.FourLoop.MuonTau.Links
public import QED.GradedProof.LeptonFamilies.Joint
import QED.ChainProof.SetEMirror
import QED.ChainProof.GradedMirrorConj

/-! Regularity of the four selected prescription limits with arbitrary heavier
leptons, via finite sums of contour limits and charge conjugation. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane
open QED.PowerCounting.Joint QED.Dirac QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetALinkV
open scoped Classical Matrix

namespace QED.LeptonFamilies

noncomputable section

variable {nf na : ℕ} {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {K : ℕ} {rep : F → F}
variable {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction nf na κ → Grading κ → Prop}

/-- Sum the contour limits with the weights of the selected graded part. -/
def selectedLimitPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (nf na : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * limitValue P Φ D C g po pi q a b μ

theorem selectedLimitPart_tendsto {po pi : Fin nf → Vec} {q : Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po pi q a b μ))) :
    Tendsto (fun ε => selectedPart {P with ε} Φ D nf na Sel K po pi q a b μ)
      (𝓝[>] 0) (𝓝 (selectedLimitPart P Φ D nf na Sel K po pi q a b μ)) := by
  unfold selectedPart selectedLimitPart
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimitPart_differentiable {r : ℕ}
    {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      DifferentiableAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0) :
    DifferentiableAt ℝ (fun t => selectedLimitPart P Φ D nf na Sel K (po t) (pi t) (q t) a b μ) 0 := by
  unfold selectedLimitPart
  refine DifferentiableAt.fun_sum fun n _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun g hg =>
    DifferentiableAt.fun_sum fun C hc => DifferentiableAt.const_mul ?_ _
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimitPart_covariant {M : RealMat} {S T : Mat}
    {po pi po' pi' : Fin nf → Vec} {q q' : Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Covariant M S T (fun e => limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2)
        (fun e => limitValue P Φ D C g po' pi' q' e.1 e.2.1 e.2.2)) :
    Covariant M S T (fun e => selectedLimitPart P Φ D nf na Sel K po pi q e.1 e.2.1 e.2.2)
      (fun e => selectedLimitPart P Φ D nf na Sel K po' pi' q' e.1 e.2.1 e.2.2) := by
  unfold selectedLimitPart
  refine covariant_sum _ fun N _ => covariant_scale _ ?_
  refine covariant_sum _ fun κ _ => covariant_sum _ fun g hg => covariant_sum _ fun C hc =>
    covariant_scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

section Vertex

variable {V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction 1 1 κ → Grading κ → Prop}

/-- The selected vertex constructed from the summed contour limits. -/
def selectedConeVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (p' p : Vec) (μ : Fin 4) : Mat :=
  Matrix.of fun i j => (1 / Complex.I) * selectedLimitPart P Φ D 1 1 V K
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

variable (hA : Admissible P Φ rep)
variable (hV : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
  gradedOrder κ g = K → V C g → IsOnePI C ∧ Blocked Φ D g rep C)

include hA hV

theorem selectedConeVertex_limit {p' p : Vec} (h : VertexCone P Φ p' p) :
    IsFamilyVertexLimit P Φ D V K p' p (selectedConeVertex P Φ D V K p' p) := by
  intro μ i j
  refine Tendsto.const_mul _ (selectedLimitPart_tendsto fun C g hg hc => ?_)
  obtain ⟨ho, hb⟩ := hV C g hg hc
  exact limitValue_tendsto _ _ _ hA.toBlocks hb (.of_one ho (by decide))
    (hA.vertex_clear ho h)

theorem selectedConeVertex_differentiable {x : Data 2} (h : VertexCone P Φ (x 0) (x 1))
    (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Data 2 => selectedConeVertex P Φ D V K (y 0) (y 1) μ i j) x := by
  apply Joint.translate
  unfold selectedConeVertex
  simp only [Matrix.of_apply]
  refine DifferentiableAt.const_mul (selectedLimitPart_differentiable fun C g hg hc => ?_) _
  obtain ⟨ho, hb⟩ := hV C g hg hc
  exact limitValue_differentiable _ _ _ hA.toBlocks hb (.of_one ho (by decide))
    (by simpa using hA.vertex_clear ho h)
    (((Chart.const (x 0)).add (Chart.port 0)).vertex_path ((Chart.const (x 1)).add (Chart.port 1)))

/-- Lorentz covariance for a selection, using the clear rays for each graph. -/
theorem selectedConeVertex_move {p' p : Vec} {M : RealMat} {S T : Mat}
    (h : IsSpinLift M S T) (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    S * selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (selectedConeVertex P Φ D V K p' p) μ := by
  have he : selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ =
      T * vecAct M (selectedConeVertex P Φ D V K p' p) μ * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := covariant_scale (1 / Complex.I) (selectedLimitPart_covariant
      (P := P) (Φ := Φ) (D := D) (Sel := V) (K := K)
      (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p)
      (po' := fun _ => M *ᵥ p') (pi' := fun _ => M *ᵥ p) (q' := fun _ => M *ᵥ p' - M *ᵥ p)
      (M := M) (S := S) (T := T)
      fun C g hg hc => by
        obtain ⟨ho, hb⟩ := hV C g hg hc
        have ht := hA.vertex_ray ho (hr.move (spin_orth h))
        have hh := limitValue_covariant hA hb
          (.of_one ho (by decide)) h (hA.vertex_ray ho hr)
          (by simpa only [act_const, Matrix.mulVec_sub] using ht)
        intro e
        simpa only [act_const, Matrix.mulVec_sub] using hh e) (embed (i, j, μ))
    rw [← embed.sum_comp] at hv
    simp only [Fintype.sum_prod_type, embed_action] at hv
    change selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ i j = ∑ α, ∑ β, ∑ ν,
      T i α * S β j * (M μ ν : ℂ) * selectedConeVertex P Φ D V K p' p ν α β at hv
    rw [hv]
    simp only [vecAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

end Vertex
end
end QED.LeptonFamilies

end


@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical Matrix

namespace QED.FourLoop

open WickModel (Contraction)
open Graded (Grading)
open ChainProof.Conj (ccC)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Grading κ}

theorem onOpenLine_ccC (t : Fin N) : OnOpenLine (ccC C) t ↔ OnOpenLine C t := by
  simp only [OnOpenLine, ChainProof.Conj.ccC_fst, Equiv.Perm.sameCycle_inv]

theorem sameElement_ccC (s t : Fin N) : SameElement (ccC C) s t ↔ SameElement C s t := by
  simp only [SameElement, ChainProof.Conj.ccC_fst, Equiv.Perm.sameCycle_inv]

theorem isVPElement_ccC (k : ℕ) (x y : Wick.PhotonSlot κ) :
    IsVPElement (ccC C) g k x y ↔ IsVPElement C g k x y := by
  simp only [IsVPElement, onOpenLine_ccC, sameElement_ccC, ChainProof.Conj.ccC_snd]

theorem isSetIIa_ccC : IsSetIIa (ccC C) g ↔ IsSetIIa C g := by
  simp only [IsSetIIa, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isSetIIc_ccC : IsSetIIc (ccC C) g ↔ IsSetIIc C g := by
  simp only [IsSetIIc, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isSetIb_ccC : IsSetIb (ccC C) g ↔ IsSetIb C g := by
  simp only [IsSetIb, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isLevelTwoInsertion_ccC : IsLevelTwoInsertion (ccC C) g ↔ IsLevelTwoInsertion C g := by
  simp only [IsLevelTwoInsertion, ChainProof.SetEMirror.isOpenLineOnly_ccC_iff]

namespace MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open ChainProof (IsMirrorRel chargeConj_lim_eq_of_eventually)

/-- Charge conjugation preserves the selection, at every grading. -/
theorem Family.select_ccC (G : Family) : G.select (ccC C) g ↔ G.select C g := by
  cases G <;>
    simp only [Family.select, ChainProof.GradedMirror.isOnePI_ccC_iff,
      ChainProof.Conj.isVPChain_ccC_iff, isSetIb_ccC, isSetIIa_ccC, isSetIIc_ccC,
      isLevelTwoInsertion_ccC]

/-- The fixed-prescription mirror identity passes to the selected limits. -/
theorem Family.mirror (G : Family) {n : ℕ} (P : Params) (H : Fin n → HeavyLepton)
    (D : Terms n) : IsMirrorRel P.m (G.limit P H D) := by
  intro p' p _ V W hv hw μ
  refine chargeConj_lim_eq_of_eventually
    (X := fun ε => Graded.familyVertex {P with ε} (leptonFlavors P H) D G.select 9 p' p μ)
    (Y := fun ε => Graded.familyVertex {P with ε} (leptonFlavors P H) D G.select 9 p p' μ)
    (hv μ) (hw μ) (.of_forall fun ε => ?_)
  exact ChainProof.GradedMirror.chargeConj_familyVertex {P with ε} (leptonFlavors P H) D _
    (fun _ _ h => (G.select_ccC).mpr h) (fun _ _ h => h.1) _ _ _ _

end MuonTau
end QED.FourLoop

end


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
