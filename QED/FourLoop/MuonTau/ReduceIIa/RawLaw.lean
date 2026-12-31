module

public import QED.FourLoop.MuonTau.ReduceIIa.Rows
public import QED.GradedProof.LeptonFamilies.ChargeShell
public import QED.GradedProof.LeptonFamilies.Leptons
public import QED.FourLoop.Roster.SoftPhysical

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Complex Matrix
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Graded QED.LeptonFamilies QED.PowerCounting
open QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.RealForm
open QED.PowerCounting.Source QED.TwoLoop.ReflCovariance
open QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainProof QED.ChainProof.SetEFixed QED.ChainProof.Conj
open QED.Dirac QED.GradedProof.SE2Real
open QED.TwoLoop.LimitCovariance
open scoped Classical ComplexConjugate

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Grading κ}
variable {p' p : Momentum}

/-- The raw II(a) graphs use only the lower, block-constant electron entries. -/
theorem raw_blockedIIa (hd : Lower P H D) (hc : IsOnePI C) (hs : IsSetIIa C g)
    (hg : gradedOrder κ g = 9) : Blocked (leptonFlavors P H) D g leptonRep C := by
  intro φ _ t hn
  have hl : level g t.1 = g ⟨t.1, hn⟩ := by simp [level, hn]
  rw [hl]
  have hl' := Family.support (G := .IIa) ⟨hc, Or.inl hs⟩ hg ⟨t.1, hn⟩
  exact hd.1 _ _ (hl'.resolve_right fun h => hs.not_openLineOnly h.2.1.1)

theorem raw_admissible (hp : Physical P H) :
    Admissible P (leptonFlavors P H) leptonRep :=
  admissible_leptonFlavors hp.hm hp.photon (hp.photon.trans hp.ordered)
    hp.electron.first hp.electron.second hp.heavy (fun i => (hp.pairs i).first)
    (fun i => (hp.pairs i).second) hp.electron.charge hp.electron.mass
    (fun i => (hp.pairs i).charge) (fun i => (hp.pairs i).mass)

/-- The prescription-free selected part in the same order and graph selection. -/
def rawPart (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (e : Pins 1 1) : ℂ :=
  ∑ N ∈ Finset.range 10, (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range 10).filter
          (fun g => gradedOrder κ g = 9),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter (fun C => IsOnePI C ∧ IsSetIIa C g),
          ((fermionSign C : ℤ) : ℂ) * limitValue P (leptonFlavors P H) D C g
            (fun _ => p') (fun _ => p) (fun _ => p' - p) e.1 e.2.1 e.2.2

def rawVertex (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) (p' p : Momentum) : Vertex :=
  fun μ => Matrix.of fun i j => (1 / I) * rawPart P H D p' p (fun _ => i, fun _ => j, fun _ => μ)

/-- The prescription limit of the raw selection on its admissible cone. -/
theorem raw_tendsto (hp : Physical P H) (hd : Lower P H D)
    (hr : VertexCone P (leptonFlavors P H) p' p) :
    OrderNine.Approaches (rawIIa P H D p' p) (rawVertex P H D p' p) := by
  intro μ i j
  simp only [rawIIa, rawVertex, familyVertex, Matrix.of_apply, selectedPart, rawPart]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_)
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  obtain ⟨hi, hs⟩ := (Finset.mem_filter.mp hc).2
  exact limitValue_tendsto _ _ _ hp.blocks (raw_blockedIIa hd hi hs (Finset.mem_filter.mp hg).2)
    (.of_one hi (by decide)) ((raw_admissible hp).vertex_clear hi hr)

/-- The covariance of one selected graph in the arbitrary-flavour model. -/
theorem raw_graph_cov (hp : Physical P H) (hd : Lower P H D)
    {M : RealMat} {S T : Mat} (h : IsSpinLift M S T)
    (hr : VertexCone P (leptonFlavors P H) p' p) (hi : IsOnePI C)
    (hs : IsSetIIa C g) (hg : gradedOrder κ g = 9) :
    Covariant M S T
      (fun e : Pins 1 1 => limitValue P (leptonFlavors P H) D C g (fun _ => p') (fun _ => p)
        (fun _ => p' - p) e.1 e.2.1 e.2.2)
      (fun e : Pins 1 1 => limitValue P (leptonFlavors P H) D C g (fun _ => M *ᵥ p') (fun _ => M *ᵥ p)
        (fun _ => M *ᵥ p' - M *ᵥ p) e.1 e.2.1 e.2.2) := by
  have ha := raw_admissible hp
  have ht := ha.vertex_ray hi (hr.move (spin_orth h))
  have hm := limitValue_covariant ha (raw_blockedIIa hd hi hs hg)
    (.of_one hi (by decide)) h (ha.vertex_ray hi hr)
    (by simpa only [act_const, Matrix.mulVec_sub] using ht)
  intro e
  simpa only [act_const, Matrix.mulVec_sub] using hm e

/-- Covariance is preserved by the finite selected sum. -/
theorem raw_part_cov (hp : Physical P H) (hd : Lower P H D)
    {M : RealMat} {S T : Mat} (h : IsSpinLift M S T)
    (hr : VertexCone P (leptonFlavors P H) p' p) :
    Covariant M S T (rawPart P H D p' p) (rawPart P H D (M *ᵥ p') (M *ᵥ p)) := by
  unfold rawPart
  refine covariant_sum _ fun N _ => covariant_scale _ ?_
  refine covariant_sum _ fun κ _ => covariant_sum _ fun g hg => covariant_sum _ fun C hc => covariant_scale _ ?_
  obtain ⟨hi,hs⟩ := (Finset.mem_filter.mp hc).2
  exact raw_graph_cov hp hd h hr hi hs (Finset.mem_filter.mp hg).2

/-- Lorentz covariance of the selected prescribed vertex. -/
theorem raw_move (hp : Physical P H) (hd : Lower P H D)
    {M : RealMat} {S T : Mat} (h : IsSpinLift M S T)
    (hr : VertexCone P (leptonFlavors P H) p' p) (μ : Fin 4) :
    S * rawVertex P H D (M *ᵥ p') (M *ᵥ p) μ * T = vecAct M (rawVertex P H D p' p) μ := by
  have hv := raw_part_cov hp hd h hr
  have he : rawVertex P H D (M *ᵥ p') (M *ᵥ p) μ =
      T * vecAct M (rawVertex P H D p' p) μ * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hx := covariant_scale (1 / I) hv (embed (i,j,μ))
    rw [← embed.sum_comp] at hx
    simp only [Fintype.sum_prod_type, embed_action] at hx
    change rawVertex P H D (M *ᵥ p') (M *ᵥ p) μ i j = ∑ α, ∑ β, ∑ ν,
      T i α * S β j * (M μ ν : ℂ) * rawVertex P H D p' p ν α β at hx
    rw [hx]
    simp only [vecAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

/-- Reality of the selected prescribed vertex, using the full regulator blocks. -/
theorem raw_sharp (hp : Physical P H) (hd : Lower P H D)
    (hr : VertexCone P (leptonFlavors P H) p' p) (μ : Fin 4) :
    sharp (rawVertex P H D p' p μ) = rawVertex P H D p' p μ := by
  have hskew : Skew (rawPart P H D p' p) := by
    unfold rawPart
    refine Skew.sum _ _ fun N _ => Skew.mul _ (by rw [map_inv₀, map_natCast]) ?_
    refine Skew.sum _ _ fun κ _ => Skew.sum _ _ fun g hg =>
      Skew.sum _ _ fun C hc => Skew.mul _ (by rw [map_intCast]) ?_
    obtain ⟨hi, hs⟩ := (Finset.mem_filter.mp hc).2
    exact limitValue_conj (raw_admissible hp) (raw_blockedIIa hd hi hs (Finset.mem_filter.mp hg).2)
      (.of_one hi (by decide)) ((raw_admissible hp).vertex_ray hi hr)
  have hx := Skew.normalize hskew
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i,j,μ))
  unfold transform RealForm.mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type, embed_action] at he
  exact (vertex_sum (rawVertex P H D p' p) μ i j).symm.trans he

/-- Every raw II(a) vertex is the selected sum of the checked roster. -/
theorem rawIIa_selector (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (ε : ℝ) (μ : Fin 4) :
    rawIIa P H D p' p ε μ = familyVertex {P with ε} (leptonFlavors P H) D
      (selects (only roster .IIa)) 9 p' p μ := by
  rw [rawIIa_rows, signed_vertex]
  ext i j
  simp only [repList, List.map_map, Function.comp_def, Entry.actual, Matrix.of_apply]

/-- Covariance, reversal and reality of the raw marked sum at fixed regulators. -/
theorem raw_law (hp : Physical P H) (hd : Lower P H D) (E : OrderNine.Ct) :
    Soft.Law (fun _ _ => rawIIa P H D) P E := by
  have hr {p' p} (h : IsPairQ P.m p' p) : VertexCone P (leptonFlavors P H) p' p :=
    (raw_admissible hp).vertex_shell h.1 h.2.1 h.2.2.2.2.le
  have hv {p' p} (hs : IsPairQ P.m p' p) := raw_tendsto hp hd (hr hs)
  refine ⟨⟨hp.hm, fun _ _ hs => ⟨_, hv hs⟩, fun _ _ _ _ _ h k => Soft.unique h k, ?_⟩, ?_, ?_⟩
  · intro M S T hM p' p hs ho hi V W hV hW μ
    rw [Soft.unique hV (hv hs), Soft.unique hW (hv (Joint.lift_pair hM hs ho hi))]
    exact raw_move hp hd hM (hr hs) μ
  · intro p' p _ V W hV hW μ
    refine chargeConj_lim_eq_of_eventually
      (X := fun ε => rawIIa P H D p' p ε μ) (Y := fun ε => rawIIa P H D p p' ε μ)
      (hV μ) (hW μ) (.of_forall fun ε => ?_)
    rw [rawIIa_selector, rawIIa_selector]
    exact GradedMirror.chargeConj_familyVertex {P with ε} (leptonFlavors P H) D _
      (fun _ _ hs => Mirror.grade (T := roster) Mirror.checked hs)
      (fun _ _ hs => (included _ hs).1.1.1.1) _ _ _ _
  · intro p' p hs V hV μ
    rw [Soft.unique hV (hv hs)]
    exact raw_sharp hp hd (hr hs) μ

end QED.FourLoop.MuonTau

end
end
