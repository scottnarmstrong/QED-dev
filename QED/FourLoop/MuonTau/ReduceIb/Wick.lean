module

public import QED.FourLoop.MuonTau.ReduceIb.Factors
public import QED.FourLoop.Groups.Labels

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open QED.Graded QED.OrderNine Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.TwoLoop QED.ChainProof.SetANest
open scoped Real QED.TwoLoop.Enumeration

namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable (Φ : Lepton.Flavors F)

omit [DecidableEq F] in
theorem flavors_splitWith (f : LoopColors F A → ℂ) (g : LoopColors F B → ℂ) (z : ℂ) :
    (∑ x : LoopPaint F A B, z * f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
    z * (∑ y, f y) * (∑ y, g y) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin A.n) (Fin B.n) F).symm.sum_comp,
    Fintype.sum_prod_type]
  conv_rhs => lhs;rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum];rfl

namespace Valid
variable (h : Valid X gr)
include h

theorem integrandWith (P : Params) (D : Counterterms F) (hm : Φ.mass Φ.openLine = P.m) (p' p : Momentum)
    (t : Ends) (ℓ : Fin (L A B) → Momentum) :
    (fermionSign C : ℂ) *
        routedIntegrand P Φ D C gr (L A B) (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      rawWith Φ P D A B p' p t ℓ := by
  classical
  rw [routedIntegrand,Graded.regulatedAmplitude,h.sum_flavWith Φ,h.signs]
  have he : ((((2*π)^(4*L A B)):ℝ):ℂ)⁻¹ = norm 1 * norm A.d * norm B.d :=
    norm_split A.d B.d
  simp only [h.amplitudeWith Φ P D _ p' p ℓ t hm,h.weightsWith Φ P,he,rawWith]
  rw [Finset.mul_sum,Finset.mul_sum]
  conv_lhs => arg 2; ext; rw [Finset.mul_sum,Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let a : LoopColors F A → ℂ := fun f =>
    weightWith Φ f * ∑ s, pieceTermWith Φ P D A (ℓ 0) (qa ℓ) d.2.1 f s
  let b : LoopColors F B → ℂ := fun f =>
    weightWith Φ f * ∑ s, pieceTermWith Φ P D B (ℓ 0) (qb ℓ) d.2.2 f s
  let z := outer P p' p (ℓ 0) t d * ((-1:ℂ)^A.n * (1/I) * norm A.d) *
    ((-1:ℂ)^B.n * (1/I) * norm B.d)
  trans z * (∑ f, a f) * (∑ f, b f)
  · rw [← flavors_splitWith]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold a b z outer
    exact amplitudes_mul ..
  · unfold innerWith z a b
    ring

theorem valueWith (ha : Aligned X) (hi : Invertible X) (P : Params) (D : Counterterms F)
    (hm : Φ.mass Φ.openLine = P.m)
    (p' p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P Φ D C gr (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral (L A B) (rawWith Φ P D A B p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.loops (h.mom p' p)
    (h.conserved ha p' p) (matrix X) hi.unit (offset X p' p) (h.map p' p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrandWith Φ P D hm p' p t))
end Valid

/-- The orbit sum over the two orders and all choices of insertion rows. -/
theorem wickWith (P : Params) (D : Counterterms F) (hm : Φ.mass Φ.openLine = P.m)
    (p' p : Momentum) (t : Ends) :
    Graded.familyVertex P Φ D (selects table) 9 p' p t.2.2 t.1 t.2.1 =
      (1/I) * ∑ j : Label, jointEnergyFirstIntegral (L (left j) (right j))
        (rawWith Φ P D (left j) (right j) p' p t) := by
  rw [signed_vertex, Matrix.of_apply, ← sum_tags table covered]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [repList, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun E he => ?_)
  obtain ⟨Y, hy, ha, hi⟩ := routed n E he
  exact hy.valueWith Φ ha hi P D hm p' p t

end QED.ChainPilot.Mixed

namespace QED.FourLoop.MuonTau

open ChainPilot.Mixed

/-- The approved selector and the mixed table give the same vertex at order nine. -/
theorem mixed_table_eq {n : ℕ} (P : Params) (H : Fin n → Lepton.HeavyLepton)
    (D : Terms n) (p' p : Momentum) :
    Graded.familyVertex P (Lepton.leptonFlavors P H) D Family.Ib.select 9 p' p =
    Graded.familyVertex P (Lepton.leptonFlavors P H) D (selects table) 9 p' p := by
  classical
  funext μ
  ext i j
  simp only [Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_))
  refine Finset.sum_congr (Finset.filter_congr fun C _ => ?_) fun _ _ => rfl
  constructor
  · intro h
    exact (mixed_selects_iff (Finset.mem_filter.mp hg).2 h.1).mpr h.2
  · intro h
    have hi := (subset table h).1.1
    exact ⟨hi, (mixed_selects_iff (Finset.mem_filter.mp hg).2 hi).mp h⟩

end QED.FourLoop.MuonTau

end
