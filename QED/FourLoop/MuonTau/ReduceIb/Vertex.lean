module

public import QED.FourLoop.MuonTau.ReduceIb.FirstInput
public import QED.FourLoop.MuonTau.ReduceIb.Tensor

@[expose] public section

open QED.WickModel QED.Graded QED.ChainProof QED.OneLoop
open QED.ChainPilot.Mixed QED.ChainPilot.Dispersion
open QED.TwoLoop QED.TwoLoop.NestedVP QED.TwoLoop.VPHalfAtAssembly
open QED.LeptonFamilies (own)
open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}

theorem Physical.first_even (h : Physical P H) (he : 0 < P.ε) (ht : P.ε ≤ 1) (k : Momentum) :
    gradedPol P H D 1 P.ε (-k) = gradedPol P H D 1 P.ε k := by
  obtain ⟨A,B,_,_,hAB⟩ := h.first_simple (D := D)
  rw [hAB _ he ht, hAB _ he ht]
  funext u v
  simp only [vpT, dot_neg, Pi.neg_apply, neg_mul_neg]

theorem Physical.second_even (h : Physical P H) (hd : Lower P H D)
    (he : 0 < P.ε) (ht : P.ε ≤ 1) (k : Momentum) :
    gradedPol P H D 2 P.ε (-k) = gradedPol P H D 2 P.ε k := by
  obtain ⟨W,hW⟩ := h.second_spectrum hd
  rw [hW _ he ht, hW _ he ht]
  funext u v
  simp only [gap, Nat.sub_self,pow_zero,Pair.tensor_apply,dot_neg,Pi.neg_apply,
    ofReal_neg,mul_neg,neg_mul,neg_neg]

/-- Recombine the two ordered insertion tensors and the three photon lines. -/
theorem sum_block_nested (E : Option (Fin n) → OrderNine.Ct)
    (h : Physical P H) (hd : Lower P H D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b))
    (p' p : Momentum) (t : Ends) (k : Momentum) :
    (∑ j : Label, ∑ d : Keys, along P p' p t d k *
      blockInput E P H D (left j) k d.2.1 * blockInput E P H D (right j) k d.2.2) =
      ChainPilot.Dispersion.integrand P (mixedInsertion P H D) p' p P.ε k t.2.2 t.1 t.2.1 := by
  rw [Finset.sum_comm]
  change _ = entry P p' p k t (mixedInsertion P H D P.ε k)
  simp only [fun d : Keys => orders (fun A => blockInput E P H D A k d.2.1)
    (fun A => blockInput E P H D A k d.2.2) (along P p' p t d k),
    first_input E h he, second_input E h hd he hE, h.first_even he ht,
    h.second_even hd he ht, Finset.sum_add_distrib, mixedInsertion, entry_add, ← combine_eq]
  rfl

/-- The positive-prescription order-nine vertex equals the dispersion vertex
with both ordered polarization products. -/
theorem Physical.mixed_vertex (h : Physical P H) (hd : Lower P H D)
    (he : 0 < P.ε) (ht : P.ε ≤ 1) (p' p : Momentum) :
    Graded.familyVertex P (Lepton.leptonFlavors P H) D Family.Ib.select 9 p' p =
      ChainPilot.Dispersion.vertex P (mixedInsertion P H D) p' p P.ε := by
  classical
  choose E hE using fun b => (h.mixed_own_physical b).toRegulated.lower_exists
  rw [mixed_table_eq]
  funext μ
  ext i j
  let t : Ends := (i,j,μ)
  have hw := wickWith (Lepton.leptonFlavors P H) P D rfl p' p t
  change _ = (1/I) * energyFirstIntegral (fun k =>
    ChainPilot.Dispersion.integrand P (mixedInsertion P H D) p' p P.ε k μ i j)
  rw [show Graded.familyVertex P (Lepton.leptonFlavors P H) D (selects table) 9 p' p μ i j =
    (1/I) * ∑ k : Label, jointEnergyFirstIntegral (L (left k) (right k))
      (rawWith (Lepton.leptonFlavors P H) P D (left k) (right k) p' p t) from hw]
  congr 1
  have hr (j : Label) := reduceWith E h hd he ht hE p' p t j
  have heq := NestedVP.energyFirstIntegral_finsetSum Finset.univ
    (fun j k => ∑ d : Keys, along P p' p t d k *
      blockInput E P H D (left j) k d.2.1 * blockInput E P H D (right j) k d.2.2)
    (fun j _ => (hr j).outer)
  simp only [sum_block_nested E h hd he ht hE] at heq
  rw [heq]
  exact Finset.sum_congr rfl fun j _ => (hr j).value

/-- Prescription limits of the selected vertex are the actual dispersion limits. -/
theorem Physical.mixed_approaches (h : Physical P H) (hd : Lower P H D)
    {p' p : Momentum} {V : Vertex} (hv : Family.Ib.limit P H D p' p V) :
    OrderNine.Approaches (ChainPilot.Dispersion.vertex P (mixedInsertion P H D) p' p) V := by
  intro μ i j
  refine (hv μ i j).congr' ?_
  filter_upwards [ev_pos_le_one] with ε hε
  have hp : Physical {P with ε} H :=
    ⟨⟨h.he,h.hm,h.heavy,h.electron,h.pairs⟩,h.photon,h.ordered,h.small⟩
  have he := Physical.mixed_vertex (P := {P with ε}) (H := H) (D := D)
    hp hd hε.1 hε.2 p' p
  exact congrArg (fun X : Vertex => X μ i j) he

end

end QED.FourLoop.MuonTau

end
