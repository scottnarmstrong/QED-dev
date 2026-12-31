module

public import QED.FourLoop.MuonTau.ReduceIIa.RawRead
public import QED.FourLoop.MuonTau.ReduceIIa.Contour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Complex
open QED.WickModel (Params Contraction fermionSign)
open QED.Graded
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine (Ct lower)
open QED.OrderNine.Campaign
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (Ends)
open QED.ChainProof.SetANest (routedIntegrand)
open QED.PowerCounting (Vec zeta CLoops Times)
open QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.TwoLoop

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {B : Host} {p' p : Momentum}

/-- All complete blocks of the polarization share the same photon momentum. -/
def blockRawIIa (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : Momentum) (t : Ends) (ℓ : Fin B.l → Momentum) :=
  ∑ d, Mixed.norm B.s * onHost P (E none) B p' p ℓ t d *
    ∏ i, ∑ j, I * Mixed.inner (blockParamsIIa P H j) (E j) (B.A i)
      (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i)

def blockFullIIa (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : Vec) (t : Ends) (w : CLoops B.l) :=
  ∑ d, Coil.body P (E none) B p' p w t d *
    ∏ i, ∑ j, I * Coil.insert (blockParamsIIa P H j) (E j) (B.A i)
      (carry B p' p w i) (pickLoop B w i) (d.2 i)

/-- The common contour avoids the poles of every block since its physical mass
is at least that of the electron. -/
theorem fits_block (hp : Physical P H) {b : Times B.l} (h : Fits P B p' p b)
    (i : Option (Fin n)) : Fits (blockParamsIIa P H i) B p' p b := by
  cases i with
  | none => exact h
  | some i => exact ⟨fun j => (h.electrons j).trans (hp.heavy i), h.photons⟩

/-- The block sum and the unchanged host have a continuation along the
prescription contour. -/
theorem block_full_test (hp : Physical P H) {b : Times B.l} (h : Fits P B p' p b)
    (E : Option (Fin n) → Ct) (t : Ends) :
    Test (fun ε => blockRawIIa {P with ε} H E B p' p t) b
      (blockFullIIa P H E B p' p t ∘ point b) := by
  intro x
  unfold Function.comp blockFullIIa blockRawIIa body onHost
  refine Continues.sum _ fun d _ => Continues.mul (Continues.mul (Continues.const _)
    (Continues.sum _ fun y _ => chain_lift (E none) h hp.electronPhysicalIIa.toRegulated x t d y)) ?_
  refine Continues.prod _ fun i _ => Continues.sum _ fun j _ => (Continues.const I).mul ?_
  simp only [feed_real]
  have h' := lift_inner ((fits_block hp h j).inner (block_physical hp j).toRegulated x i) (E j) (d.2 i)
  cases j <;> exact h'

/-- The signed representative is an absolutely integrable contour integral
with the block-summed marked photon. -/
theorem block_graph (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    {e : Entry N} (hr : Routed e B) (hB : B ∈ hostsIIa N)
    (hs : IsSetIIa e.row.rep e.row.grad) (hb : band P p' p) (t : Ends) :
    Integrable (blockFullIIa P H E B p' p t ∘ point (shift P B)) ∧
      Tendsto (fun ε => (e.sign : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D
        e.row.rep e.row.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) (𝓝[>] 0)
        (𝓝 (zeta ^ B.l * ∫ x, blockFullIIa P H E B p' p t (point (shift P B) x))) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := hr
  have ht : Tidy B := of_decide_eq_true (List.all_eq_true.mp (tidyIIa N) _ hB)
  have hfit := ht.fits hp.electronPhysicalIIa.toRegulated hb
  have hm := GradedProof.RPi4.le_leptonFlavors_mass P H hp.electron.first hp.electron.second hp.heavy
    (fun i => (hp.pairs i).first) (fun i => (hp.pairs i).second)
  have blocked : LeptonFamilies.Blocked (leptonFlavors P H) D e.row.grad leptonRep e.row.rep := by
    intro φ _ t hn
    have hl : PowerCounting.level e.row.grad t.1 = e.row.grad ⟨t.1, hn⟩ := by
      simp [PowerCounting.level, hn]
    rw [hl]
    have hl' := Family.support (G := .IIa) ⟨e.irreducible, Or.inl hs⟩ e.degree ⟨t.1, hn⟩
    have hlt := hl'.resolve_right fun h => hs.not_openLineOnly h.2.1.1
    exact hd.1 _ _ hlt
  have he (ε : ℝ) (x : PowerCounting.Loops B.l) :
      (fermionSign e.row.rep : ℂ) * routedIntegrand {P with ε} (leptonFlavors P H) D e.row.rep
        e.row.grad B.l (fun _ => p) (fun _ => p' - p) (hv.mom p' p x)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = blockRawIIa {P with ε} H E B p' p t x := by
    rw [integrand_painted hv hw (iia_host_one hB) {P with ε} (leptonFlavors P H) D (E none) rfl
      (block_levelZero hp hd none (E none) (hE none) 0)]
    unfold paintedRaw blockRawIIa
    refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [← Finset.mul_sum]
    refine congrArg (I * ·) ?_
    have hpε : Physical {P with ε} H :=
      ⟨⟨hp.he, hp.hm, hp.heavy, hp.electron, hp.pairs⟩, hp.photon, hp.ordered, hp.small⟩
    have hdε : Lower {P with ε} H D := hd
    have hEε (j : Option (Fin n)) : lower (blockParamsIIa {P with ε} H j) (E j) := by
      cases j <;> exact hE _
    rcases iia_host_piece hB i with ⟨hn,hc⟩ | ⟨j,hj⟩
    · exact painted_inner_loop hpε hdε E hEε _ hn hc _ _ _
    · have htree (A : Mixed.Piece) (q : Fin A.d → Momentum) (hA : A = .tree 1 j) :
          paintedInner {P with ε} (leptonFlavors P H) D A (feed B p' p x i) q (d.2 i) =
            ∑ k, Mixed.inner (blockParamsIIa {P with ε} H k) (E k) A (feed B p' p x i) q (d.2 i) := by
          subst A
          exact painted_inner_tree hpε hdε E hEε j _ _ _
      exact htree _ _ hj
  have h := routed_blocks hp.electronPhysicalIIa.toRegulated hm hp.blocks blocked
    (.of_one e.irreducible (by decide)) hv.loops (tags t) hi.unit (hv.mom p' p)
    (fun x => ChainProof.SetANest.lineMomentum₂_of_routing (hv.mom p' p) (hv.conserved hc p' p)
      (matrix X) (offset X p' p) (hv.map p' p) x)
    (hfit.on_graph hv) he (block_full_test hp hfit E t)
  rw [e.actual] at h
  exact h

end QED.FourLoop.MuonTau

end
end
