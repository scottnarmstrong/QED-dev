module

public import QED.FourLoop.MuonTau.ReduceIIa.BlockCoil

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Complex
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine (Ct lower)
open QED.OrderNine.Campaign
open QED.Graded
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (Ends)
open QED.PowerCounting (Vec zeta)
open QED.PowerCounting.Detour
open QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {B : Host} {p' p : Momentum}

/-- The integrated insertion is a sum of whole physical blocks. -/
def blockDevice (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct) : Device :=
  fun A k a => ∑ j, Tube.Second.value (blockParamsIIa P H j) (E j) 0 A k a

def blockSeparate (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : Vec) (t : Ends) (y : Bundle B) :=
  ∑ d, core P (E none) B p' p t y.1 d *
    ∏ i, ∑ j, bead (blockParamsIIa P H j) (E j) (B.A i) (mark P B p' p y.1 i) (d.2 i) (y.2 i)

/-- The routed integration coordinates split into independent host and inner
coordinates, with the same unit Jacobian for the block sum. -/
theorem blocks_split (s : Function.Bijective (branches B)) (h : Tidy B)
    (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (p' p : Vec) (t : Ends) (y : Bundle B) :
    blockFullIIa P H E B p' p t (w P B (scatter s y)) = blockSeparate P H E B p' p t y := by
  have e (i : Fin B.r) := reduce_row s P h p' p y (h.2.2.1 i).1
  simp only [blockFullIIa, core_eq s h, carry, e, inner_loop s P h, blockSeparate, mark, line, mainLine, bead]

/-- At the marked photon momentum, each block has an integrable inner
polarization in the common strip, and its integral is the corresponding device. -/
theorem block_bead_good (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) (hf : Tube.Second.Fed B)
    (x : Coil.E B.s) (i : Fin B.r) (j : Option (Fin n)) (a : Mixed.Duo) :
    Integrable (bead (blockParamsIIa P H j) (E j) (B.A i) (mark P B p' p x i) a) ∧
      zeta ^ (B.A i).d * (∫ y, bead (blockParamsIIa P H j) (E j) (B.A i) (mark P B p' p x i) a y) =
        Tube.Second.value (blockParamsIIa P H j) (E j) 0 (B.A i) (mark P B p' p x i) a := by
  obtain ⟨l,hl⟩ := Tube.Second.at_mark P p' p x hf i
  obtain ⟨z,u,hz,hu⟩ := Tube.Second.photon_strip hp.electronPhysicalIIa.toRegulated (x l)
  rw [hl,hu]
  have hz' : z ∈ Tube.strip (Tube.Second.threshold (blockParamsIIa P H j)) :=
    (show |Tube.transverse z| < Tube.Second.threshold P / 2 from hz).trans_le
      (div_le_div_of_nonneg_right (block_threshold hp j) (by norm_num))
  exact Tube.Second.good (block_physical hp j).toRegulated (hE j) _ hz' u a

/-- Integrating the inner variables gives the sum device at the marked photon. -/
theorem block_fiber (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) (hf : Tube.Second.Fed B)
    (t : Ends) (x : Coil.E B.s) :
    zeta ^ (∑ i, (B.A i).d) * (∫ y : Side B, blockSeparate P H E B p' p t (x,y)) =
      placed P (E none) B p' p t (blockDevice P H E) x := by
  let A := fun (d : Keys B) (i : Fin B.r) (y : Coil.E (B.A i).d) =>
    ∑ j, bead (blockParamsIIa P H j) (E j) (B.A i) (mark P B p' p x i) (d.2 i) y
  have hi (d : Keys B) (i : Fin B.r) : Integrable (A d i) :=
    integrable_finsetSum _ fun j _ => (block_bead_good hp E hE hf x i j (d.2 i)).1
  have hprod (d : Keys B) : Integrable (fun y : Side B => ∏ i, A d i (y i)) :=
    Integrable.fintype_prod_dep (f := A d) (μ := fun _ => volume) (hi d)
  unfold placed
  change zeta ^ (∑ i, (B.A i).d) * (∫ y : Side B,
    ∑ d, core P (E none) B p' p t x d * ∏ i, A d i (y i)) = _
  rw [integral_finsetSum _ (fun d _ => (hprod d).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (A d), mul_left_comm,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  unfold A blockDevice
  rw [integral_finsetSum _ (fun j _ => (block_bead_good hp E hE hf x i j (d.2 i)).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (block_bead_good hp E hE hf x i j (d.2 i)).2

/-- Integrating the complete block sum before inserting it in the open line
preserves absolute integrability and the original prescription limit. -/
theorem block_transfer (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    {e : Entry N} (hr : Routed e B) (hB : B ∈ hostsIIa N)
    (hs : FourLoop.IsSetIIa e.row.rep e.row.grad) (hb : band P p' p) (t : Ends) :
    Integrable (placed P (E none) B p' p t (blockDevice P H E)) ∧
      Tendsto (fun ε => (e.sign : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D
        e.row.rep e.row.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) (𝓝[>] 0)
        (𝓝 (zeta ^ B.s * ∫ x, placed P (E none) B p' p t (blockDevice P H E) x)) := by
  have h := block_graph hp hd E hE hr hB hs hb t
  have ht : Tidy B := of_decide_eq_true (List.all_eq_true.mp (tidyIIa N) _ hB)
  have hf : Tube.Second.Fed B := of_decide_eq_true (List.all_eq_true.mp (Tube.Second.checkIIa N) _ hB)
  obtain ⟨X,hv,_⟩ := hr
  let f := blockFullIIa P H E B p' p t ∘ point (shift P B)
  have he : f ∘ scatter hv.split = blockSeparate P H E B p' p t :=
    funext (blocks_split hv.split ht P H E p' p t)
  have hvol := scatter_volume hv.split
  have hj : Integrable (blockSeparate P H E B p' p t) := by
    rw [← he]
    exact (hvol.integrable_comp h.1.aestronglyMeasurable).mpr h.1
  have hplace : placed P (E none) B p' p t (blockDevice P H E) = fun x =>
      zeta ^ (∑ i, (B.A i).d) * ∫ y : Side B, blockSeparate P H E B p' p t (x,y) :=
    (funext (block_fiber hp E hE hf t)).symm
  refine ⟨by rw [hplace]; exact hj.integral_prod_left.const_mul _, ?_⟩
  have hval : zeta ^ B.l * (∫ x, f x) =
      zeta ^ B.s * ∫ x, placed P (E none) B p' p t (blockDevice P H E) x := by
    rw [← hvol.integral_comp' f]
    change zeta ^ B.l * (∫ y, (f ∘ scatter hv.split) y) = _
    rw [he]
    change zeta ^ B.l * (∫ y : Coil.E B.s × Side B, blockSeparate P H E B p' p t y ∂volume.prod volume) = _
    rw [integral_prod _ hj, hplace, integral_const_mul, ← mul_assoc, ← pow_add, ← hv.count]
  exact h.2.trans (le_of_eq (congrArg nhds hval))

end QED.FourLoop.MuonTau

end
end
