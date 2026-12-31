module

public import QED.FourLoop.MuonTau.ShellShares.BlockTerms
public import QED.FourLoop.MuonTau.ShellShares.RouteLimit
public import QED.FourLoop.Shares.Straight

/-! A routed one-loop host with each marked polarization summed over independent
lepton blocks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter Topology MeasureTheory
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open LeptonFamilies (own)
open OrderNine (Ct lower)
open ChainPilot ChainPilot.Marked ChainPilot.Marked.Coil
open Mixed (Piece Duo Ends)
open PowerCounting PowerCounting.Detour PowerCounting.Frame
open ChainProof.RepsIntBB
open Shares

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}
variable {E : Option (Fin n) → Ct} {A : Piece}

/-- The bare polarization element, summed block by block. The photon
counterterm of a tree is distributed linearly over the blocks. -/
def blockInner (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (A : Piece) (k : PowerCounting.Vec) (q : Fin A.d → PowerCounting.Vec) (a : Duo) : ℂ :=
  ∑ b, Mixed.inner (own P H b) (E b) A k q a

/-- The corresponding continued polarization element on the contour. -/
def blockInsert (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (A : Piece) (k : CVec) (q : Fin A.d → CVec) (a : Duo) : ℂ :=
  ∑ b, Coil.insert (own P H b) (E b) A k q a

/-- The host on real loop momenta, before removal of the prescription. -/
def blockRaw (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : PowerCounting.Vec) (t : Ends) (ℓ : PowerCounting.Loops B.l) : ℂ :=
  ∑ d, Mixed.norm B.s * onHost P (E none) B p' p ℓ t d *
    ∏ i, I * blockInner P H E (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i)

/-- The host at vanishing prescription on the tilted contour. -/
def blockFull (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : PowerCounting.Vec) (t : Ends) (w : CLoops B.l) : ℂ :=
  ∑ d, body P (E none) B p' p w t d *
    ∏ i, I * blockInsert P H E (B.A i) (carry B p' p w i) (pickLoop B w i) (d.2 i)

variable {B : Host} {p' p : PowerCounting.Vec}

private theorem own_fields (b : Option (Fin n)) :
    (own P H b).e = P.e ∧ (own P H b).mγ = P.mγ ∧ (own P H b).Λ = P.Λ := by cases b <;> exact ⟨rfl,rfl,rfl⟩

/-- At subthreshold electron momenta the contour test holds for every block. -/
theorem blockFull_test (hp : Physical P H) (ht : Tidy B) (hb : Straight.Below P p' p) (t : Ends) :
    Test (fun ε => blockRaw {P with ε} H E B p' p t) 0 (blockFull P H E B p' p t ∘ point 0) := by
  have he : ∀ b, Straight.Below (own P H b) p' p := by
    intro b
    cases b with
    | none => exact hb
    | some i => exact ⟨hb.1.trans (hp.heavy i), hb.2.trans (hp.heavy i)⟩
  have hr := (hp.own_physical none).toRegulated
  have hfit := Straight.fits ht hr hb
  intro x
  unfold Function.comp blockFull body blockRaw onHost blockInner blockInsert
  refine Continues.sum _ fun d _ => (Continues.mul
    (Continues.mul (Continues.const _) (Continues.sum _ fun y _ => chain_lift (E none) hfit hr x t d y))) ?_
  refine Continues.prod _ fun i _ => (Continues.const I).mul ?_
  refine Continues.sum _ fun b _ => ?_
  have hc := lift_one (Straight.fits ht (hp.own_physical b).toRegulated (he b))
    (hp.own_physical b).toRegulated (E b) x i (d.2 i)
  cases b <;> exact hc

/-- Distribution of the block integrations after separating the host and the
inner loop variables. -/
def blockSeparated (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p' p : PowerCounting.Vec) (t : Ends) (y : Bundle B) : ℂ :=
  ∑ d, Straight.core P (E none) B p' p t y.1 d *
    ∏ i, ∑ b, bead (own P H b) (E b) (B.A i) (Straight.mark B p' p y.1 i) (d.2 i) (y.2 i)

theorem blockFull_split (s : Function.Bijective (branches B)) (ht : Tidy B) (t : Ends) (y : Bundle B) :
    blockFull P H E B p' p t (point 0 (scatter s y)) = blockSeparated P H E B p' p t y := by
  change blockFull P H E B p' p t (Coil.zero B.l (scatter s y)) = _
  have hx (i : Fin B.r) := Straight.reduce s p' p y (ht.2.2.1 i).1
  unfold blockFull blockSeparated
  simp only [Straight.core_eq s ht, carry, hx, Straight.at_side s, blockInsert, Straight.mark,
    Straight.line, bead, Finset.mul_sum]

/-- Each inner integral can be evaluated first because the complete host
integrand is integrable. The integrability of each inner block is supplied by
its own contour proof. -/
theorem blockFull_replace (s : Function.Bijective (branches B)) (ht : Tidy B)
    (hc : B.l = B.s + ∑ i, (B.A i).d) (t : Ends)
    {U : Device} {U₀ : Option (Fin n) → Device}
    (hU : ∀ A k a, U A k a = ∑ b, U₀ b A k a)
    (hgood : ∀ᵐ x : Coil.E B.s, ∀ i b, Good (own P H b) (E b) (U₀ b) (B.A i) (Straight.mark B p' p x i))
    (hi : Integrable (blockFull P H E B p' p t ∘ point 0)) :
    Integrable (Straight.placed P (E none) B p' p t U) ∧
      zeta ^ B.l * (∫ x, blockFull P H E B p' p t (point 0 x)) =
        zeta ^ B.s * ∫ x, Straight.placed P (E none) B p' p t U x := by
  let f := blockFull P H E B p' p t ∘ point 0
  have he : f ∘ scatter s = blockSeparated P H E B p' p t := funext (blockFull_split s ht t)
  have hv := scatter_volume s
  have hj : Integrable (blockSeparated P H E B p' p t) := by
    rw [← he]
    exact (hv.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hx : (fun x => zeta ^ (∑ i, (B.A i).d) * ∫ y, blockSeparated P H E B p' p t (x,y)) =ᵐ[volume]
      Straight.placed P (E none) B p' p t U := by
    filter_upwards [hgood] with x hgood
    let a (d : Keys B) (i : Fin B.r) (y : Coil.E (B.A i).d) :=
      ∑ b, bead (own P H b) (E b) (B.A i) (Straight.mark B p' p x i) (d.2 i) y
    have hia (d : Keys B) (i : Fin B.r) : Integrable (a d i) :=
      integrable_finsetSum _ fun b _ => (hgood i b _).1
    have hval (d : Keys B) (i : Fin B.r) : zeta ^ (B.A i).d * ∫ y, a d i y =
        U (B.A i) (Straight.mark B p' p x i) (d.2 i) := by
      unfold a
      rw [integral_finsetSum _ fun b _ => (hgood i b _).1, Finset.mul_sum, hU]
      exact Finset.sum_congr rfl fun b _ => (hgood i b _).2
    have hprod (d : Keys B) : Integrable fun y : Side B => ∏ i, a d i (y i) :=
      Integrable.fintype_prod_dep (f := a d) (μ := fun _ => volume) (hia d)
    unfold Straight.placed
    change zeta ^ (∑ i, (B.A i).d) * (∫ y : Side B,
      ∑ d, Straight.core P (E none) B p' p t x d * ∏ i, a d i (y i)) = _
    rw [integral_finsetSum _ (fun d _ => (hprod d).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (a d), mul_left_comm,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => hval d i)
  refine ⟨(hj.integral_prod_left.const_mul _).congr hx, ?_⟩
  rw [← integral_congr_ae hx, integral_const_mul, ← mul_assoc, ← pow_add, ← hc]
  change zeta ^ B.l * (∫ x, f x) = _
  rw [← hv.integral_comp' f]
  change zeta ^ B.l * (∫ y, (f ∘ scatter s) y) = _
  rw [he]
  exact congrArg (zeta ^ B.l * ·) (integral_prod _ hj)

end
end QED.FourLoop.MuonTau

end
