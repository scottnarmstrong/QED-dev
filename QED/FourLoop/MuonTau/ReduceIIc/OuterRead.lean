module

public import QED.FourLoop.MuonTau.ReduceIIc.PhotonTensor

/-! Exchange the absolutely convergent marked inner integrals and collect the outer panels. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine QED.Graded
open QED.FourLoop.MuonTau
open QED.ChainPilot.Mixed (Ends Piece)
open QED.ChainProof.RepsIntBB QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Detour
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open Complex MeasureTheory Filter Topology

namespace QED.ChainPilot.Marked.Coil

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}
variable {B : Host} {p' p : Vec}

/-- The marked open factors read only the level-zero electron entries. -/
theorem open_entries (hp : Physical P H) (hd : Lower P H D) (he : lower P E) :
    TotalProof.LeptonE.EntriesEq (leptonFlavors P H) (flavors P) D E 0 :=
  TotalProof.LeptonE.entriesEq_zero P rfl hp.he hp.hm hp.photon (hp.photon.trans hp.ordered)
    ((hd.2 1 le_rfl (by decide)).1 _ rfl) ((he.2 1 le_rfl (by decide)).1 _ rfl)

theorem bodyRead_eq (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (p' p : Vec) (w : CLoops B.l) (t : Ends) (d : Keys B) :
    body P (atTerms D (leptonFlavors P H).openLine) B p' p w t d = body P E B p' p w t d := by
  have hh := open_entries hp hd he
  have h {b : ℕ} (l : Option (Fin b) → Fin 4) (k : CVec) (i j : Fin 4) (u : Rule b) :
      event P (atTerms D (leptonFlavors P H).openLine) (.inl 0) l k i j u = event P E (.inl 0) l k i j u := by
    cases u with
    | gauge _ => rfl
    | current _ =>
      simp only [event, atTerms] at hh ⊢
      rw [hh.1]
      rfl
    | kinetic =>
      unfold event Polarization.kinetic atTerms
      rw [hh.2.1, hh.2.2]
      rfl
  simp only [body, chain, h]

/-- Split the deformed integrand into a common open core and its independent inner factors. -/
def separateRead (P : Params) (Φ : Lepton.Flavors (Flavour n)) (D : Terms n) (E : Ct) (B : Host)
    (p' p : Vec) (t : Ends) (y : Bundle B) :=
  ∑ d, core P E B p' p t y.1 d *
    ∏ i, beadRead P Φ D (B.A i) (mark P B p' p y.1 i) (d.2 i) (y.2 i)

theorem splitRead (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (s : Function.Bijective (branches B)) (h : Tidy B) (t : Ends) (y : Bundle B) :
    fullRead P (leptonFlavors P H) D B p' p t (w P B (scatter s y)) =
      separateRead P (leptonFlavors P H) D E B p' p t y := by
  have hfeed (i) := reduce_row s P h p' p y (h.2.2.1 i).1
  simp only [fullRead, bodyRead_eq hp hd he, core_eq s h, carry, hfeed, inner_loop s P h,
    separateRead, mark, line, mainLine, beadRead]

/-- The integrated inner factors evaluate the whole separated fibre. -/
theorem fiberRead (hp : Physical P H) (hd : Lower P H D) (h : Tube.First B) (t : Ends) (x : Coil.E B.s) :
    zeta ^ (∑ i, (B.A i).d) * (∫ y : Side B, separateRead P (leptonFlavors P H) D E B p' p t (x,y)) =
      placed P E B p' p t (deviceRead hp) x := by
  let A := fun (d : Keys B) (i : Fin B.r) => beadRead P (leptonFlavors P H) D (B.A i)
    (mark P B p' p x i) (d.2 i)
  have hA (d : Keys B) (i : Fin B.r) := beadRead_integrable hp hd h p' p x i (d.2 i)
  have hi (d : Keys B) : Integrable (fun y : Side B => ∏ i, A d i (y i)) :=
    Integrable.fintype_prod_dep (f := A d) (μ := fun _ => volume) (fun i => (hA d i).1)
  unfold placed
  change zeta ^ (∑ i, (B.A i).d) * (∫ y : Side B, ∑ d, core P E B p' p t x d *
    ∏ i, A d i (y i)) = _
  rw [integral_finsetSum _ (fun d _ => (hi d).const_mul (core P E B p' p t x d)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (A d), mul_left_comm,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (hA d i).2)

/-- The fixed-regulator contour integrals reduce to the common outer tensor. -/
theorem readPlaced (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (s : Function.Bijective (branches B)) (hc : B.l = B.s + ∑ i, (B.A i).d)
    (h : Tidy B) (hfirst : Tube.First B) (t : Ends)
    (hint : Integrable (fullRead P (leptonFlavors P H) D B p' p t ∘ point (shift P B))) :
    Integrable (placed P E B p' p t (deviceRead hp)) ∧
    zeta ^ B.l * (∫ x, fullRead P (leptonFlavors P H) D B p' p t (point (shift P B) x)) =
      zeta ^ B.s * ∫ x, placed P E B p' p t (deviceRead hp) x := by
  let f := fullRead P (leptonFlavors P H) D B p' p t ∘ point (shift P B)
  have hf : f ∘ scatter s = separateRead P (leptonFlavors P H) D E B p' p t :=
    funext (splitRead hp hd he s h t)
  have hv := scatter_volume s
  have hj : Integrable (separateRead P (leptonFlavors P H) D E B p' p t) := by
    rw [← hf]
    exact (hv.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hfi := funext (fiberRead (E := E) (p' := p') (p := p) hp hd hfirst t)
  rw [← hfi]
  refine ⟨hj.integral_prod_left.const_mul _, ?_⟩
  change zeta ^ B.l * (∫ x, f x) = _
  rw [← hv.integral_comp' f]
  change zeta ^ B.l * (∫ y, (f ∘ scatter s) y) = _
  rw [hf]
  calc
    _ = zeta ^ B.l * ∫ x, ∫ y, separateRead P (leptonFlavors P H) D E B p' p t (x,y) :=
      congrArg (zeta ^ B.l * ·) (integral_prod _ hj)
    _ = _ := by rw [integral_const_mul, ← mul_assoc, ← pow_add, ← hc]

end QED.ChainPilot.Marked.Coil

end

end
