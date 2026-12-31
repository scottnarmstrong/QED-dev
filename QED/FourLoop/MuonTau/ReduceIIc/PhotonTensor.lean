module

public import QED.FourLoop.MuonTau.ReduceIIc.MarkedContour
public import QED.FourLoop.MuonTau.ReduceIIc.Atoms
public import QED.FourLoop.MuonTau.ReduceIIc.Profile
public import QED.FourLoop.SetTwo.PanelFull

/-! The continued order-two photon tensor is the complete signed flavour transform. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded QED.OrderNine
open QED.FourLoop.MuonTau
open QED.TotalProof.LeptonB (Atom atomWeight)
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.ChainPilot.Mixed (Piece Duo Cell)
open Complex MeasureTheory Filter Topology
open QFT.Fold.Extension

namespace QED.ChainPilot.Marked.Coil

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- A single bubble's complex spin factor has only its mass as a flavour argument. -/
def bubbleCell (P : Params) (M : ℝ) (k : CVec) (q : Fin 1 → CVec) (a : Duo) (s : Cell .bubble) :=
  cell { P with m := M } ({ d₁ := fun _ _ => 0, d₂ := fun _ _ => 0, dm := fun _ _ => 0, d₃ := fun _ => 0 } : Ct) .bubble k q a (fun _ => .inl 0) s


/-- The bubble has two gauge vertices and no internal counterterm. -/
theorem bubbleCell_eq (P : Params) {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (k : CVec) (q : Fin 1 → CVec) (a : Duo) (s : Cell .bubble) :
    cell (atMass P Φ f) (atTerms D f) .bubble k q a (fun _ => .inl 0) s =
      bubbleCell P (Φ.mass f) k q a s := by
  simp only [cell, atMass, bubbleCell, Fin.prod_univ_two, Mixed.Piece.rule, leg, Piece.c,
    Piece.h, Fin.prod_univ_zero, mul_one]
  rfl

/-- The single closed-cycle sum in the marked bubble is a mass functional. -/
theorem insertRead_bubble (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (D : Counterterms F) (k : CVec) (q : Fin 1 → CVec) (a : Duo) :
    I * insertRead P Φ D .bubble k q a =
      ∑ f, Φ.coeff f • (-Mixed.norm 1 * ∑ s, bubbleCell P (Φ.mass f) k q a s) := by
  unfold insertRead
  simp only [Piece.n, Piece.d, Piece.h, Nat.add_zero, pow_one, ← mul_assoc,
    mul_one, mul_neg, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) F) _ _ fun f => ?_
  simp only [Fin.prod_univ_one, Equiv.funUnique_apply, Complex.real_smul, show (default : Fin 1) = 0 from rfl]
  have h : pieceFlavour Φ .bubble f = f 0 := pieceFlavour_eq Φ .bubble f 0
  rw [h]
  simp only [bubbleCell_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

theorem insert_bubble (P : Params) (D : Ct) (k : CVec) (q : Fin 1 → CVec) (a : Duo) :
    I * insert P D .bubble k q a =
      ∑ f, (flavors P).coeff f • (-Mixed.norm 1 * ∑ s, bubbleCell P ((flavors P).mass f) k q a s) := by
  unfold insert Mixed.weight
  simp only [Piece.n, Piece.d, Piece.h, Nat.add_zero, pow_one, ← mul_assoc,
    mul_one, mul_neg, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Fields) _ _ fun f => ?_
  simp only [Fin.prod_univ_one, Equiv.funUnique_apply, Complex.real_smul, show (default : Fin 1) = 0 from rfl]
  have hcell (s : Cell .bubble) : cell P D .bubble k q a f s =
      bubbleCell P ((flavors P).mass (f 0)) k q a s := by
    have h (j : Fin 2) : f (Piece.cycle .bubble j) = f 0 := congrArg f (Subsingleton.elim _ _)
    simp only [cell, bubbleCell, Fin.prod_univ_two, Mixed.Piece.rule, leg, Piece.c, Piece.h,
      Fin.prod_univ_zero, mul_one]
    simp only [h]
    rfl
  simp only [hcell]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

/-- The bubble of the full theory is the linear combination of the auxiliary bubbles. -/
theorem bubble_atoms (hp : Physical P H) (k : CVec) (q : Fin 1 → CVec) (a : Duo) :
    I * insertRead P (leptonFlavors P H) D .bubble k q a =
      ∑ j, atomWeight P H j • (I * insert (atomParams P H j) (atomTerms hp j) .bubble k q a) := by
  rw [insertRead_bubble, hp.sum_atomFlavours (fun M => -Mixed.norm 1 * ∑ s, bubbleCell P M k q a s)]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  rw [insert_bubble]
  rfl

/-- The local tree factor retains the original full-theory photon coefficient. -/
theorem insertRead_tree (P : Params) (Φ : Lepton.Flavors (Flavour n)) (D : Terms n)
    (g : ℕ) (j : Fin 2) (k : CVec) (q : Fin 0 → CVec) (a : Duo) :
    insertRead P Φ D (.tree g j) k q a = insert P (atTerms D Φ.openLine) (.tree g j) k q a := by
  unfold insertRead insert Mixed.weight
  simp only [Piece.n, Piece.d, Piece.h, Nat.add_zero, pow_zero, one_mul, Fin.prod_univ_zero,
    Fintype.sum_unique]
  unfold cell
  simp only [Piece.r, Piece.c, Fin.prod_univ_zero, Fin.prod_univ_one, one_mul, mul_one,
    atMass, atTerms, localCT]

/-- The integrated auxiliary bubbles and local photon trees define one device. -/
def deviceRead (hp : Physical P H) : Device := fun A k a =>
  ∑ j, atomWeight P H j • Tube.oneLoop (atomParams P H j) (atomTerms hp j) A k a

/-- The separated inner integrand is a complete signed sum of auxiliary inner integrands. -/
def beadRead (P : Params) (Φ : Lepton.Flavors (Flavour n)) (D : Terms n)
    (A : Piece) (k : CVec) (a : Duo) (y : E A.d) : ℂ :=
  I * insertRead P Φ D A k (zero A.d y) a

theorem beadRead_atoms (hp : Physical P H) (hd : Lower P H D) (A : Piece)
    (hA : A = .bubble ∨ ∃ j, A = .tree 0 j) (k : CVec) (a : Duo) (y : E A.d) :
    beadRead P (leptonFlavors P H) D A k a y = ∑ j, atomWeight P H j •
      bead (atomParams P H j) (atomTerms hp j) A k a y := by
  rcases hA with rfl | ⟨j, rfl⟩
  · exact bubble_atoms hp k _ a
  · rw [beadRead, insertRead_tree]
    change bead P (atTerms D (leptonFlavors P H).openLine) (.tree 0 j) k a y = _
    simp only [Tube.local_equal, localCT, Complex.real_smul, atTerms]
    rw [hp.photonEntry_atoms hd]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = (atomWeight P H a : ℂ) * (-(I / 2) * (((P.e : ℂ) ^ 2 *
      ((atomTerms hp a).d₃ 0 : ℂ)) * _))
    ring

/-- Each complete inner integrand is integrable and evaluates to the device reading. -/
theorem beadRead_integrable (hp : Physical P H) (hd : Lower P H D) {B : Host}
    (hB : Tube.First B) (p' p : Vec) (x : E B.s) (i : Fin B.r) (a : Duo) :
    Integrable (beadRead P (leptonFlavors P H) D (B.A i) (mark P B p' p x i) a) ∧
    zeta ^ (B.A i).d * (∫ y, beadRead P (leptonFlavors P H) D (B.A i) (mark P B p' p x i) a y) =
      deviceRead hp (B.A i) (mark P B p' p x i) a := by
  have h (j : Atom n) : Integrable (bead (atomParams P H j) (atomTerms hp j) (B.A i)
      (mark P B p' p x i) a) ∧
      zeta ^ (B.A i).d * (∫ y, bead (atomParams P H j) (atomTerms hp j) (B.A i)
        (mark P B p' p x i) a y) =
        Tube.oneLoop (atomParams P H j) (atomTerms hp j) (B.A i) (mark P B p' p x i) a := by
    exact Tube.many hB (hp.atomPhysical j).toRegulated (atomTerms hp j) p' p x i a
  have he : beadRead P (leptonFlavors P H) D (B.A i) (mark P B p' p x i) a =
      fun y => ∑ j, atomWeight P H j • bead (atomParams P H j) (atomTerms hp j) (B.A i)
        (mark P B p' p x i) a y := funext (beadRead_atoms hp hd _ (hB i).1 _ a)
  rw [he]
  simp only [Complex.real_smul]
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1.const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1.const_mul _), Finset.mul_sum]
  unfold deviceRead
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_left_comm, ← (h j).2]
  rfl

open Panel.Photon QED.ChainPilot.Same.Folded
open QFT.Fold QFT.Corner

/-- The same auxiliary coefficients give the full signed profile, including after folding. -/
theorem profile_atoms (hp : Physical P H) (r : ℝ) :
    chainProfile P H r = ∑ j, atomWeight P H j * profileAt (atomParams P H j) r := by
  unfold chainProfile massRatio
  have h := hp.sum_atomFlavours (fun M : ℝ => profile (M ^ 2 / P.m ^ 2) r)
  simp only [smul_eq_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun w => atomWeight P H j * w) ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_three]
  have hm := hp.hm.ne'
  change _ = profileAt (atomParams P H j) r
  simp only [flavors, leptonFlavors, WickModel.Params.mass, WickModel.Params.loopCoeff,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    profileAt]
  rw [show (atomParams P H j).m = P.m from rfl]
  rw [div_self (pow_ne_zero _ hm), one_mul]
  ring

/-- The one-loop complex transform is the linear combination of the auxiliary transforms. -/
theorem transform_atoms (hp : Physical P H) {z : ℂ} (hz : z ∈ QFT.Fold.Extension.region) :
    QFT.Fold.Extension.one (chainProfile P H) z = ∑ j, atomWeight P H j • QFT.Fold.Extension.one (profileAt (atomParams P H j)) z := by
  have hi (j : Atom n) := estimate (simple_meas (suitable (hp.atomPhysical j).toRegulated))
    measurable_id (simple_int (suitable (hp.atomPhysical j).toRegulated)) inside hz
  unfold QFT.Fold.Extension.one QFT.Fold.Extension.sum
  have h (r : ℝ) : (↑(simple (chainProfile P H) r) : ℂ) * frac z (id r) =
      ∑ j, atomWeight P H j • ((↑(simple (profileAt (atomParams P H j)) r) : ℂ) * frac z (id r)) := by
    simp only [simple, profile_atoms hp, Finset.mul_sum, ofReal_sum, ofReal_mul, Finset.sum_mul,
      Complex.real_smul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h, Complex.real_smul]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The transverse tensor with the complete full-theory scalar. -/
def chainVP (P : Params) (H : Fin n → HeavyLepton) : Panel.Link := fun k a =>
  I * Panel.Photon.alpha P * QFT.Fold.Extension.one (chainProfile P H) (Panel.Photon.scale P k) * Tube.tensor k a

/-- The combined inserted tensor at a deformed host momentum is the full signed transform. -/
theorem deviceRead_low (hp : Physical P H) (x : Vec) (a : Duo) :
    Panel.low (deviceRead hp) (Tube.turn (-delta P) x) a = chainVP P H (Tube.turn (-delta P) x) a := by
  let k := Tube.turn (-delta P) x
  have hregion : Panel.Photon.scale P k ∈ QFT.Fold.Extension.region := by
    have ha := routed (hp.atomPhysical (Sum.inl 0)) (atomTerms_lower hp (Sum.inl 0)) a x
    exact ha.2
  change Panel.low (deviceRead hp) k a = _
  unfold Panel.low deviceRead
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  have hh (j : Atom n) := (routed (hp.atomPhysical j) (atomTerms_lower hp j) a x).1
  change ∑ j, atomWeight P H j • Panel.low (Tube.oneLoop (atomParams P H j) (atomTerms hp j)) k a = _
  have he : (∑ j : Atom n, atomWeight P H j • Panel.low (Tube.oneLoop (atomParams P H j) (atomTerms hp j)) k a) =
      ∑ j, atomWeight P H j • vp (atomParams P H j) k a :=
    Finset.sum_congr rfl fun j _ => congrArg (atomWeight P H j • ·) (hh j)
  rw [he]
  unfold chainVP
  rw [transform_atoms hp hregion, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold vp Panel.Photon.scalar
  simp only [Complex.real_smul]
  change _ * (I * Panel.Photon.alpha P * QFT.Fold.Extension.one (profileAt (atomParams P H j)) (Panel.Photon.scale P k) * Tube.tensor k a) = _
  ring

end QED.ChainPilot.Marked.Coil

end

end
