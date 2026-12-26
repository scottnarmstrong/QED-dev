/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The unshifted contour below the mass shell

For external energies below the electron mass every loop energy may run along the imaginary axis
itself: no denominator vanishes at vanishing prescription. This is the contour formula of the marked
hosts (`Coil`) with the shift `delta P` replaced by zero; the energies are `zeta` times a
real number.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares.Straight
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section

variable {H : Host} {P : Params} {D : Ct} {p' p : Momentum} {t : Ends}

/-- External energies strictly inside the mass gap. -/
def Below (P : Params) (p' p : Vec) := |p 0| < P.m ∧ |p' 0| < P.m

theorem energy (p' p : Vec) {L : ℕ} (a : Linear L) :
    realize p' p (base (0 : Times L)) a 0 =
      (a (.inr false):ℝ) * p 0 + (a (.inr true):ℝ) * p' 0 := by
  simp only [realize,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,base,Fin.cons_zero,Pi.zero_apply,smul_zero,Finset.sum_const_zero,zero_add]
  simp only [zsmul_eq_mul]

theorem fits (h : Tidy H) (hp : Regulated P) (hb : Below P p' p) : Fits P H p' p 0 := by
  have hz : 0 < min P.mγ P.Λ := lt_min hp.hγ hp.hΛ
  have weak {a : Linear H.l} (ha : floating H.s a) {m : ℝ} (hm : 0 < m) : Coil.At p' p 0 a m := by
    rw [Coil.At,energy,ha.1,ha.2.1]
    simpa using hm
  constructor
  · rintro (i|⟨i,j⟩)
    · obtain ⟨⟨e,f⟩|⟨e,f⟩,_⟩ := (h.1 i).1
      · change |realize p' p (base 0) (H.electron i) 0| < P.m
        rw [energy,e,f]
        simpa using hb.1
      · change |realize p' p (base 0) (H.electron i) 0| < P.m
        rw [energy,e,f]
        simpa using hb.2
    · exact weak ((h.2.2.1 i).2.1 j) hp.hm
  · rintro (i|⟨i,j⟩)
    · exact weak (h.2.1 i).1 hz
    · exact weak ((h.2.2.1 i).2.2 j) hz

variable (s : Function.Bijective (branches H))

theorem at_side (y : Bundle H) (i : Fin H.r) :
    pickLoop H (zero H.l (scatter s y)) i = zero _ (y.2 i) := by
  funext j
  simp only [pickLoop,Function.comp_apply,zero,point,bent,PowerCounting.move,times,spaces,Coil.side,
    Pi.zero_apply]

theorem at_main (y : Bundle H) (i : Fin H.s) :
    zero H.l (scatter s y) (H.mainLoop i) = zero _ y.1 i := by
  simp only [zero,point,bent,PowerCounting.move,times,spaces,main,Pi.zero_apply]

theorem reduce (p' p : Vec) (y : Bundle H) {a : Linear H.l} (ha : outerRow H a) :
    applyRow p' p (zero H.l (scatter s y)) a = onMain H p' p (zero _ y.1) a := by
  let e := Equiv.ofBijective _ s
  change (∑ i, a (.inl i) • zero H.l (scatter s y) i) + _ = _
  rw [← e.sum_comp (fun i => a (.inl i) • zero H.l (scatter s y) i),
    Fintype.sum_sum_type,Fintype.sum_sigma]
  unfold outerRow at ha
  simp only [e,Equiv.ofBijective_apply,branches,ha,zero_smul,Finset.sum_const_zero,add_zero]
  simp only [at_main s,onMain]

/-- The momentum of a line that carries host loops only. -/
def line (H : Host) (p' p : Vec) (x : E H.s) (a : Linear H.l) := onMain H p' p (zero _ x) a

def source (H : Host) (p' p : Vec) (x : E H.s) : Fin (H.m+1) → CVec :=
  Fin.cons (cv p) (fun j => line H p' p x (H.electron j))

/-- The open electron line and the outer photon lines at vanishing prescription. -/
def core (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (x : E H.s) (d : Keys H) :=
  Mixed.norm H.s * ∑ y : Spin H,
    (∏ i, event P D (.inl 0) (fun a => a.elim t.2.2 d.1) (source H p' p x i)
      ((Fin.snoc y.1 t.1 : Fin (H.m+1) → Id) i) ((Fin.cons t.2.1 y.2 : Fin (H.m+1) → Id) i)
        (H.rule i)) *
    (∏ i, electron P.m (line H p' p x (H.electron i)) (y.2 i) (y.1 i)) *
      ∏ i, wire P (line H p' p x (H.light i)) (atTip d (H.start i)) (atTip d (H.stop i))

def mark (H : Host) (p' p : Vec) (x : E H.s) (i : Fin H.r) := line H p' p x (H.feed i)

def separate (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (y : Bundle H) :=
  ∑ d, core P D H p' p t y.1 d *
    ∏ i, bead P D (H.A i) (mark H p' p y.1 i) (d.2 i) (y.2 i)

theorem core_eq (h : Tidy H) (y : Bundle H) (d : Keys H) :
    body P D H p' p (zero H.l (scatter s y)) t d = core P D H p' p t y.1 d := by
  have e (i) := reduce s p' p y (h.1 i).2
  have g (i) := reduce s p' p y (h.2.1 i).2
  simp only [body,chain,arrives,e,g,core,source,line]

theorem split (h : Tidy H) (y : Bundle H) :
    Coil.full P D H p' p t (zero H.l (scatter s y)) = separate P D H p' p t y := by
  have e (i) := reduce s p' p y (h.2.2.1 i).1
  simp only [Coil.full,core_eq s h,carry,e,at_side s,separate,mark,line,bead]

/-- The host with every polarization replaced by a function of its momentum. -/
def placed (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (U : Device) (x : E H.s) :=
  ∑ d, core P D H p' p t x d * ∏ i, U (H.A i) (mark H p' p x i) (d.2 i)

/-- The value of each polarization of the host at almost every host momentum. -/
def Many (P : Params) (D : Ct) (H : Host) (p' p : Vec) (U : Device) :=
  ∀ᵐ x : E H.s, ∀ i, Good P D U (H.A i) (mark H p' p x i)

theorem fiber {U : Device} {x : E H.s} (h : ∀ i, Good P D U (H.A i) (mark H p' p x i)) :
    zeta^(∑ i, (H.A i).d) * (∫ y, separate P D H p' p t (x,y)) = placed P D H p' p t U x := by
  let A := fun (d : Keys H) (i : Fin H.r) => bead P D (H.A i) (mark H p' p x i) (d.2 i)
  have hi (d : Keys H) : Integrable (fun y : Side H => ∏ i, A d i (y i)) :=
    Integrable.fintype_prod_dep (f:=A d) (μ:=fun _ => volume) (fun i => (h i _).1)
  unfold placed
  change zeta^(∑ i, (H.A i).d) * (∫ y : Side H,
    ∑ d, core P D H p' p t x d * ∏ i, A d i (y i)) = _
  rw [integral_finsetSum _ (fun d _ => (hi d).const_mul (core P D H p' p t x d)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hp := integral_fintype_prod_volume_eq_prod (A d)
  rw [integral_const_mul,hp,mul_left_comm,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => (h i _).2))

include s in
/-- **The contour value with the polarizations evaluated first.** -/
theorem replace {U : Device} (h : Tidy H) (hu : Many P D H p' p U)
    (hc : H.l = H.s + ∑ i, (H.A i).d)
    (hi : Integrable (Coil.full P D H p' p t ∘ point 0)) :
    Integrable (placed P D H p' p t U) ∧
    atZero P D H p' p t 0 = zeta^H.s * ∫ x, placed P D H p' p t U x := by
  let f := Coil.full P D H p' p t ∘ point 0
  have he : f ∘ scatter s = separate P D H p' p t := funext (split s h)
  have hv := scatter_volume s
  have hj : Integrable (separate P D H p' p t) := by
    rw [← he]
    exact (hv.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hx : (fun x => zeta^(∑ i, (H.A i).d) * ∫ y, separate P D H p' p t (x,y)) =ᵐ[volume]
      placed P D H p' p t U := hu.mono fun x hx => fiber hx
  refine ⟨(hj.integral_prod_left.const_mul _).congr hx,?_⟩
  rw [← integral_congr_ae hx,integral_const_mul,← mul_assoc,← pow_add,← hc]
  change zeta^H.l * (∫ x, f x) = _
  rw [← hv.integral_comp' f]
  change zeta^H.l * (∫ y, (f ∘ scatter s) y) = _
  rw [he]
  exact congrArg (zeta^H.l * ·) (integral_prod _ hj)

end
end QED.FourLoop.Shares.Straight
end
