/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Nine

/-!
# The one-loop integrand of a self-energy and of a vertex with a dressed photon

With the insertions evaluated, the nine hosts of a family add up to one integrand: an electron line
with two (three) `gauge` vertices and the photon line `wire · W · wire`, or `wire · W · wire · W ·
wire`, where `W` is the total insertion.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine QED.OrderNine.Campaign.Source
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
open QED.Numerical.Level (cleared)
open Panel (Link low high)
noncomputable section

variable {P : Params} {D : Ct} {p : Momentum} {U : Device}

/-- The photon momentum on the unshifted contour. -/
def along (x : E 1) : CVec := zero 1 x 0

/-- The photon line with one insertion. -/
def once (P : Params) (W : Panel.Link) (k : CVec) (b : Duo) : ℂ :=
  ∑ a : Duo, wire P (-k) b.1 a.1 * wire P (-k) a.2 b.2 * W k a

/-- The photon line with two insertions. -/
def twice (P : Params) (W : Panel.Link) (k : CVec) (b : Duo) : ℂ :=
  ∑ a : Duo, ∑ c : Duo, wire P (-k) b.1 a.1 * wire P (-k) a.2 c.1 * wire P (-k) c.2 b.2 *
    (W k a * W k c)

/-- The self-energy integrand with photon line `M`. -/
def selfBody (P : Params) (p : Momentum) (M : CVec → Duo → ℂ) (i j : Id) (k : CVec) : ℂ :=
  Mixed.norm 1 * ((I*P.e)^2*(1/I)) *
    ∑ b : Duo, M k b * (gamma b.2 * epC P.m 0 (cv p+k) * gamma b.1) i j

/-- The vertex integrand with photon line `M`, at zero transfer. -/
def vertexBody (P : Params) (p : Momentum) (M : CVec → Duo → ℂ) (i j μ : Id) (k : CVec) : ℂ :=
  Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) *
    ∑ b : Duo, M k b *
      (gamma b.2 * epC P.m 0 (cv p+k) * gamma μ * epC P.m 0 (cv p+k) * gamma b.1) i j

theorem electron_row (p : Vec) {L : ℕ} (j : Fin L) (x : E 1) (h : Fin 1 → Fin L) (hj : h 0 = j) :
    (∑ i, (basis (.inr false) + basis (.inl j) : Linear L) (.inl (h i)) • zero 1 x i) +
      ((basis (.inr false) + basis (.inl j) : Linear L) (.inr false) • cv p +
        (basis (.inr false) + basis (.inl j) : Linear L) (.inr true) • cv p) = cv p + along x := by
  subst hj
  simp [basis,along,add_comm]

theorem light_row (p : Vec) {L : ℕ} (j : Fin L) (x : E 1) (h : Fin 1 → Fin L) (hj : h 0 = j) :
    (∑ i, (-basis (.inl j) : Linear L) (.inl (h i)) • zero 1 x i) +
      ((-basis (.inl j) : Linear L) (.inr false) • cv p +
        (-basis (.inl j) : Linear L) (.inr true) • cv p) = -along x := by
  subst hj
  simp [basis,along]

theorem feed_row (p : Vec) {L : ℕ} (j : Fin L) (x : E 1) (h : Fin 1 → Fin L) (hj : h 0 = j) :
    (∑ i, (basis (.inl j) : Linear L) (.inl (h i)) • zero 1 x i) +
      ((basis (.inl j) : Linear L) (.inr false) • cv p +
        (basis (.inl j) : Linear L) (.inr true) • cv p) = along x := by
  subst hj
  simp [basis,along]

theorem spin_one (F : (Fin 1 → Id) × (Fin 1 → Id) → ℂ) :
    ∑ y, F y = ∑ i, ∑ j, F (![i],![j]) := by
  rw [Fintype.sum_prod_type,← (Equiv.funUnique (Fin 1) Id).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Id).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => congrArg F ?_
  refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k; rfl)

theorem pair_sum {β : Type} [Fintype β] (F : (Fin 2 → β) → ℂ) :
    ∑ y, F y = ∑ i, ∑ j, F ![i,j] := by
  rw [← (finTwoArrowEquiv β).symm.sum_comp,Fintype.sum_prod_type]
  rfl

theorem spin_two (F : (Fin 2 → Id) × (Fin 2 → Id) → ℂ) :
    ∑ y, F y = ∑ i, ∑ i', ∑ j, ∑ j', F (![i,i'],![j,j']) := by
  rw [Fintype.sum_prod_type,pair_sum]
  simp only [pair_sum]

theorem self_core (A : Piece) (t : Ends) (x : E 1) (b0 b1 : Id) (d : Fin 1 → Duo) :
    Straight.core P D (selfOne A) p p t x (![b0,b1],d) = Mixed.norm 1 * ((I*P.e)^2*(1/I)) *
      ((gamma b1 * epC P.m 0 (cv p+along x) * gamma b0) t.1 t.2.1 *
        (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 b1)) := by
  have he : onMain (selfOne A) p p (zero 1 x) (basis (.inr false) + basis (.inl (Fin.castAdd _ 0)))
      = cv p + along x := electron_row p _ x _ rfl
  have hl : onMain (selfOne A) p p (zero 1 x) (-basis (.inl (Fin.castAdd _ 0))) = -along x :=
    light_row p _ x _ rfl
  have hp (f : Fin ((selfOne A).m+1) → ℂ) : ∏ i, f i = f 0 * f 1 := Fin.prod_univ_two f
  unfold Straight.core Straight.source Straight.line
  rw [show (∑ y : Spin (selfOne A), _) = _ from spin_one _]
  simp only [Fin.prod_univ_one,hp,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,he,hl]
  change Mixed.norm 1 * ∑ i, ∑ j, ((I * P.e * gamma b0 i t.2.1) * (I * P.e * gamma b1 t.1 j)) *
    ((1/I) * epC P.m 0 (cv p+along x) j i) * (wire P (-along x) b0 (d 0).1 *
      wire P (-along x) (d 0).2 b1) = _
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem self_core_two (A B : Piece) (t : Ends) (x : E 1) (b0 b1 : Id) (d : Fin 2 → Duo) :
    Straight.core P D (selfTwo A B) p p t x (![b0,b1],d) = Mixed.norm 1 * ((I*P.e)^2*(1/I)) *
      ((gamma b1 * epC P.m 0 (cv p+along x) * gamma b0) t.1 t.2.1 *
        (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 (d 1).1 *
          wire P (-along x) (d 1).2 b1)) := by
  have he : onMain (selfTwo A B) p p (zero 1 x)
      (basis (.inr false) + basis (.inl (Fin.castAdd _ 0))) = cv p + along x :=
    electron_row p _ x _ rfl
  have hl : onMain (selfTwo A B) p p (zero 1 x) (-basis (.inl (Fin.castAdd _ 0))) = -along x :=
    light_row p _ x _ rfl
  have hp (f : Fin ((selfTwo A B).m+1) → ℂ) : ∏ i, f i = f 0 * f 1 := Fin.prod_univ_two f
  unfold Straight.core Straight.source Straight.line
  rw [show (∑ y : Spin (selfTwo A B), _) = _ from spin_one _]
  simp only [Fin.prod_univ_three,Fin.prod_univ_one,hp,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,he,hl]
  change Mixed.norm 1 * ∑ i, ∑ j, ((I * P.e * gamma b0 i t.2.1) * (I * P.e * gamma b1 t.1 j)) *
    ((1/I) * epC P.m 0 (cv p+along x) j i) * (wire P (-along x) b0 (d 0).1 *
      wire P (-along x) (d 0).2 (d 1).1 * wire P (-along x) (d 1).2 b1) = _
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem vertex_core (A : Piece) (t : Ends) (x : E 1) (b0 b1 : Id) (d : Fin 1 → Duo) :
    Straight.core P D (vertexOne A) p p t x (![b0,b1],d) = Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) *
      ((gamma b1 * epC P.m 0 (cv p+along x) * gamma t.2.2 * epC P.m 0 (cv p+along x) * gamma b0)
        t.1 t.2.1 * (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 b1)) := by
  have he : onMain (vertexOne A) p p (zero 1 x)
      (basis (.inr false) + basis (.inl (Fin.castAdd _ 0))) = cv p + along x :=
    electron_row p _ x _ rfl
  have hl : onMain (vertexOne A) p p (zero 1 x) (-basis (.inl (Fin.castAdd _ 0))) = -along x :=
    light_row p _ x _ rfl
  have ho : onMain (vertexOne A) p p (zero 1 x)
      (basis (.inr true) + basis (.inl (Fin.castAdd _ 0))) = cv p + along x := by
    rw [← he]
    simp [onMain,basis]
  have hp (f : Fin ((vertexOne A).m+1) → ℂ) : ∏ i, f i = f 0 * f 1 * f 2 := Fin.prod_univ_three f
  unfold Straight.core Straight.source Straight.line
  rw [show (∑ y : Spin (vertexOne A), _) = _ from spin_two _]
  simp only [Fin.prod_univ_two,hp,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,he,hl,ho]
  change Mixed.norm 1 * ∑ i, ∑ i', ∑ j, ∑ j', ((I * P.e * gamma b0 i t.2.1) *
      (I * P.e * gamma t.2.2 i' j) * (I * P.e * gamma b1 t.1 j')) *
    (((1/I) * epC P.m 0 (cv p+along x) j i) * ((1/I) * epC P.m 0 (cv p+along x) j' i')) *
      (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 b1) = _
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

theorem vertex_core_two (A B : Piece) (t : Ends) (x : E 1) (b0 b1 : Id) (d : Fin 2 → Duo) :
    Straight.core P D (vertexTwo A B) p p t x (![b0,b1],d) = Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) *
      ((gamma b1 * epC P.m 0 (cv p+along x) * gamma t.2.2 * epC P.m 0 (cv p+along x) * gamma b0)
        t.1 t.2.1 * (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 (d 1).1 *
          wire P (-along x) (d 1).2 b1)) := by
  have he : onMain (vertexTwo A B) p p (zero 1 x)
      (basis (.inr false) + basis (.inl (Fin.castAdd _ 0))) = cv p + along x :=
    electron_row p _ x _ rfl
  have hl : onMain (vertexTwo A B) p p (zero 1 x) (-basis (.inl (Fin.castAdd _ 0))) = -along x :=
    light_row p _ x _ rfl
  have ho : onMain (vertexTwo A B) p p (zero 1 x)
      (basis (.inr true) + basis (.inl (Fin.castAdd _ 0))) = cv p + along x := by
    rw [← he]
    simp [onMain,basis]
  have hp (f : Fin ((vertexTwo A B).m+1) → ℂ) : ∏ i, f i = f 0 * f 1 * f 2 :=
    Fin.prod_univ_three f
  unfold Straight.core Straight.source Straight.line
  rw [show (∑ y : Spin (vertexTwo A B), _) = _ from spin_two _]
  simp only [Fin.prod_univ_two,hp,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,he,hl,ho]
  change Mixed.norm 1 * ∑ i, ∑ i', ∑ j, ∑ j', ((I * P.e * gamma b0 i t.2.1) *
      (I * P.e * gamma t.2.2 i' j) * (I * P.e * gamma b1 t.1 j')) *
    (((1/I) * epC P.m 0 (cv p+along x) j i) * ((1/I) * epC P.m 0 (cv p+along x) j' i')) *
      (wire P (-along x) b0 (d 0).1 * wire P (-along x) (d 0).2 (d 1).1 *
        wire P (-along x) (d 1).2 b1) = _
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

/-! ### Sum over the insertions -/

theorem keys_one (F : (Fin 2 → Id) × (Fin 1 → Duo) → ℂ) :
    ∑ d, F d = ∑ b : Duo, ∑ a : Duo, F (![b.1,b.2],![a]) := by
  rw [Fintype.sum_prod_type,pair_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Duo).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => congrArg F (Prod.ext rfl ?_)
  funext k; fin_cases k; rfl

theorem keys_two (F : (Fin 2 → Id) × (Fin 2 → Duo) → ℂ) :
    ∑ d, F d = ∑ b : Duo, ∑ a : Duo, ∑ c : Duo, F (![b.1,b.2],![a,c]) := by
  rw [Fintype.sum_prod_type,pair_sum,Fintype.sum_prod_type]
  simp only [pair_sum]

theorem self_at (A : Piece) (t : Ends) (x : E 1) :
    Straight.placed P D (selfOne A) p p t U x = ∑ b : Duo, ∑ a : Duo,
      Mixed.norm 1 * ((I*P.e)^2*(1/I)) *
        ((gamma b.2 * epC P.m 0 (cv p+along x) * gamma b.1) t.1 t.2.1 *
          (wire P (-along x) b.1 a.1 * wire P (-along x) a.2 b.2)) * U A (along x) a := by
  refine Eq.trans (keys_one _) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  refine congrArg₂ (· * ·) (self_core A t x b.1 b.2 ![a]) ?_
  refine Eq.trans (Fin.prod_univ_one _) ?_
  have hf : Straight.mark (selfOne A) p p x 0 = along x := feed_row p _ x _ rfl
  exact congrArg (fun k => U A k a) hf

theorem pull_out (F : Fin 3 → Fin 3 → Duo → ℂ) :
    ∑ k, ∑ l, ∑ b, F k l b = ∑ b, ∑ k, ∑ l, F k l b := by
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm (f:=F k)]
  exact Finset.sum_comm

theorem double_sum (f g : Fin 3 → ℂ) (c : ℂ) :
    ∑ k, ∑ l, c*(f k*g l) = c*((∑ k, f k)*(∑ l, g l)) := by
  rw [Finset.sum_mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm

theorem self_placed (t : Ends) (x : E 1) :
    ∑ k, Straight.placed P D (selfOne (Mixed.second k)) p p t U x =
      selfBody P p (once P (high U)) t.1 t.2.1 (along x) := by
  simp only [self_at]
  rw [Finset.sum_comm]
  simp only [selfBody,once,high,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem self_at_two (A B : Piece) (t : Ends) (x : E 1) :
    Straight.placed P D (selfTwo A B) p p t U x = ∑ b : Duo, ∑ a : Duo, ∑ c : Duo,
      Mixed.norm 1 * ((I*P.e)^2*(1/I)) *
        ((gamma b.2 * epC P.m 0 (cv p+along x) * gamma b.1) t.1 t.2.1 *
          (wire P (-along x) b.1 a.1 * wire P (-along x) a.2 c.1 * wire P (-along x) c.2 b.2)) *
        (U A (along x) a * U B (along x) c) := by
  refine Eq.trans (keys_two _) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine congrArg₂ (· * ·) (self_core_two A B t x b.1 b.2 ![a,c]) ?_
  refine Eq.trans (Fin.prod_univ_two _) ?_
  have hf : Straight.mark (selfTwo A B) p p x 0 = along x := feed_row p _ x _ rfl
  have hg : Straight.mark (selfTwo A B) p p x 1 = along x := feed_row p _ x _ rfl
  exact congrArg₂ (fun k l => U A k a * U B l c) hf hg

theorem self_placed_two (t : Ends) (x : E 1) :
    ∑ k, ∑ l, Straight.placed P D (selfTwo (Mixed.first k) (Mixed.first l)) p p t U x =
      selfBody P p (twice P (low U)) t.1 t.2.1 (along x) := by
  simp only [self_at_two]
  rw [pull_out]
  rw [selfBody,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pull_out,twice,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pull_out,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [double_sum]
  simp only [low]
  ring

theorem vertex_at (A : Piece) (t : Ends) (x : E 1) :
    Straight.placed P D (vertexOne A) p p t U x = ∑ b : Duo, ∑ a : Duo,
      Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) *
        ((gamma b.2 * epC P.m 0 (cv p+along x) * gamma t.2.2 * epC P.m 0 (cv p+along x) * gamma b.1)
          t.1 t.2.1 *
          (wire P (-along x) b.1 a.1 * wire P (-along x) a.2 b.2)) * U A (along x) a := by
  refine Eq.trans (keys_one _) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  refine congrArg₂ (· * ·) (vertex_core A t x b.1 b.2 ![a]) ?_
  refine Eq.trans (Fin.prod_univ_one _) ?_
  have hf : Straight.mark (vertexOne A) p p x 0 = along x := feed_row p _ x _ rfl
  exact congrArg (fun k => U A k a) hf

theorem vertex_placed (t : Ends) (x : E 1) :
    ∑ k, Straight.placed P D (vertexOne (Mixed.second k)) p p t U x =
      vertexBody P p (once P (high U)) t.1 t.2.1 t.2.2 (along x) := by
  simp only [vertex_at]
  rw [Finset.sum_comm]
  simp only [vertexBody,once,high,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem vertex_at_two (A B : Piece) (t : Ends) (x : E 1) :
    Straight.placed P D (vertexTwo A B) p p t U x = ∑ b : Duo, ∑ a : Duo, ∑ c : Duo,
      Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) *
        ((gamma b.2 * epC P.m 0 (cv p+along x) * gamma t.2.2 * epC P.m 0 (cv p+along x) * gamma b.1)
          t.1 t.2.1 *
          (wire P (-along x) b.1 a.1 * wire P (-along x) a.2 c.1 * wire P (-along x) c.2 b.2)) *
        (U A (along x) a * U B (along x) c) := by
  refine Eq.trans (keys_two _) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine congrArg₂ (· * ·) (vertex_core_two A B t x b.1 b.2 ![a,c]) ?_
  refine Eq.trans (Fin.prod_univ_two _) ?_
  have hf : Straight.mark (vertexTwo A B) p p x 0 = along x := feed_row p _ x _ rfl
  have hg : Straight.mark (vertexTwo A B) p p x 1 = along x := feed_row p _ x _ rfl
  exact congrArg₂ (fun k l => U A k a * U B l c) hf hg

theorem vertex_placed_two (t : Ends) (x : E 1) :
    ∑ k, ∑ l, Straight.placed P D (vertexTwo (Mixed.first k) (Mixed.first l)) p p t U x =
      vertexBody P p (twice P (low U)) t.1 t.2.1 t.2.2 (along x) := by
  simp only [vertex_at_two]
  rw [pull_out]
  rw [vertexBody,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pull_out,twice,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pull_out,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [double_sum]
  simp only [low]
  ring

end
end QED.FourLoop.Shares
end
