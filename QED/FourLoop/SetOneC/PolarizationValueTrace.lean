/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.PolarReading
public import QED.FourLoop.PowerCounting.DetourLimit

/-!
# The integrand of a vacuum polarization graph at external momentum

The layouts of `PowerCounting.Polarization` describe a graph by a cyclic word of its main electron
loop. There the external momentum is zero. Here the momentum `k` enters at the first external photon
and leaves at the second, along lines of the main loop that carry an extra multiple of `k`. The
integrand is the same product of vertices and propagators at the shifted momenta, for all external
indices.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
open QED.TwoLoop.Bridge QED.GradedProof
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}

/-! ### Momenta -/

/-- The multiple of the external momentum on each electron line. -/
def slotShift (δ : Fin l → ℤ) : Slot l s → ℤ := Sum.elim δ 0

/-- The momentum of an electron line. -/
def spinAt (B : Env t G d s) (w : Word t G) (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1))
    (i : Slot w.length s) : Vec := atSpin B w x i + slotShift δ i • k

/-- The momenta of all lines. -/
def moved (h : Valid B w X g) (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1)) :
    Line C → Vec := fun f =>
  Sum.elim (spinAt B w δ k x) (fun j => sense (X.rev j) (atWire x (B.wire j))) (h.arcs.symm f)

variable (h : Valid B w X g) (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1)) (o : Fin 2 → Vec)

theorem moved_spin (i : Slot w.length s) : moved h δ k x (.inl (X.e i)) = spinAt B w δ k x i := by
  change Sum.elim _ _ (h.arcs.symm (h.arcs (.inl i))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

theorem moved_light (j : Fin G) :
    moved h δ k x (.inr (X.p j)) = sense (X.rev j) (atWire x (B.wire j)) := by
  change Sum.elim _ _ (h.arcs.symm (h.arcs (.inr j))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

theorem moved_psi (i : Slot w.length s) :
    psiMomentum₂ C 0 (moved h δ k x) (X.v i) = spinAt B w δ k x i := by
  rw [← h.heads i, internal_psi]
  exact moved_spin h δ k x i

theorem moved_transfer (i : Fin d) :
    photonMomentum₂ C o (moved h δ k x) (X.a (B.tree i 0)) = atWire x (B.transfer i) := by
  obtain ⟨j, hj | hj⟩ := h.input i
  · have hh : sense (X.rev j) (B.wire j) = B.transfer i :=
      funext fun k => (sense_apply _ _ _).trans (hj.2 k)
    rw [← hj.1, internal_light _ _ _ _ (photon _), head, moved_light, ← hh]
    cases X.rev j
    · rfl
    · simp only [sense, ↓reduceIte, atWire, map_neg]
  · have hh : -sense (X.rev j) (B.wire j) = B.transfer i :=
      funext fun k => (congrArg Neg.neg (sense_apply _ _ _)).trans (hj.2 k)
    rw [← hj.1, internal_light _ _ _ _ (back _), foot, moved_light, ← hh]
    cases X.rev j <;> simp [sense, atWire]

/-! ### Vertices -/

theorem spin_vertex (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ) (m : Line C → Vec)
    (a : Index κ) (v : FermionVertex κ) (e : Port G → PhotonSlot κ) (p : Option (Port G))
    (hm : Match v e p) (hg : PowerCounting.level g v.1 = 0) :
    site P (flavors P) D φ g 0 o m v.1 (atVertex a v.1) =
      insertion P D (φ v) (a.2.2 ∘ e) (cv (psiMomentum₂ C 0 m v)) p (a.1 v) (a.2.1 v) := by
  simp only [site,hg,here,atVertex,flOf,v.2,↓reduceDIte]
  cases p with
  | none =>
    rw [read_fermionCt _ _ _ _ _ _ _ _ _ _ _ _ hm,insertion,kinetic_real]
    rfl
  | some p =>
    obtain ⟨hk,hv⟩ := hm
    have he : e p = ⟨v.1,⟨0,by rw [hk]; decide⟩⟩ := by
      refine QED.ChainProof.Enum.ps_ext hv ?_
      have hu : (e p).2.val < 1 := (e p).2.isLt.trans_eq (by rw [hv,hk];rfl)
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)
    rw [read_gauge _ _ _ _ _ _ _ _ _ _ _ _ hk,insertion,Function.comp_apply,he]
    rfl

include h in
theorem tree_vertex (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ) (a : Index κ)
    (i : Fin d) : site P (flavors P) D φ g 0 o (moved h δ k x) (X.z i) (atVertex a (X.z i)) =
      photonV P D (cv (atWire x (B.transfer i)))
        (a.2.2 (X.a (B.tree i 0))) (a.2.2 (X.a (B.tree i 1))) := by
  have hh (j : Fin 2) : X.a (B.tree i j) =
      ⟨X.z i,⟨j.val,by rw [h.kind i]; exact j.isLt⟩⟩ :=
    QED.ChainProof.Enum.ps_ext (h.ct i j).1 (h.ct i j).2
  simp only [site,h.level_zero,here,atVertex]
  rw [read_photonCt _ _ _ _ _ _ _ _ _ _ _ _ (h.kind i),photonV_real,
    ← moved_transfer h δ k x o i,hh 0,hh 1]
  rfl

/-! ### The product -/

/-- The integrand at fixed indices: `p` are the momenta of the electron lines, `q` reads the
momentum of a wire. -/
def component (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (w : Word t G)
    (p : Slot w.length s → CVec) (q : Row t → CVec) (u : Paint s) (y : Gauge G)
    (a b : Indices w.length s) : ℂ :=
  ((∏ i, photonV P D (q (B.transfer i)) (y (B.tree i 0)) (y (B.tree i 1))) *
    ∏ j, bridge P ε (q (B.wire j)) (y (send j)) (y (take j))) *
  ∏ i, insertion P D (tint u i) y (p i) (rule B w i) (a i) (b i) *
    prop P ε (tint u i) (p i) (b i) (a (nextSlot i))

/-- The external indices. -/
abbrev PinnedAt (G : ℕ) (e : Fin 2 → Idx) := {y : Gauge G // ∀ i, y (.inl i) = e i}

/-- The integrand, summed over flavours and indices. -/
def integrand (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (w : Word t G) (e : Fin 2 → Idx)
    (p : Slot w.length s → CVec) (q : Row t → CVec) : ℂ :=
  ∑ u : Paint s, coefficient P u *
    ∑ y : PinnedAt G e, ∑ a, ∑ b, component P D ε B w p q u y.1 a b

variable (hl : 0 < w.length) (P D) (u : Paint s) (y : Gauge G) (a b : Indices w.length s)

theorem vertex_factors :
    sites P (flavors P) D (h.fill hl P u) g 0 o (moved h δ k x) (h.labels (y,a,b)) =
      (∏ i, insertion P D (tint u i) y (cv (spinAt B w δ k x i)) (rule B w i) (a i) (b i)) *
      ∏ i, photonV P D (cv (atWire x (B.transfer i))) (y (B.tree i 0)) (y (B.tree i 1)) := by
  rw [sites_eq,← h.allSites.prod_comp,Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change site _ _ _ _ _ _ _ _ (X.v i).1 (atVertex _ (X.v i).1) = _
    rw [spin_vertex _ _ _ _ _ _ _ _ _ (h.on_loop i) (h.level_zero _),h.filled,moved_psi,
      h.alpha,h.beta,show (h.labels (y,a,b)).2.2 ∘ X.a = y from funext (h.vector y a b)]
  · exact Finset.prod_congr rfl fun i _ => by
      change site _ _ _ _ _ _ _ _ (X.z i) (atVertex _ (X.z i)) = _
      rw [tree_vertex,h.vector,h.vector]

theorem electron_factors :
    (∏ f, spinLines P (flavors P) (h.fill hl P u) (moved h δ k x) f
      ((h.labels (y,a,b)).2.1 f.1) ((h.labels (y,a,b)).1 f.tail)) =
      ∏ i, prop P P.ε (tint u i) (cv (spinAt B w δ k x i)) (b i) (a (nextSlot i)) := by
  rw [← h.spin.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  change spinLines _ _ _ _ (X.e i) ((h.labels (y,a,b)).2.1 (X.e i).1)
    ((h.labels (y,a,b)).1 (X.e i).tail) = _
  simp only [spinLines,h.heads,h.filled,h.tails,h.alpha,h.beta,moved_spin,prop,epC_cv]

theorem photon_factors :
    (∏ j, lightLines P (moved h δ k x) j
      ((h.labels (y,a,b)).2.2 j.1) ((h.labels (y,a,b)).2.2 j.head)) =
      ∏ j, bridge P P.ε (cv (atWire x (B.wire j))) (y (send j)) (y (take j)) := by
  rw [← h.light.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  change lightLines _ _ (X.p i) ((h.labels (y,a,b)).2.2 (X.p i).1)
    ((h.labels (y,a,b)).2.2 (X.p i).head) = _
  rw [lightLines,Matrix.of_apply,moved_light,h.src,h.dst,h.vector,h.vector,bridge,phC_cv]
  cases X.rev i
  · rfl
  · exact congrArg ((1/I:ℂ) * ·) (photonPropagator_neg_swap _ _ _ _ _ _)

theorem pointwise :
    sites P (flavors P) D (h.fill hl P u) g 0 o (moved h δ k x) (h.labels (y,a,b)) *
    Frame.lines (spinLines P (flavors P) (h.fill hl P u) (moved h δ k x))
      (lightLines P (moved h δ k x)) (h.labels (y,a,b)) =
    component P D P.ε B w (fun i => cv (spinAt B w δ k x i)) (fun r => cv (atWire x r))
      u y a b := by
  rw [vertex_factors,Frame.lines,electron_factors,photon_factors,component,
    Finset.prod_mul_distrib]
  ring

theorem constraint (e : Fin 2 → Idx) :
    pins h.legs (h.labels (y,a,b)) = (0,0,e) ↔ ∀ i, y (.inl i) = e i := by
  simp only [pins,Prod.mk.injEq,Subsingleton.elim (α:=Fin 0 → Idx) _ 0,true_and]
  change (fun i => (h.labels (y,a,b)).2.2 (X.a (.inl i))) = _ ↔ _
  simp only [funext_iff,h.vector]

theorem index_sum (e : Fin 2 → Idx) (A : Index κ → ℂ) :
    (∑ l, if pins h.legs l = (0,0,e) then A l else 0) =
      ∑ y : PinnedAt G e, ∑ a, ∑ b, A (h.labels (y.1,a,b)) := by
  rw [← h.labels.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,constraint,← Finset.ite_sum_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

include hl in
/-- **The integrand at external momentum.** -/
theorem amplitude_eq (e : Fin 2 → Idx) :
    Graded.regulatedAmplitude P (flavors P) D C g 0 o (moved h δ k x) 0 0 e =
      integrand P D P.ε B w e (fun i => cv (spinAt B w δ k x i)) (fun r => cv (atWire x r)) := by
  rw [Graded.regulatedAmplitude,h.flavor_sum hl]
  refine Finset.sum_congr rfl fun u _ => congrArg (coefficient P u * ·) ?_
  rw [identify P _ D _ g _ _ _ h.legs,diagram,network,index_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => pointwise P D h δ k x o hl _ _ _ _

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
