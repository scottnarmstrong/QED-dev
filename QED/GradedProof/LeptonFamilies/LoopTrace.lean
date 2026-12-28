/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Straight
public import QED.FourLoop.PowerCounting.PolarEndpoint
public import QED.FourLoop.PowerCounting.PolarVanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vacuum polarization at zero momentum as a trace, for any family of leptons

`Word`, `Env`, `Layout` and `Valid` describe a vacuum-polarization graph by the word of its marked
fermion loop. Here the lines and vertices carry the masses and counterterms of an arbitrary family
of leptons, with one flavour on each closed loop (`Paint`). `evaluation`: at zero momentum the
prescribed value of the graph is the absolutely convergent integral over imaginary energies of
`total`, the flavour sum of a trace around the marked loop.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing
open QED.Numerical.Level QED.GradedProof.RPi4
open Matrix QED.Dirac QED.OneLoop
open QED.Wick (FermionVertex PhotonSlot VertexKind)
open QED.Minkowski (dot dot_eq)
open QED.TwoLoop.Bridge QED.GradedProof
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {Fl : Type} {P : Params} {Φ : Lepton.Flavors Fl} {D : Counterterms Fl} {g : Grading κ}
variable {B : Env t G d s} {w : Word t G} {X : Layout C G d s w.length}
variable {rep : Fl → Fl}

/-! ### Lines and vertices -/

/-- One flavour for the marked loop and one for each other loop. -/
abbrev Paint (Fl : Type) (s : ℕ) := Channel s → Fl

/-- The kinetic counterterm of the flavour `f`. -/
def kinetic (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl) (k : CVec) : Mat :=
  (-I) • (((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ) • slashC k +
    ((P.e ^ 2 * D.dm f 0 * Φ.mass f : ℝ) : ℂ) • (1 : Mat))

def insertion (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl) (y : Gauge G)
    (k : CVec) : Option (Port G) → Mat
  | none => kinetic P Φ D f k
  | some p => gaugeV P (y p)

def prop (Φ : Lepton.Flavors Fl) (ε : ℝ) (f : Fl) (k : CVec) : Mat :=
  (1 / I) • epC (Φ.mass f) ε k

def photonV (P : Params) (D : Counterterms Fl) (k : CVec) (i j : Idx) : ℂ :=
  -(I / 2) * (((P.e ^ 2 * D.d₃ 0 : ℝ) : ℂ) *
    (dotC k k * (Minkowski.metric i j : ℂ) - k i * k j))

theorem photonV_real (P : Params) (D : Counterterms Fl) (k : Vec) (i j : Idx) :
    photonV P D (cv k) i j =
    -(I / 2) * ((P.e ^ 2 * D.d₃ 0 * twoPhoton k i j : ℝ) : ℂ) := by
  simp only [photonV, dotC_cv, twoPhoton, ofReal_mul, ofReal_sub]
  rfl

theorem kinetic_real (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl)
    (k : Vec) :
    kinetic P Φ D f (cv k) = (-I) • twoSpin (P.e ^ 2 * D.d₂ f 0 : ℝ)
      (P.e ^ 2 * D.dm f 0 * Φ.mass f : ℝ) k := by
  rw [kinetic, slashC_cv, twoSpin]

theorem spin_site (φ : Flavoring Fl κ) (k : Line C → Vec)
    (x : Index κ) (v : FermionVertex κ) (a : Port G → PhotonSlot κ) (p : Option (Port G))
    (hm : Match v a p) (hg : PowerCounting.level g v.1 = 0) :
    site P Φ D φ g 0 0 k v.1 (atVertex x v.1) =
      insertion P Φ D (φ v) (x.2.2 ∘ a) (cv (psiMomentum₂ C 0 k v)) p (x.1 v) (x.2.1 v) := by
  simp only [site, hg, here, atVertex, flOf, v.2, ↓reduceDIte]
  cases p with
  | none =>
    rw [read_fermionCt _ _ _ _ _ _ _ _ _ _ _ _ hm, insertion, kinetic_real]
    rfl
  | some p =>
    obtain ⟨hk, hv⟩ := hm
    have he : a p = ⟨v.1, ⟨0, by rw [hk]; decide⟩⟩ := by
      refine QED.ChainProof.Enum.ps_ext hv ?_
      have hu : (a p).2.val < 1 := (a p).2.isLt.trans_eq (by rw [hv, hk]; rfl)
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)
    rw [read_gauge _ _ _ _ _ _ _ _ _ _ _ _ hk, insertion, Function.comp_apply, he]
    rfl

theorem tree_site (h : Valid B w X g) (φ : Flavoring Fl κ) (x : Loops (t + 1))
    (z : ℝ) (a : Index κ) (i : Fin d) :
    site P Φ D φ g 0 0 (h.cutPlane x z) (X.z i) (atVertex a (X.z i)) =
      photonV P D (cv (Frame.axis (rotate (atWire x (B.transfer i))) z))
        (a.2.2 (X.a (B.tree i 0))) (a.2.2 (X.a (B.tree i 1))) := by
  have hh (j : Fin 2) : X.a (B.tree i j) =
      ⟨X.z i, ⟨j.val, by rw [h.kind i]; exact j.isLt⟩⟩ :=
    QED.ChainProof.Enum.ps_ext (h.ct i j).1 (h.ct i j).2
  simp only [site, h.level_zero, here, atVertex]
  rw [read_photonCt _ _ _ _ _ _ _ _ _ _ _ _ (h.kind i), photonV_real, ← h.transfer_input x z i,
    hh 0, hh 1]
  rfl

/-! ### One flavour on each closed loop -/

def tint (u : Paint Fl s) (i : Slot l s) : Fl := u (channel i)

def coefficient (Φ : Lepton.Flavors Fl) (u : Paint Fl s) : ℂ := ∏ j, (Φ.coeff (u j) : ℂ)

section Colour

variable (h : Valid B w X g) (hl : 0 < w.length)
include h hl

def paintEquiv : Paint Fl s ≃ Color C Fl :=
  Equiv.arrowCongr (h.loopEquiv hl) (Equiv.refl _)

def fill (Φ : Lepton.Flavors Fl) (u : Paint Fl s) : Flavoring Fl κ :=
  coloring Φ (paintEquiv h hl u)

theorem filled (Φ : Lepton.Flavors Fl) (u : Paint Fl s) (i : Slot w.length s) :
    fill h hl Φ u (X.v i) = tint u i := by
  simp only [fill, coloring, h.tag_at hl, Option.elim_some]
  exact congrArg u ((h.loopEquiv hl).symm_apply_apply _)

theorem colour_weight (Φ : Lepton.Flavors Fl) (u : Paint Fl s) :
    (∏ z, (Φ.coeff ((paintEquiv h hl u) z) : ℂ)) = coefficient Φ u := by
  rw [← (h.loopEquiv hl).prod_comp]
  exact Finset.prod_congr rfl fun _ _ => congrArg (fun f => (Φ.coeff f : ℂ))
    (congrArg u ((h.loopEquiv hl).symm_apply_apply _))

theorem flavour_sum [Fintype Fl] (Φ : Lepton.Flavors Fl) (H : Flavoring Fl κ → ℂ) :
    (∑ φ ∈ Finset.univ.filter (Graded.Preserves Φ C), (Graded.loopWeight Φ C φ : ℂ) * H φ) =
      ∑ u : Paint Fl s, coefficient Φ u * H (fill h hl Φ u) := by
  rw [color_sum Φ C H, ← (paintEquiv h hl).sum_comp]
  exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (colour_weight h hl Φ u)

end Colour

/-! ### The integrand as a product over the word -/

section Component

variable (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (ε : ℝ) (B : Env t G d s)
  (w : Word t G) (R : Vec → CVec) (x : Loops (t + 1)) (u : Paint Fl s) (y : Gauge G)

def spotFactor (i : Slot w.length s) : Mat :=
  insertion P Φ D (tint u i) y (R (atSpin B w x i)) (rule B w i)

def lineFactor (i : Slot w.length s) : Mat := prop Φ ε (tint u i) (R (atSpin B w x i))

def trees : ℂ :=
  ∏ i, photonV P D (R (atWire x (B.transfer i))) (y (B.tree i 0)) (y (B.tree i 1))

def component (a b : Indices w.length s) : ℂ :=
  (trees P D B R x y * wires P ε B R x y) *
    ∏ i, spotFactor P Φ D B w R x u y i (a i) (b i) *
      lineFactor Φ ε B w R x u i (b i) (a (nextSlot i))

end Component

def expanded [Fintype Fl] (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (ε : ℝ)
    (B : Env t G d s) (w : Word t G) (R : Vec → CVec) (x : Loops (t + 1)) : ℂ :=
  ∑ u : Paint Fl s, coefficient Φ u *
    ∑ y : Lor G, ∑ a, ∑ b, component P Φ D ε B w R x u y.1 a b

section Slice

variable (h : Valid B w X g) (hl : 0 < w.length) (x : Loops (t + 1)) (z : ℝ)
  (u : Paint Fl s) (y : Gauge G) (a b : Indices w.length s)

theorem vertex_product :
    sites P Φ D (fill h hl Φ u) g 0 0 (h.cutPlane x z) (h.labels (y, a, b)) =
      (∏ i, spotFactor P Φ D B w (sectionAt z) x u y i (a i) (b i)) *
        trees P D B (sectionAt z) x y := by
  rw [sites_eq, ← h.allSites.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change site _ _ _ _ _ _ _ _ (X.v i).1 (atVertex _ (X.v i).1) = _
    rw [spin_site _ _ _ _ _ _ (h.on_loop i) (h.level_zero _), filled, h.kinetic_input,
      h.alpha, h.beta, show (h.labels (y, a, b)).2.2 ∘ X.a = y from funext (h.vector y a b)]
    rfl
  · exact Finset.prod_congr rfl fun i _ => by
      change site _ _ _ _ _ _ _ _ (X.z i) (atVertex _ (X.z i)) = _
      rw [tree_site h, h.vector, h.vector]
      rfl

theorem electron_product :
    (∏ f, spinLines P Φ (fill h hl Φ u) (h.cutPlane x z) f
      ((h.labels (y, a, b)).2.1 f.1) ((h.labels (y, a, b)).1 f.tail)) =
      ∏ i, lineFactor Φ P.ε B w (sectionAt z) x u i (b i) (a (nextSlot i)) := by
  rw [← h.spin.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  change spinLines _ _ _ _ (X.e i) ((h.labels (y, a, b)).2.1 (X.e i).1)
    ((h.labels (y, a, b)).1 (X.e i).tail) = _
  simp only [spinLines, h.heads, filled, h.tails, h.alpha, h.beta, Valid.cutPlane, sliced,
    h.eval_spin, lineFactor, prop, sectionAt, epC_cv]

theorem pointwise :
    sites P Φ D (fill h hl Φ u) g 0 0 (h.cutPlane x z) (h.labels (y, a, b)) *
    Frame.lines (spinLines P Φ (fill h hl Φ u) (h.cutPlane x z))
      (lightLines P (h.cutPlane x z)) (h.labels (y, a, b)) =
    component P Φ D P.ε B w (sectionAt z) x u y a b := by
  rw [vertex_product, Frame.lines, electron_product, h.photon_product, component,
    Finset.prod_mul_distrib]
  ring

theorem spin_sum :
    Frame.indexed P Φ D (fill h hl Φ u) g 0 0 (h.cutPlane x z) active =
    ∑ y : Lor G, ∑ a, ∑ b, component P Φ D P.ε B w (sectionAt z) x u y.1 a b := by
  rw [Frame.indexed, identify P _ D _ g _ _ _ h.legs, diagram, network]
  rw [h.index_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => pointwise h hl x z _ _ _ _

include hl in
theorem on_slice [Fintype Fl] [DecidableEq Fl] :
    Frame.weighted P Φ D g 0 0 (h.cutPlane x z) active =
      expanded P Φ D P.ε B w (sectionAt z) x := by
  rw [Frame.weighted, Graded.regulatedAmplitude, flavour_sum h hl]
  exact Finset.sum_congr rfl fun u _ =>
    congrArg (coefficient Φ u * ·) (spin_sum h hl x z u)

end Slice

/-! ### Imaginary energies -/

section Lift

variable (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl) (p : Vec) (i j : Idx)

theorem insertion_lift (y : Gauge G) (a : Option (Port G)) :
    Continues (fun z => insertion P Φ D f y (sectionAt z p) a i j)
      (insertion P Φ D f y (rotate p) a i j) := by
  cases a with
  | some a => exact Continues.const _
  | none =>
    refine axis_entire (rotate p) (f := fun v => kinetic P Φ D f v i j) ?_
    simp only [kinetic, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact differentiable_const _ |>.mul
      (((differentiable_const _).mul (slash_diff i j)).add_const _)

theorem photon_lift :
    Continues (fun z => photonV P D (sectionAt z p) i j) (photonV P D (rotate p) i j) := by
  refine axis_entire (rotate p) (f := fun v => photonV P D v i j) ?_
  have he (m : Idx) : Differentiable ℂ (fun v : CVec => v m) := differentiable_apply _
  exact (differentiable_const _).mul ((differentiable_const _).mul
    ((differentiable_dotC.mul_const _).sub ((he i).mul (he j))))

theorem bridge_lift_of (hγ : 0 < P.mγ) (hΛ : 0 < P.Λ) :
    Continues (fun z => bridge P (1 * prescriptionAt z) (sectionAt z p) i j)
      (bridge P 0 (rotate p) i j) :=
  (Continues.const _).mul ((Continues.const _).mul
    (continue_sub (axis_inv one_ne_zero _ (rotate_ne hγ p))
      (axis_inv one_ne_zero _ (rotate_ne hΛ p))))

variable {P Φ}

theorem prop_lift (hm : 0 < Φ.mass f) :
    Continues (fun z => prop Φ (1 * prescriptionAt z) f (sectionAt z p) i j)
      (prop Φ 0 f (rotate p) i j) := by
  simp only [prop, epC, Matrix.smul_apply, smul_eq_mul]
  apply (Continues.const _).mul
  apply (axis_inv one_ne_zero _ (rotate_ne hm p)).mul
  refine axis_entire (rotate p) (f := fun v => numC (Φ.mass f) v i j) ?_
  exact (differentiable_const _).sub (slash_diff i j)

end Lift

variable [Fintype Fl] [DecidableEq Fl]

theorem expanded_lift (hA : Admissible P Φ rep) (D : Counterterms Fl) (B : Env t G d s)
    (w : Word t G) (x : Loops (t + 1)) :
    Continues (fun z => expanded P Φ D (1 * prescriptionAt z) B w (sectionAt z) x)
      (expanded P Φ D 0 B w rotate x) := by
  unfold expanded
  refine Continues.sum _ fun u _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun y _ => Continues.sum _ fun a _ => Continues.sum _ fun b _ => ?_
  unfold component trees wires
  refine Continues.mul (Continues.mul (Continues.prod _ fun i _ => ?_)
    (Continues.prod _ fun j _ => ?_)) (Continues.prod _ fun i _ => ?_)
  · exact photon_lift ..
  · exact bridge_lift_of _ _ _ _ hA.photon_pos hA.cutoff_pos
  · exact (insertion_lift ..).mul (prop_lift _ _ _ _ (hA.mass_pos _))

theorem route_safe (h : Valid B w X g) (hA : Admissible P Φ rep) (x : Loops (t + 1)) :
    LineSafe P Φ (h.route x) := by
  intro i m hm
  rcases i with i | j
  · obtain ⟨f, -, rfl⟩ := hm
    exact rotate_ne (hA.mass_pos f) _
  · rcases (show m = P.mγ ∨ m = P.Λ from hm) with rfl | rfl
    · exact rotate_ne hA.photon_pos _
    · exact rotate_ne hA.cutoff_pos _

theorem endpoint (h : Valid B w X g) (hl : 0 < w.length) (hA : Admissible P Φ rep)
    (x : Loops (t + 1)) :
    LeptonFamilies.amplitude P Φ D g 0 0 active.1 active.2.1 active.2.2 (h.route x) 0 =
      expanded P Φ D 0 B w rotate x := by
  refine (axis_amplitude P Φ D g 0 0 (h.route x) one_ne_zero (route_safe h hA x) active).unique
    (expanded_lift hA D B w x) (fun z => ?_)
  exact on_slice (P := {P with ε := 1 * prescriptionAt z}) h hl x z

/-- The prescribed value of a graph at zero momentum, in the coordinates of a word. -/
theorem routed_value {ι : Type} [Fintype ι] {L : ℕ} {Y : ι ≃ Line C} {R : ι → Row L}
    (hA : Admissible P Φ rep) (hb : Blocked Φ D g rep C) (hc : External C) (hn : n C = L)
    (h : Conserved (fun i => (Y i).ends) R) (hpiv : Pivots R) (f : Loops L → ℂ)
    (he : ∀ x, LeptonFamilies.amplitude P Φ D g 0 0 active.1 active.2.1 active.2.2
      (paths Y R x) 0 = f x) :
    Integrable f ∧ response P Φ D g 0 0 0 active.1 active.2.1 active.2.2 C 0 =
      RealForm.wick L * ∫ x, f x := by
  subst L
  have hu := unimodular rfl h hpiv
  let M := matrixAct Vec (chart rfl Y R)
  let H := LeptonFamilies.evalOn P Φ D g 0 0 (0 : Line C → Vec) active (RealForm.plane 0)
  have hf : f = H ∘ M := by
    funext x
    rw [← he x]
    unfold Function.comp H LeptonFamilies.evalOn
    congr 1
    funext i
    change rotate (realize x (R (Y.symm i))) =
      Plane.point _ 0 (reading (coefficients C i) (matAct (chart rfl Y R) x))
    rw [use_chart h]
    simp [Plane.point, rotate]
    funext j
    exact ofReal_zero
  rw [hf]
  constructor
  · have hi : Integrable H := evalOn_integrable 0 0 hA.toBlocks hb hc (hA.good_plane C 0) active
    exact ((preserves hu).integrable_comp hi.aestronglyMeasurable).mpr hi
  · rw [response_eq (P := P) 0 0 0 hA.toBlocks hb hc
      (by rw [Plane.zero_parts]; exact fun s => hA.good_plane C s) active, Plane.zero_parts]
    exact congrArg (RealForm.wick (n C) * ·)
      (integral_comp_linearMap_of_abs_det_eq_one volume M (unit_action hu) H).symm

/-! ### The trace around the marked loop -/

section Trace

variable (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (B : Env t G d s)
  (w : Word t G) (r : Loops t) (v : Vec) (u : Paint Fl s) (y : Gauge G)

def packet (f : Fl) (p : Option (Port G)) (k : Vec) : Mat :=
  insertion P Φ D f y (rotate k) p * prop Φ 0 f (rotate k)

def link (e : Step t G) : Mat :=
  packet P Φ D y (u (.inl ())) e.port (v + realize r e.offset)

def primary : Mat := (w.map (link P Φ D r v u y)).prod

def passive (j : Fin s × Fin 2) : Mat :=
  packet P Φ D y (u (.inr j.1)) (some (B.bubble j)) (realize r (B.second j))

def fixedPart : ℂ :=
  trees P D B rotate (Fin.cons (0 : Vec) r) y * wires P 0 B rotate (Fin.cons (0 : Vec) r) y *
    ∑ a : Fin s × Fin 2 → Idx, ∏ j, passive P Φ D B r u y j (a j) (a (j.1, advance j.2))

/-- The integrand for one flavour on each loop. -/
def painted (x : Loops (t + 1)) : ℂ :=
  ∑ y : Lor G, fixedPart P Φ D B (Fin.tail x) u y.1 *
    (primary P Φ D w (Fin.tail x) (x 0) u y.1).trace

/-- The integrand after the flavour sum. -/
def total (x : Loops (t + 1)) : ℂ := ∑ u, coefficient Φ u * painted P Φ D B w u x

variable (x : Loops (t + 1))

omit [Fintype Fl] [DecidableEq Fl] in
theorem combine_spin (a : Indices w.length s) :
    (∑ b, component P Φ D 0 B w rotate x u y a b) =
      (trees P D B rotate x y * wires P 0 B rotate x y) *
      ∏ i, (spotFactor P Φ D B w rotate x u y i * lineFactor Φ 0 B w rotate x u i)
        (a i) (a (nextSlot i)) := by
  simp only [component, Matrix.mul_apply]
  rw [Fintype.prod_sum, Finset.mul_sum]

omit [Fintype Fl] [DecidableEq Fl] in
theorem split_active (hl : 0 < w.length) :
    (∑ a, ∑ b, component P Φ D 0 B w rotate x u y a b) =
      fixedPart P Φ D B (Fin.tail x) u y * (primary P Φ D w (Fin.tail x) (x 0) u y).trace := by
  simp only [combine_spin, ← Finset.mul_sum]
  rw [slot_sum w hl _ (link P Φ D (Fin.tail x) (x 0) u y)
    (passive P Φ D B (Fin.tail x) u y) (fun _ => rfl) (fun _ => rfl), ← mul_assoc]
  rfl

omit [DecidableEq Fl] in
theorem contracted (hl : 0 < w.length) :
    expanded P Φ D 0 B w rotate x = total P Φ D B w x := by
  unfold expanded total painted
  simp only [split_active P Φ D B w _ _ _ hl]

end Trace

/-- **The value of a vacuum-polarization graph at zero momentum** is an absolutely convergent
integral of a trace around the marked loop. -/
theorem evaluation (h : Valid B w X g) (hl : 0 < w.length) (hA : Admissible P Φ rep)
    (hb : Blocked Φ D g rep C) (hc : External C) (hn : n C = t + 1) :
    Integrable (total P Φ D B w) ∧
    response P Φ D g 0 0 0 active.1 active.2.1 active.2.2 C 0 =
      RealForm.wick (t + 1) * ∫ x, total P Φ D B w x := by
  have hh := routed_value (Y := h.arcs) hA hb hc hn h.balanced h.pivots _
    (endpoint (D := D) h hl hA)
  have ht : expanded P Φ D 0 B w rotate = total P Φ D B w :=
    funext fun x => contracted _ _ _ _ _ _ hl
  rwa [ht] at hh

end

end QED.LeptonFamilies

end
