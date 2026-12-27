/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwo.MarkedEntry
public import QED.FourLoop.Shares.LineValue

/-!
# Hosts with electron counterterms of any level

`ChainPilot.Marked.Valid` asks that all electron counterterms of the graph have level `0`. Here the
vertices of the open line may have any levels `lev i`. A counterterm of level `l` is a counterterm
of level `0` for the coefficients `down P D l`, whose level `n` is `P.e ^ (2 * l)` times the level
`n + l` of `D` (`localVertex_level`). So the integrand is that of the host, with the coefficients
`down P D (lev i)` at the vertex `i` (`rawAt`).

`Levelled.value` is for vertex graphs, `Line.Levelled.value` for self-energy graphs.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Piece Id Duo Cell FieldsAt Ends indices Colors Match on)
open QED.Graded QED.OrderNine
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.ChainPilot.Mixed (realize ctTerm node siteTerm spinTerm light internalTerm pieceTerm norm
  inner weight)
open QED.TwoLoop QED.ChainProof.SetANest QED.TwoLoop.Routing

namespace QED.FourLoop.Rows

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The coefficients `D` moved down by `l` levels, with the power of the charge that belongs to this
shift. -/
noncomputable def down (P : Params) (D : Ct) (l : ℕ) : Ct where
  d₁ f n := P.e ^ (2 * l) * D.d₁ f (n + l)
  d₂ f n := P.e ^ (2 * l) * D.d₂ f (n + l)
  dm f n := P.e ^ (2 * l) * D.dm f (n + l)
  d₃ n := P.e ^ (2 * l) * D.d₃ (n + l)

theorem down_zero (P : Params) (D : Ct) : down P D 0 = D := by
  simp only [down, mul_zero, pow_zero, one_mul, Nat.add_zero]

theorem on_zero (i : Fin N) : on (0 : Graded.Grading κ) i = 0 := by
  unfold on
  split <;> rfl

theorem shift_power (e d : ℝ) (l : ℕ) :
    e ^ (2 * (0 + 1)) * (e ^ (2 * l) * d) = e ^ (2 * (l + 1)) * d := by ring

/-- The open line of a host with the coefficients `E i` at the vertex `i`. -/
noncomputable def openSum (P : Params) (H : Host) (E : Fin (H.m + 1) → Ct) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) : ℂ :=
  ∑ y : Spin H, (∏ j, atOpen P (E j) H p' p ℓ t d y j) * spine P H p' p ℓ y

/-- The integrand of a host with the coefficients `E i` at the vertex `i` of the open line and the
coefficients `D` in the insertions. -/
noncomputable def rawAt (P : Params) (D : Ct) (H : Host) (E : Fin (H.m + 1) → Ct)
    (p' p : Momentum) (t : Ends) (ℓ : Fin H.l → Momentum) : ℂ :=
  ∑ d, norm H.s * (openSum P H E p' p ℓ t d * Marked.links P H p' p ℓ d) *
    ∏ i, I * inner P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i)

/-- The sum over the flavours and fields of the insertions. -/
theorem sum_paint (P : Params) (D : Ct) (H : Host) (p' p : Momentum) (ℓ : Fin H.l → Momentum)
    (d : Keys H) (c : ℂ) :
    (∑ x : Paint H, (∏ i, weight P (colors x i)) * (c * ∏ i, ∑ w,
      pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i) w)) =
      c * ∏ i, ∑ f, weight P f * ∑ w,
        pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) f w := by
  rw [← by_flavor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

section Vertex

variable {C : Contraction 1 1 κ} {H : Host} {X : Data C H} {gr : Graded.Grading κ}

/-- A vertex of level `l` for `D` is a vertex of level `0` for `down P D l`. -/
theorem localVertex_level (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ) {i : Fin N} {l : ℕ}
    (h : on gr i = l) : Mixed.localVertex P D C gr φ p' p k s i =
      Mixed.localVertex P (down P D l) C 0 φ p' p k s i := by
  unfold Mixed.localVertex
  simp only [h, on_zero, down, Nat.zero_add, shift_power]

/-- The conditions of `Marked.Valid`, where the vertex `i` of the open line has the level `lev i`
and the vertices of the insertions have level `0`. -/
structure Levelled (X : Data C H) (gr : Graded.Grading κ) (lev : Fin (H.m + 1) → ℕ) : Prop where
  valid : Valid X 0
  open_level : ∀ i, on gr (X.v (.inl i)).1 = lev i
  legs_level : ∀ j, on gr (X.v (.inr j)).1 = 0
  blank_level : ∀ i, on gr (X.z i) = 0

namespace Levelled

variable {lev : Fin (H.m + 1) → ℕ} (h : Levelled X gr lev)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem vertex_product (hw : Wired H) :
    (∏ i, Mixed.localVertex P D C gr (h.valid.flav x) p' p (h.valid.mom p' p ℓ)
        (h.valid.fields t d w) i) =
      (∏ j, atOpen P (down P D (lev j)) H p' p ℓ t d w.1 j) *
      ∏ i, siteTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) (w.2 i) := by
  rw [h.valid.splits, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma, mul_assoc]
  simp only [localVertex_level P D _ p' p _ _ (h.open_level _),
    localVertex_level P D _ p' p _ _ (h.legs_level _),
    localVertex_level P D _ p' p _ _ (h.blank_level _), down_zero,
    h.valid.ct_vertex hw, h.valid.open_factor, h.valid.inner_factor, siteTerm, colors,
    Finset.prod_mul_distrib]

theorem amplitude (hw : Wired H) :
    Graded.contractionAmplitude P (flavors P) D C (h.valid.flav x) gr (fun _ => p)
      (fun _ => p' - p) (h.valid.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    ∑ d, openSum P H (fun i => down P D (lev i)) p' p ℓ t d * Marked.links P H p' p ℓ d *
      ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) w := by
  classical
  rw [Graded.contractionAmplitude, h.valid.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [openSum, Finset.sum_mul]
  refine Eq.trans ?_ (independent (fun y : Spin H =>
    (∏ j, atOpen P (down P D (lev j)) H p' p ℓ t d y j) * spine P H p' p ℓ y *
      Marked.links P H p' p ℓ d) (fun i =>
    pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i)))
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i, Mixed.localVertex P D C gr (h.valid.flav x) p' p (h.valid.mom p' p ℓ)
      (h.valid.fields t d w) i) *
    (∏ e : FermionLine C, (1 / I) * electronPropagator
      ((flavors P).mass (h.valid.flav x e.1)) P.ε
      (h.valid.mom p' p ℓ (.inl e)) ((h.valid.fields t d w).2.1 e.1)
      ((h.valid.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1 / I) * photonPropagator P.mγ P.Λ P.ε (h.valid.mom p' p ℓ (.inr g))
      ((h.valid.fields t d w).2.2 g.1) ((h.valid.fields t d w).2.2 g.head)) = _
  rw [h.vertex_product P D x p' p ℓ t d w hw, h.valid.electron_product, h.valid.photon_product]
  simp only [pieceTerm, Finset.prod_mul_distrib]
  ring

theorem integrand (hw : Wired H) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr H.l (fun _ => p) (fun _ => p' - p)
          (h.valid.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      rawAt P D H (fun i => down P D (lev i)) p' p t ℓ := by
  classical
  rw [routedIntegrand, Graded.regulatedAmplitude, h.valid.sum_flav, h.valid.signs]
  change _ * (norm H.l * _) = _
  simp only [h.valid.normalization, h.amplitude P D _ p' p ℓ t hw, h.valid.weights, rawAt,
    remove_I]
  conv_lhs => arg 2; arg 2; arg 2; ext; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e := sum_paint P D H p' p ℓ d
    (openSum P H (fun i => down P D (lev i)) p' p ℓ t d * Marked.links P H p' p ℓ d)
  refine (congrArg _ (congrArg _ e)).trans ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- The signed value of a vertex graph is the energy-first integral of `rawAt`. -/
theorem value (hw : Wired H) (ha : Conserved X) (hi : Invertible X) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (rawAt P D H (fun i => down P D (lev i)) p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.valid.loops (h.valid.mom p' p)
    (h.valid.conserved ha p' p) (matrix X) hi.unit (offset X p' p) (h.valid.map p' p),
    Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext fun ℓ => h.integrand P D p' p ℓ t hw)

end Levelled

end Vertex

/-! ### Self-energy graphs -/

namespace Line

open QED.FourLoop.Shares

variable {C : Contraction 1 0 κ} {H : Host} {X : Shares.Line.Data C H} {gr : Graded.Grading κ}

theorem localVertex_level (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ) {i : Fin N} {l : ℕ}
    (h : on gr i = l) : Shares.Line.localVertex P D C gr φ p k s i =
      Shares.Line.localVertex P (down P D l) C 0 φ p k s i := by
  unfold Shares.Line.localVertex
  simp only [h, on_zero, down, Nat.zero_add, shift_power]

/-- The conditions of `Shares.Line.Valid`, with the level `lev i` at the vertex `i` of the open line
and level `0` in the insertions. -/
structure Levelled (X : Shares.Line.Data C H) (gr : Graded.Grading κ)
    (lev : Fin (H.m + 1) → ℕ) : Prop where
  valid : Shares.Line.Valid X 0
  open_level : ∀ i, on gr (X.v (.inl i)).1 = lev i
  legs_level : ∀ j, on gr (X.v (.inr j)).1 = 0
  blank_level : ∀ i, on gr (X.z i) = 0

namespace Levelled

variable {lev : Fin (H.m + 1) → ℕ} (h : Levelled X gr lev)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem vertex_product (hw : Wired H) :
    (∏ i, Shares.Line.localVertex P D C gr (h.valid.flav x) p (h.valid.mom p p ℓ)
        (h.valid.fields t d w) i) =
      (∏ j, atOpen P (down P D (lev j)) H p p ℓ t d w.1 j) *
      ∏ i, siteTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) (w.2 i) := by
  rw [h.valid.splits, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma, mul_assoc]
  simp only [localVertex_level P D _ p _ _ (h.open_level _),
    localVertex_level P D _ p _ _ (h.legs_level _),
    localVertex_level P D _ p _ _ (h.blank_level _), down_zero,
    h.valid.ct_vertex hw, h.valid.open_factor, h.valid.inner_factor, siteTerm, colors,
    Finset.prod_mul_distrib]

theorem amplitude (hw : Wired H) :
    Graded.contractionAmplitude P (flavors P) D C (h.valid.flav x) gr ![p] ![]
      (h.valid.mom p p ℓ) (fun _ => t.1) (fun _ => t.2.1) ![] =
    ∑ d, openSum P H (fun i => down P D (lev i)) p p ℓ t d * Marked.links P H p p ℓ d *
      ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) w := by
  classical
  rw [Graded.contractionAmplitude, h.valid.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [openSum, Finset.sum_mul]
  refine Eq.trans ?_ (independent (fun y : Spin H =>
    (∏ j, atOpen P (down P D (lev j)) H p p ℓ t d y j) * spine P H p p ℓ y *
      Marked.links P H p p ℓ d) (fun i =>
    pieceTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i)))
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i, Shares.Line.localVertex P D C gr (h.valid.flav x) p (h.valid.mom p p ℓ)
      (h.valid.fields t d w) i) *
    (∏ e : FermionLine C, (1 / I) * electronPropagator
      ((flavors P).mass (h.valid.flav x e.1)) P.ε
      (h.valid.mom p p ℓ (.inl e)) ((h.valid.fields t d w).2.1 e.1)
      ((h.valid.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1 / I) * photonPropagator P.mγ P.Λ P.ε (h.valid.mom p p ℓ (.inr g))
      ((h.valid.fields t d w).2.2 g.1) ((h.valid.fields t d w).2.2 g.head)) = _
  rw [h.vertex_product P D x p ℓ t d w hw, h.valid.electron_product, h.valid.photon_product]
  simp only [pieceTerm, Finset.prod_mul_distrib]
  ring

theorem integrand (hw : Wired H) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr H.l ![p] ![] (h.valid.mom p p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) ![] =
      rawAt P D H (fun i => down P D (lev i)) p p t ℓ := by
  classical
  rw [routedIntegrand, Graded.regulatedAmplitude, h.valid.sum_flav, h.valid.signs]
  change _ * (norm H.l * _) = _
  simp only [h.valid.normalization, h.amplitude P D _ p ℓ t hw, h.valid.weights, rawAt, remove_I]
  conv_lhs => arg 2; arg 2; arg 2; ext; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e := sum_paint P D H p p ℓ d
    (openSum P H (fun i => down P D (lev i)) p p ℓ t d * Marked.links P H p p ℓ d)
  refine (congrArg _ (congrArg _ e)).trans ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- The signed value of a self-energy graph is the energy-first integral of `rawAt`. -/
theorem value (hw : Wired H) (ha : Shares.Line.Conserved X) (hi : Shares.Line.Invertible X) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![] =
      jointEnergyFirstIntegral H.l (rawAt P D H (fun i => down P D (lev i)) p p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.valid.loops (h.valid.mom p p)
    (h.valid.conserved ha p) (Shares.Line.matrix X) hi.unit (Shares.Line.offset X p p)
    (h.valid.map p p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext fun ℓ => h.integrand P D p ℓ t hw)

end Levelled

end Line

end QED.FourLoop.Rows

end
