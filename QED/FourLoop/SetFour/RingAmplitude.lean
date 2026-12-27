/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingBase

/-!
# The value of a graph with an open line, one closed loop and photon insertions

`Valid.value`: the signed value of a contraction that is the graph of a host is the energy-first
integral of `raw`. The function `raw` is a sum over the Lorentz indices of the photon ports of the
product of the open line, the closed loop (with its sign and the sum over the electron and its two
Pauli-Villars regulator fermions), the photon propagators, and one factor `Mixed.inner` for each
insertion.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell
  Colors Match on Linear basis realize atV weight)
open QED.ChainPilot.Mixed (localVertex ctTerm node siteTerm spinTerm light internalTerm pieceTerm
  norm inner)
open QED.ChainPilot.Marked (Rule Tip openNode)
open QED.Graded QED.OrderNine QED.TwoLoop.Routing QED.TwoLoop
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion QED.ChainProof.SetANest
open scoped Real

namespace QED.FourLoop.Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}

/-! ### Fields -/

abbrev Spin (H : Host) := (Fin H.m → Id) × (Fin H.m → Id)
abbrev RingSpin (H : Host) := (Fin (H.c + 1) → Id) × (Fin (H.c + 1) → Id)
abbrev Keys (H : Host) := (Fin H.b → Id) × (Fin H.r → Duo)
abbrev Cells (H : Host) := (i : Fin H.r) → Cell (H.A i)
abbrev Bind (H : Host) := (Spin H × RingSpin H) × Cells H

def alpha (i : Id) (w : Bind H) : Site H → Id
  | .inl a => (Fin.snoc w.1.1.1 i : Fin (H.m + 1) → Id) a
  | .inr (.inl a) => w.1.2.1 a
  | .inr (.inr ⟨j, a⟩) => (w.2 j).2.1 a

def beta (i : Id) (w : Bind H) : Site H → Id
  | .inl a => (Fin.cons i w.1.1.2 : Fin (H.m + 1) → Id) a
  | .inr (.inl a) => w.1.2.2 a
  | .inr (.inr ⟨j, a⟩) => (w.2 j).2.2 a

def lor (μ : Id) (d : Keys H) (w : Bind H) : Port H → Id
  | .inl a => a.elim μ d.1
  | .inr ⟨j, a⟩ => indices (d.2 j) (w.2 j).1 a

def read (X : Data C H) (s : FieldsAt κ) : Ends × Keys H × Bind H :=
  let a := s.1 ∘ X.v
  let b := s.2.1 ∘ X.v
  let l := s.2.2 ∘ X.a
  ((a (.inl (Fin.last _)), b (.inl 0), l (.inl none)),
    ((fun k => l (.inl (some k))), fun j => (l (.inr ⟨j, .inl 0⟩), l (.inr ⟨j, .inl 1⟩))),
    (((fun i => a (.inl i.castSucc)), fun i => b (.inl i.succ)),
      ((fun i => a (.inr (.inl i))), fun i => b (.inr (.inl i)))),
    fun j => extractCell (fun i => a (.inr (.inr ⟨j, i⟩))) (fun i => b (.inr (.inr ⟨j, i⟩)))
      (fun k => l (.inr ⟨j, k⟩)))

namespace Valid

variable (h : Valid X gr)
include h

noncomputable def fields (t : Ends) (d : Keys H) (w : Bind H) : FieldsAt κ :=
  (alpha t.1 w ∘ h.sites.symm, beta t.2.1 w ∘ h.sites.symm, lor t.2.2 d w ∘ h.ports.symm)

theorem fα (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).1 (X.v s) = alpha t.1 w s := by
  simp only [fields, h.pre_v, Function.comp_apply]

theorem fβ (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).2.1 (X.v s) = beta t.2.1 w s := by
  simp only [fields, h.pre_v, Function.comp_apply]

theorem fL (t : Ends) (d : Keys H) (w : Bind H) (s : Port H) :
    (h.fields t d w).2.2 (X.a s) = lor t.2.2 d w s := by
  simp only [fields, h.pre_a, Function.comp_apply]

noncomputable def fieldEquiv : (Ends × Keys H × Bind H) ≃ FieldsAt κ where
  toFun t := h.fields t.1 t.2.1 t.2.2
  invFun := read X
  left_inv t := by
    simp only [read, extractCell, Function.comp_apply, h.fα, h.fβ, h.fL, alpha, beta, lor,
      Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ]
    rfl
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      obtain ⟨s, rfl⟩ := h.fermions.2 u
      rw [h.fα]
      rcases s with j | j | ⟨i, j⟩
      · cases j using Fin.lastCases <;> simp only [alpha, Fin.snoc_last, Fin.snoc_castSucc] <;> rfl
      · rfl
      · rfl
    · funext u
      obtain ⟨s, rfl⟩ := h.fermions.2 u
      rw [h.fβ]
      rcases s with j | j | ⟨i, j⟩
      · cases j using Fin.cases <;> simp only [beta, Fin.cons_zero, Fin.cons_succ] <;> rfl
      · rfl
      · rfl
    · funext u
      obtain ⟨s, rfl⟩ := h.slots.2 u
      rw [h.fL]
      rcases s with (_ | j) | ⟨i, j | ⟨k, b⟩⟩
      · rfl
      · rfl
      · fin_cases j <;> rfl
      · cases b <;> rfl

theorem external_fields (a b : Wick.FermionVertex κ → Id) (l : Wick.PhotonSlot κ → Id)
    (i j μ : Id) :
    ((∀ i' t, C.1.1 (.inl i') = .inr t → a t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → b t = j) ∧
        (∀ j' u, C.1.2 (.inl j') = .inr u → l u = μ)) ↔
      (a (X.v (.inl (Fin.last _))), b (X.v (.inl 0)), l (X.a (.inl none))) = (i, j, μ) := by
  simp only [Fin.forall_fin_one, h.output, h.probe, h.input_iff, Sum.inr.injEq, forall_eq,
    forall_eq', Prod.mk.injEq]

open scoped Classical in
theorem constrain (i j μ : Id)
    (F : (Wick.FermionVertex κ → Id) → (Wick.FermionVertex κ → Id) →
      (Wick.PhotonSlot κ → Id) → ℂ) :
    (∑ α, ∑ β, ∑ l, (if (∀ i' t, C.1.1 (.inl i') = .inr t → α t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → β t = j) ∧
        (∀ j' a, C.1.2 (.inl j') = .inr a → l a = μ) then (1 : ℂ) else 0) * F α β l) =
      ∑ d, ∑ w, let s := h.fields (i, j, μ) d w; F s.1 s.2.1 s.2.2 := by
  let Y := fun t : FieldsAt κ =>
    if (t.1 (X.v (.inl (Fin.last _))), t.2.1 (X.v (.inl 0)), t.2.2 (X.a (.inl none))) = (i, j, μ)
    then F t.1 t.2.1 t.2.2 else 0
  calc
    _ = ∑ t, Y t := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Y, h.external_fields, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [← h.fieldEquiv.sum_comp, Fintype.sum_prod_type]
      have he (t : Ends) (d : Keys H) (w : Bind H) :
          Y (h.fieldEquiv (t, d, w)) =
          if t = (i, j, μ) then
            let s := h.fields (i, j, μ) d w
            F s.1 s.2.1 s.2.2
          else 0 := by
        change Y (h.fields t d w) = _
        simp only [Y, h.fα, h.fβ, h.fL]
        have ht : (alpha t.1 w (.inl (Fin.last _)), beta t.2.1 w (.inl 0),
            lor t.2.2 d w (.inl none)) = t := by
          simp only [alpha, beta, lor, Fin.snoc_last, Fin.cons_zero]
          rfl
        rw [ht]
        split <;> simp_all only
      conv_lhs => arg 2; ext; rw [Fintype.sum_prod_type]
      simp only [he, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]

end Valid

/-! ### The vertex factors -/

theorem at_site {b : ℕ} (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (v : Wick.FermionVertex κ) (a : Option (Fin b) → Wick.PhotonSlot κ) (u : Rule b)
    (hr : SiteRule v a u) (hg : on gr v.1 = 0) :
    localVertex P D C gr φ p' p k s v.1 =
    openNode P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C (fun _ => p) k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertex, hg, v.2, ↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk, hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_eq_of_gauge hv (by rw [hv, hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk, openNode, Function.comp_apply, he]
    rfl
  | current b =>
    obtain ⟨hk, hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv, hk]; rfl)
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk, openNode, Function.comp_apply, he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr, openNode]
    rfl

noncomputable def incoming (H : Host) (p' p : Momentum) (ℓ : Fin H.l → Momentum) :
    Fin (H.m + 1) → Momentum :=
  Fin.cons p (fun j => realize p' p ℓ (H.electron j))

noncomputable def atOpen (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (x : Spin H) (i : Fin (H.m + 1)) :=
  openNode P D (.inl 0) (fun a => a.elim t.2.2 d.1) (incoming H p' p ℓ i)
    ((Fin.snoc x.1 t.1 : Fin (H.m + 1) → Id) i) ((Fin.cons t.2.1 x.2 : Fin (H.m + 1) → Id) i)
    (H.rule i)

noncomputable def atRing (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (μ : Id) (d : Keys H) (f : Fields) (x : RingSpin H)
    (i : Fin (H.c + 1)) :=
  openNode P D f (fun a => a.elim μ d.1) (realize p' p ℓ (H.ring i)) (x.1 i) (x.2 i)
    (H.ringRule i)

def dock (i : Blank H) (j : Fin 2) : Port H := .inr ⟨i.1, .inl j⟩

def socketFlow (i : Blank H) (j : Fin 2) :=
  ∑ r : PLine H, ((if stop r = dock i j then pG r else 0) -
                 (if start r = dock i j then pG r else 0))

/-- The momentum that enters the two ports of a photon counterterm is `-k` and `k`, where `k` is the
momentum of the insertion. -/
def Wired (H : Host) :=
  ∀ (i : Blank H) (j : Fin 2) k, socketFlow i j k =
      (if j = 0 then -H.feed i.1 else H.feed i.1) k

theorem sockets (i : Blank H) :
    (pick i 0 = dock i 0 ∧ pick i 1 = dock i 1) ∨
    (pick i 0 = dock i 1 ∧ pick i 1 = dock i 0) := by
  unfold pick dock
  rcases Marked.orient _ i.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left; rw [h₁, h₂]; exact ⟨rfl, rfl⟩
  right; rw [h₁, h₂]; exact ⟨rfl, rfl⟩

def colors (x : Paint H) (i : Fin H.r) : Colors (H.A i) := fun j => x (some ⟨i, j⟩)

noncomputable def spine (P : Params) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (x : Spin H) :=
  ∏ i, (1 / I) * electronPropagator P.m P.ε (realize p' p ℓ (H.electron i)) (x.2 i) (x.1 i)

noncomputable def ringSpine (P : Params) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (f : Fields) (x : RingSpin H) :=
  ∏ i, (1 / I) * electronPropagator ((flavors P).mass f) P.ε (realize p' p ℓ (H.ring i))
    (x.2 i) (x.1 (i + 1))

def atTip {b r : ℕ} (d : (Fin b → Id) × (Fin r → Duo)) : Tip b r → Id
  | .inl i => d.1 i
  | .inr (i, j) => ![(d.2 i).1, (d.2 i).2] j

noncomputable def links (P : Params) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (d : Keys H) :=
  ∏ i, light P (realize p' p ℓ (H.light i)) (atTip d (H.start i)) (atTip d (H.stop i))

/-- The open line, with the external spinor indices `t.1`, `t.2.1` and the index `t.2.2` of the
external photon. -/
noncomputable def openChain (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) :=
  ∑ y : Spin H, (∏ j, atOpen P D H p' p ℓ t d y j) * spine P H p' p ℓ y

/-- The spinor trace of the closed loop of the host for the flavour `f`. -/
noncomputable def ringTrace (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (μ : Id) (d : Keys H) (f : Fields) :=
  ∑ y : RingSpin H, (∏ j, atRing P D H p' p ℓ μ d f y j) * ringSpine P H p' p ℓ f y

/-- The closed loop of the host: the sign `-1` and the sum over the flavours. -/
noncomputable def ringLoop (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (μ : Id) (d : Keys H) :=
  -∑ f : Fields, ((flavors P).coeff f : ℂ) * ringTrace P D H p' p ℓ μ d f

/-- The integrand of the graph of a host. -/
noncomputable def raw (P : Params) (D : Ct) (H : Host) (p' p : Momentum) (t : Ends)
    (ℓ : Fin H.l → Momentum) :=
  ∑ d, norm H.s * (openChain P D H p' p ℓ t d * ringLoop P D H p' p ℓ t.2.2 d *
      links P H p' p ℓ d) *
    ∏ i, I * inner P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i)

namespace Valid

variable (h : Valid X gr)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem kinetic (j : ELine H) :
    psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (head j)) = realize p' p ℓ (pF j) := by
  rw [← h.heads, psiMomentum₂_of_isRight (X.e j).2]
  exact h.mom_e p' p ℓ j

theorem open_mom (i : Fin (H.m + 1)) :
    psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inl i)) = incoming H p' p ℓ i := by
  cases i using Fin.cases with
  | zero => rw [psiMomentum₂_of_inl h.input, incoming, Fin.cons_zero]
  | succ j =>
    rw [incoming, Fin.cons_succ]
    exact h.kinetic p' p ℓ (.inl j)

theorem outer_fields : (h.fields t d w).2.2 ∘ (X.a ∘ Sum.inl) = fun a => a.elim t.2.2 d.1 :=
  funext fun s => h.fL t d w (.inl s)

theorem open_factor (i : Fin (H.m + 1)) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.v (.inl i)).1 = atOpen P D H p' p ℓ t d w.1.1 i := by
  rw [at_site P D _ _ _ _ _ _ _ _ (h.basic i) (h.level0 _), h.flav_at, h.fα, h.fβ, h.open_mom,
    h.outer_fields]
  rfl

theorem ring_factor (i : Fin (H.c + 1)) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.v (.inr (.inl i))).1 = atRing P D H p' p ℓ t.2.2 d (x none) w.1.2 i := by
  rw [at_site P D _ _ _ _ _ _ _ _ (h.basicRing i) (h.level0 _), h.flav_at, h.fα, h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inl i))) = _ from
      h.kinetic p' p ℓ (.inr (.inl i)), h.outer_fields]
  rfl

theorem inner_factor (i : Fin H.r) (j : Fin (H.A i).r) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr (.inr ⟨i, j⟩))).1 =
      node P D (colors x i ((H.A i).cycle j)) (indices (d.2 i) (w.2 i).1)
        ((H.A i).electron (feed H p' p ℓ i) (pickLoop H ℓ i) j)
        ((w.2 i).2.1 j) ((w.2 i).2.2 j) ((H.A i).rule j) := by
  rw [Mixed.at_node P D _ _ _ _ _ _ _ _ (h.legs i j) (h.level0 _), h.flav_at, h.fα, h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inr ⟨i, j⟩))) =
      _ from h.kinetic p' p ℓ (.inr (.inr ⟨i, j⟩)), side_e]
  have hl : (h.fields t d w).2.2 ∘ X.side i = indices (d.2 i) (w.2 i).1 :=
    funext fun s => h.fL t d w (.inr ⟨i, s⟩)
  rw [hl]
  rfl

theorem momentum (hw : Wired H) (i : Blank H) (j : Fin 2) :
    photonMomentum₂ C (fun _ => p' - p) (h.mom p' p ℓ) (X.a (dock i j)) =
      if j = 0 then -feed H p' p ℓ i.1 else feed H p' p ℓ i.1 := by
  classical
  let a := X.a (dock i j)
  have he (r : PLine H) := h.links p' p ℓ r
    (fun b k => if b = a then k else 0) (fun b k => by split <;> simp)
  unfold a at he
  rw [photonMomentum₂, h.sum_g, Fin.sum_univ_one]
  have heq := congrArg (realize p' p ℓ) (funext (hw i j))
  have hn : (Sum.inl none : Port H) ≠ dock i j := by simp [dock]
  simp only [he, h.probe, Sum.inr.injEq, h.slots.1.eq_iff, hn, ↓reduceIte, zero_add, feed]
  simpa only [socketFlow, map_sum, map_sub, apply_ite, map_neg, map_zero] using heq

theorem ct_vertex (hw : Wired H) (i : Blank H) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.z i) = ctTerm P D (H.A i.1).grade (feed H p' p ℓ i.1) (d.2 i.1) := by
  let a := fun j => pc κ (X.z i) j (by rw [h.kind]; rfl)
  have hs (j) : a j = X.a (pick i j) := ps_ext (h.ct i j).1.symm (h.ct i j).2.symm
  simp only [localVertex, h.grade, vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind i)]
  change photonCtFactor _ (photonMomentum₂ C (fun _ => p' - p) (h.mom p' p ℓ) (a 0))
    ((h.fields t d w).2.2 (a 0)) ((h.fields t d w).2.2 (a 1)) = _
  have h0 : lor t.2.2 d w (dock i 0) = (d.2 i.1).1 := rfl
  have h1 : lor t.2.2 d w (dock i 1) = (d.2 i.1).2 := rfl
  rcases sockets i with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hs, hs, ha, hb, h.momentum p' p ℓ hw, h.fL, h.fL, h0, h1, ite_eq_left rfl,
      photonCtFactor_neg]
    rfl
  rw [hs, hs, ha, hb, h.momentum p' p ℓ hw, h.fL, h.fL, h1, h0, ite_eq_right one_ne_zero,
    photonCtFactor_comm]
  rfl

theorem vertex_product (hw : Wired H) :
    (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) =
      (∏ j, atOpen P D H p' p ℓ t d w.1.1 j) *
      (∏ j, atRing P D H p' p ℓ t.2.2 d (x none) w.1.2 j) *
      ∏ i, siteTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) (w.2 i) := by
  rw [h.splits, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma,
    Fintype.prod_sigma]
  simp only [h.ct_vertex P D x p' p ℓ t d w hw, h.open_factor, h.ring_factor, h.inner_factor,
    siteTerm, Finset.prod_mul_distrib]
  ring

theorem electron_product [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1 / I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      spine P H p' p ℓ w.1.1 * ringSpine P H p' p ℓ (x none) w.1.2 * ∏ i,
        spinTerm P (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (colors x i) (w.2 i) := by
  rw [h.prod_e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, mul_assoc]
  simp only [h.heads, h.tails, h.flav_at, h.fα, h.fβ, h.mom_e, side_e,
    head, tail, tint, alpha, beta, Fin.cons_succ, Fin.snoc_castSucc]
  rfl

theorem photon (j : PLine H) :
    light P (h.mom p' p ℓ (.inr (X.g j))) ((h.fields t d w).2.2 (X.g j).1)
      ((h.fields t d w).2.2 (X.g j).head) =
    light P (realize p' p ℓ (pG j)) (lor t.2.2 d w (start j)) (lor t.2.2 d w (stop j)) := by
  rw [h.mom_g, h.fromPort, h.toPort, h.fL, h.fL, src, dst]
  cases X.rev j
  · rfl
  · simp only [↓reduceIte, Mixed.light_neg]
    exact Mixed.light_comm ..

theorem photon_product [Fintype (PhotonLine C)] :
    (∏ g : PhotonLine C, (1 / I) * photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
      Ring.links P H p' p ℓ d *
      ∏ i, internalTerm P (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (w.2 i) := by
  change (∏ g : PhotonLine C, light P (h.mom p' p ℓ (.inr g))
    ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) = _
  rw [h.prod_g, Fintype.prod_sum_type, Fintype.prod_sigma]
  have e (a : Tip H.b H.r) : lor t.2.2 d w (outerPort a) = atTip d a := by
    rcases a with j | ⟨i, j⟩
    · rfl
    fin_cases j <;> rfl
  simp only [h.photon, start, stop, e, side_g]
  rfl

/-! ### The sum over the fields -/

open scoped Classical in
theorem amplitude (hw : Wired H) :
    Graded.contractionAmplitude P (flavors P) D C (h.flav x) gr (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    ∑ d, openChain P D H p' p ℓ t d * ringTrace P D H p' p ℓ t.2.2 d (x none) *
        Ring.links P H p' p ℓ d *
      ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) w := by
  rw [Graded.contractionAmplitude, h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  let u := fun y : Spin H × RingSpin H =>
    ((∏ j, atOpen P D H p' p ℓ t d y.1 j) * spine P H p' p ℓ y.1) *
      ((∏ j, atRing P D H p' p ℓ t.2.2 d (x none) y.2 j) * ringSpine P H p' p ℓ (x none) y.2) *
      Ring.links P H p' p ℓ d
  have hu : (∑ y, u y) = openChain P D H p' p ℓ t d *
      ringTrace P D H p' p ℓ t.2.2 d (x none) * Ring.links P H p' p ℓ d := by
    rw [openChain, ringTrace, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  rw [← hu]
  refine Eq.trans ?_ (Marked.independent u (fun i =>
    pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i)))
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) *
    (∏ e : FermionLine C, (1 / I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1 / I) * photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) = _
  rw [h.vertex_product P D x p' p ℓ t d w hw, h.electron_product, h.photon_product]
  simp only [pieceTerm, u, Finset.prod_mul_distrib]
  ring

end Valid

theorem by_flavor (g : Fields → ℂ) (G : (i : Fin H.r) → Colors (H.A i) → ℂ) :
    (∑ x : Paint H, g (x none) * ∏ i, G i (colors x i)) = (∑ f, g f) * ∏ i, ∑ f, G i f := by
  rw [← Marked.independent (B := fun i => Colors (H.A i)) g G]
  let e : Paint H ≃ Fields × ((i : Fin H.r) → Colors (H.A i)) :=
    { toFun := fun x => (x none, colors x)
      invFun := fun y a => a.elim y.1 fun j => y.2 j.1 j.2
      left_inv := fun x => by funext a; cases a <;> rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

namespace Valid

variable (h : Valid X gr)
include h

theorem signs : (fermionSign C : ℂ) = -∏ i, (-1 : ℂ) ^ (H.A i).n := by
  rw [h.sign]
  push_cast
  rfl

theorem normalization : norm H.l = norm H.s * ∏ i, norm (H.A i).d := by
  rw [h.count]
  unfold Mixed.norm
  push_cast
  rw [mul_add, pow_add, Finset.mul_sum, mul_inv, ← Finset.prod_pow_eq_pow_sum,
    Finset.prod_inv_distrib]

theorem integrand (hw : Wired H) (P : Params) (D : Ct) (p' p : Momentum)
    (t : Ends) (ℓ : Fin H.l → Momentum) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr H.l (fun _ => p) (fun _ => p' - p) (h.mom p' p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      raw P D H p' p t ℓ := by
  classical
  rw [routedIntegrand, Graded.regulatedAmplitude, h.sum_flav, h.signs]
  change _ * (norm H.l * _) = _
  simp only [h.normalization, h.amplitude P D _ p' p ℓ t hw, h.weights, raw, Marked.remove_I]
  conv_lhs => arg 2; arg 2; arg 2; ext; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let g := fun f : Fields => ((flavors P).coeff f : ℂ) * ringTrace P D H p' p ℓ t.2.2 d f
  let F := fun (i : Fin H.r) (f : Colors (H.A i)) =>
    weight P f * ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) f w
  have e : (∑ x : Paint H, (((flavors P).coeff (x none) : ℂ) * ∏ i, weight P (colors x i)) *
      (openChain P D H p' p ℓ t d * ringTrace P D H p' p ℓ t.2.2 d (x none) *
        Ring.links P H p' p ℓ d * ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i)
        (pickLoop H ℓ i) (d.2 i) (colors x i) w)) =
      openChain P D H p' p ℓ t d * Ring.links P H p' p ℓ d * ((∑ f, g f) * ∏ i, ∑ f, F i f) := by
    rw [← by_flavor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (∏ i, F i (colors x i)) = _ from Finset.prod_mul_distrib]
    ring
  simp only [← show ∀ (x : Paint H) (i : Fin H.r), colors x i = fun j => x (some ⟨i, j⟩) from
    fun _ _ => rfl, e]
  simp only [ringLoop, g, F, Finset.prod_mul_distrib]
  ring

/-- The signed value of the graph of a host is the energy-first integral of `raw`. -/
theorem value (hw : Wired H) (ha : Conserved X) (hi : Invertible X) (P : Params) (D : Ct)
    (p' p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (raw P D H p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.loops (h.mom p' p)
    (h.conserved p' p · ha) (matrix X) hi.unit (offset X p' p) (h.map p' p),
    Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrand hw P D p' p t))

end Valid

end QED.FourLoop.Ring

end
