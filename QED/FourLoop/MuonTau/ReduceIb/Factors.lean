module

public import QED.FourLoop.MuonTau.ReduceIb.Routing

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open QED.Graded QED.OrderNine Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real QED.TwoLoop.Enumeration

namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable (Φ : Lepton.Flavors F)

noncomputable def localVertexWith (P : Params) (D : Counterterms F) (C : Contraction 1 1 κ) (gr : Graded.Grading κ)
    (φ : Graded.Flavoring F κ) (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (i : Fin N) : ℂ :=
  let lv := on gr i
  let f := if h : κ i = .photonCt then Φ.openLine else φ ⟨i,h⟩
  let c := P.e ^ (2*(lv+1))
  Wick.vertexFactor P.e (c * D.d₁ f lv) (c * D.d₂ f lv) (c * D.dm f lv)
    (c * D.d₃ lv) (Φ.mass f) s.1 s.2.1 s.2.2
    (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p'-p) k) i

noncomputable def nodeWith (P : Params) (D : Counterterms F) (f : F) (l : A.Photon → Id)
    (k : Momentum) (i j : Id) : A.Rule → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => -I * fermionCtMatrix (P.e^2 * D.d₂ f 0) (P.e^2 * D.dm f 0)
      (Φ.mass f) k i j

noncomputable def ctTermWith (P : Params) (D : Counterterms F) (g : ℕ) (k : Momentum) (a : Duo) :=
  photonCtFactor (P.e^(2*(g+1))*D.d₃ g) k a.1 a.2

noncomputable def siteTermWith (P : Params) (D : Counterterms F) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) (f : LoopColors F A) (s : Cell A) :=
  (∏ i, nodeWith Φ P D (f (A.cycle i)) (indices a s.1) (A.electron k q i)
    (s.2.1 i) (s.2.2 i) (A.rule i)) * ∏ _ : Fin A.c, ctTermWith P D A.grade k a

noncomputable def spinTermWith (P : Params) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (f : LoopColors F A) (s : Cell A) :=
  ∏ i, (1/I) * electronPropagator (Φ.mass (f (A.cycle i))) P.ε
    (A.electron k q i) (s.2.2 i) (s.2.1 (A.next i))

noncomputable def pieceTermWith (P : Params) (D : Counterterms F) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) (f : LoopColors F A) (s : Cell A) :=
  siteTermWith Φ P D A k q a f s * spinTermWith Φ P A k q f s * internalTerm P A k q s

noncomputable def innerWith (P : Params) (D : Counterterms F) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) :=
  (-1:ℂ)^A.n * (1/I) * norm A.d *
    ∑ f, weightWith Φ f * ∑ s, pieceTermWith Φ P D A k q a f s

noncomputable def rawWith (P : Params) (D : Counterterms F) (A B : Piece) (p' p : Momentum) (t : Ends)
    (ℓ : Fin (L A B) → Momentum) :=
  ∑ d, outer P p' p (ℓ 0) t d *
    innerWith Φ P D A (ℓ 0) (qa ℓ) d.2.1 * innerWith Φ P D B (ℓ 0) (qb ℓ) d.2.2

omit [Fintype F] [DecidableEq F] in
theorem at_nodeWith (P : Params) (D : Counterterms F) (φ : Graded.Flavoring F κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ) (u : A.Rule)
    (hr : Match v a u) (hg : on gr v.1 = 0) :
    localVertexWith Φ P D C gr φ p' p k s v.1 =
    nodeWith Φ P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C (fun _ => p) k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertexWith,hg,v.2,↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk];decide) :=
      ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk,nodeWith,Function.comp_apply,he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv,hk];rfl)
    have he : a b = pg κ v.1 (by rw [hk];decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk,nodeWith,Function.comp_apply,he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr,nodeWith]
    rfl

namespace Valid
variable (h : Valid X gr)
include h

omit [Fintype F] [DecidableEq F] in
theorem open_factorWith (P : Params) (D : Counterterms F) (x : LoopPaint F A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B) (i : Fin 3) :
    localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.v (.inl i)).1 =
      I*P.e * gamma (lor t.2.2 d w (.inl i)) (alpha t.1 w (.inl i)) (beta t.2.1 w (.inl i)) := by
  obtain ⟨hk,hv⟩ := h.basic i
  have he : X.a (.inl i) = pg κ (X.v (.inl i)).1 (by rw [hk];decide) :=
    ps_eq_of_gauge hv (by rw [hv,hk])
  simp only [localVertexWith,vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk]
  rw [← h.fα t d w,← h.fβ t d w,← h.fL t d w,he]
  rfl
omit [Fintype F] [DecidableEq F] in
theorem ct_vertexWith (P : Params) (D : Counterterms F) (x : LoopPaint F A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B) (i : Blank A B) :
    localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.z i) = ctTermWith P D (level i) (ℓ 0) (duo d i) := by
  let a := fun j => pc κ (X.z i) j (by rw [h.kind];rfl)
  have hs (j) : a j = X.a (pickSlot A B i j) :=
    ps_ext (h.ct i j).1.symm (h.ct i j).2.symm
  simp only [localVertexWith,h.grade,vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind i)]
  change photonCtFactor _ (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (a 0))
    ((h.fields t d w).2.2 (a 0)) ((h.fields t d w).2.2 (a 1)) = _
  obtain ⟨h0,h1⟩ := lor_dock t d w i
  rcases sockets i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [hs,hs,ha,hb,h.momentum,h.fL,h.fL,h0,h1,ite_eq_left rfl,photonCtFactor_neg]
    rfl
  rw [hs,hs,ha,hb,h.momentum,h.fL,h.fL,h1,h0,ite_eq_right one_ne_zero,photonCtFactor_comm]
  rfl

open Spectral.Path (Vopen Fopen op op_sum)
variable (P : Params) (D : Counterterms F) (x : LoopPaint F A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B)

omit [Fintype F] [DecidableEq F] in
theorem siteA_factorWith (i : Fin A.r) :
    localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr (.inl i))).1 =
      nodeWith Φ P D (x (.inl (A.cycle i))) (indices d.2.1 w.2.1.1)
        (A.electron (ℓ 0) (qa ℓ) i) (w.2.1.2.1 i) (w.2.1.2.2 i) (A.rule i) := by
  rw [at_nodeWith Φ P D _ _ _ _ _ _ _ _ (h.legA i) (h.level0 _),h.flavWith_at Φ,tintWith,h.fα,h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inl i))) =
      A.electron (ℓ 0) (qa ℓ) i from h.kinetic p' p ℓ (.inr (.inl i))]
  have hl : (h.fields t d w).2.2 ∘ (X.a ∘ pA) = indices d.2.1 w.2.1.1 :=
    funext fun s => h.fL t d w (pA s)
  rw [hl]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem siteB_factorWith (i : Fin B.r) :
    localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr (.inr i))).1 =
      nodeWith Φ P D (x (.inr (B.cycle i))) (indices d.2.2 w.2.2.1)
        (B.electron (ℓ 0) (qb ℓ) i) (w.2.2.2.1 i) (w.2.2.2.2 i) (B.rule i) := by
  rw [at_nodeWith Φ P D _ _ _ _ _ _ _ _ (h.legB i) (h.level0 _),h.flavWith_at Φ,tintWith,h.fα,h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inr i))) =
      B.electron (ℓ 0) (qb ℓ) i from h.kinetic p' p ℓ (.inr (.inr i))]
  have hl : (h.fields t d w).2.2 ∘ (X.a ∘ pB) = indices d.2.2 w.2.2.1 :=
    funext fun s => h.fL t d w (pB s)
  rw [hl]
  rfl


omit [Fintype F] [DecidableEq F] in
theorem vertex_productWith :
    (∏ i, localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) i) =
      Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 *
      siteTermWith Φ P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) w.2.1 *
      siteTermWith Φ P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) w.2.2 := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_three]
  simp only [h.ct_vertexWith Φ,h.open_factorWith Φ,h.siteA_factorWith Φ,h.siteB_factorWith Φ,siteTermWith,Function.comp_apply,
    duo,level,Sum.elim_inl,Sum.elim_inr]
  have he :
      I * P.e * gamma (lor t.2.2 d w (.inl 0)) (alpha t.1 w (.inl 0)) (beta t.2.1 w (.inl 0)) *
      (I * P.e * gamma (lor t.2.2 d w (.inl 1)) (alpha t.1 w (.inl 1)) (beta t.2.1 w (.inl 1))) *
      (I * P.e * gamma (lor t.2.2 d w (.inl 2)) (alpha t.1 w (.inl 2)) (beta t.2.1 w (.inl 2))) =
      Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 := rfl
  rw [he]
  ring

omit [Fintype F] [DecidableEq F] in
theorem electron_productWith (hm : Φ.mass Φ.openLine = P.m) [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator (Φ.mass (h.flavWith Φ x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      Fopen P p' p (-(ℓ 0)) w.1 * (spinTermWith Φ P A (ℓ 0) (qa ℓ) (x ∘ Sum.inl) w.2.1 *
        spinTermWith Φ P B (ℓ 0) (qb ℓ) (x ∘ Sum.inr) w.2.2) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp only [h.heads,h.tails,h.flavWith_at Φ,tintWith,h.fα,h.fβ,h.mom_e,Fopen,sub_neg_eq_add,head,hm]
  rfl

open scoped Classical in
omit [Fintype F] [DecidableEq F] in
theorem pointWith (hm : Φ.mass Φ.openLine = P.m) :
    (∏ i, localVertexWith Φ P D C gr (h.flavWith Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) i) *
    (∏ e : FermionLine C, (1/I) * electronPropagator (Φ.mass (h.flavWith Φ x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
    Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 * Fopen P p' p (-(ℓ 0)) w.1 *
      Mixed.links P (ℓ 0) d *
      pieceTermWith Φ P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) w.2.1 *
      pieceTermWith Φ P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) w.2.2 := by
  rw [h.vertex_productWith Φ,h.electron_productWith Φ _ _ _ _ _ _ _ _ hm,h.photon_product]
  unfold pieceTermWith
  ring

omit [Fintype F] [DecidableEq F] in
theorem amplitudeWith (hm : Φ.mass Φ.openLine = P.m) :
    Graded.contractionAmplitude P Φ D C (h.flavWith Φ x) gr (fun _ => p) (fun _ => p'-p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    ∑ d : Keys, op P p' p (-(ℓ 0)) t.2.2 t.1 t.2.1 d.1.1 d.1.2 * Mixed.links P (ℓ 0) d *
      (∑ r, pieceTermWith Φ P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) r) *
      (∑ s, pieceTermWith Φ P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) s) := by
  classical
  rw [Graded.contractionAmplitude,h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← op_sum,Fintype.sum_prod_type]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ =>
    h.pointWith Φ P D x p' p ℓ t d (y,r,s) hm
end Valid

end QED.ChainPilot.Mixed

end
