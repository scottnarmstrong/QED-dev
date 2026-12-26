/-
Released under Apache 2.0. Ported from the marked-line files of SetTwo by port.py.
-/
module

public import QED.FourLoop.Shares.LineLabels

/-!
# The value of a self-energy graph is the marked host integral
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares.Line
open QED.ChainPilot
open QED.ChainPilot.Marked hiding Data Valid balance Conserved
  matrix offset Invertible
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
variable {H : Host}
variable {X : Data C H} {gr : Graded.Grading κ}
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real
open Mixed (realize ctTerm node siteTerm spinTerm light internalTerm pieceTerm norm inner)
open QED.TwoLoop QED.ChainProof.SetANest
open Mixed (weight)
open QED.TwoLoop.Routing

/-- The factor of one vertex of a self-energy graph. -/
noncomputable def localVertex (P : Params) (D : Ct) (C : Contraction 1 0 κ) (gr : Graded.Grading κ)
    (φ : Graded.Flavoring Fields κ) (p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (i : Fin N) : ℂ :=
  let lv := on gr i
  let f := if h : κ i = .photonCt then (flavors P).openLine else φ ⟨i,h⟩
  let c := P.e ^ (2*(lv+1))
  Wick.vertexFactor P.e (c * D.d₁ f lv) (c * D.d₂ f lv) (c * D.dm f lv)
    (c * D.d₃ lv) ((flavors P).mass f) s.1 s.2.1 s.2.2
    (psiMomentum₂ C ![p] k) (photonMomentum₂ C ![] k) i

theorem node_congr {b : ℕ} {P : Params} {D : Ct} {f : Fields} {l l' : Option (Fin b) → Id}
    {k : Momentum} {i j : Id} {u : Rule b} (hu : u ≠ .gauge none ∧ u ≠ .current none)
    (hl : ∀ a, l (some a) = l' (some a)) : openNode P D f l k i j u =
      openNode P D f l' k i j u := by
  rcases u with (_|a)|(_|a)|_
  · exact absurd rfl hu.1
  · simp only [openNode,hl]
  · exact absurd rfl hu.2
  · simp only [openNode,hl]
  · rfl

theorem at_open (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (v : Wick.FermionVertex κ) (a : Option (Fin H.b) → Wick.PhotonSlot κ) (u : Rule H.b)
    (hr : OpenRule (H:=H) v a u) (hg : on gr v.1 = 0) :
    localVertex P D C gr φ p k s v.1 =
    openNode P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C ![p] k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertex,hg,v.2,↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk];decide) :=
      ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk,openNode,Function.comp_apply,he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv,hk];rfl)
    have he : a b = pg κ v.1 (by rw [hk];decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk,openNode,Function.comp_apply,he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr,openNode]
    rfl

theorem at_node (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    {A : Piece} (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ) (u : A.Rule)
    (hr : Match v a u) (hg : on gr v.1 = 0) :
    localVertex P D C gr φ p k s v.1 =
    node P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C ![p] k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertex,hg,v.2,↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk];decide) :=
      ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk,node,Function.comp_apply,he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv,hk];rfl)
    have he : a b = pg κ v.1 (by rw [hk];decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk,node,Function.comp_apply,he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr,node]
    rfl

theorem start_live (r : PLine H) : ∃ u, live u = start r := by
  rcases r with i|⟨i,j⟩
  · rcases he : H.start i with k|⟨k,m⟩
    · exact ⟨.inl k,by simp only [start,he,outerPort,live]⟩
    · exact ⟨.inr ⟨k,.inl m⟩,by simp only [start,he,outerPort,live]⟩
  · exact ⟨.inr ⟨i,.inr (j,false)⟩,rfl⟩

theorem stop_live (r : PLine H) : ∃ u, live u = stop r := by
  rcases r with i|⟨i,j⟩
  · rcases he : H.stop i with k|⟨k,m⟩
    · exact ⟨.inl k,by simp only [stop,he,outerPort,live]⟩
    · exact ⟨.inr ⟨k,.inl m⟩,by simp only [stop,he,outerPort,live]⟩
  · exact ⟨.inr ⟨i,.inr (j,true)⟩,rfl⟩

namespace Valid
variable (h : Valid X gr)
include h
theorem port_iff {a b : Port H} (ha : ∃ u, live u = a) (hb : ∃ u, live u = b) :
    X.a a = X.a b ↔ a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨fun e => congrArg live (h.slots.1 e),fun e => e ▸ rfl⟩

theorem start_iff (r : PLine H) (i : Blank H) (j : Fin 2) :
    X.a (start r) = X.a (dock i j) ↔ start r = dock i j :=
  h.port_iff (start_live r) ⟨.inr ⟨i.1,.inl j⟩,rfl⟩

theorem stop_iff (r : PLine H) (i : Blank H) (j : Fin 2) :
    X.a (stop r) = X.a (dock i j) ↔ stop r = dock i j :=
  h.port_iff (stop_live r) ⟨.inr ⟨i.1,.inl j⟩,rfl⟩

theorem fport (t : Ends) (d : Keys H) (w : Bind H) {a : Port H} (ha : ∃ u, live u = a) :
    (h.fields t d w).2.2 (X.a a) = lor t.2.2 d w a := by
  obtain ⟨u,rfl⟩ := ha
  exact h.fL t d w u

theorem fdock (t : Ends) (d : Keys H) (w : Bind H) (i : Blank H) (j : Fin 2) :
    (h.fields t d w).2.2 (X.a (dock i j)) = lor t.2.2 d w (dock i j) :=
  h.fport t d w ⟨.inr ⟨i.1,.inl j⟩,rfl⟩

theorem fsrc (t : Ends) (d : Keys H) (w : Bind H) (r : PLine H) (b : Bool) :
    (h.fields t d w).2.2 (X.a (src r b)) = lor t.2.2 d w (src r b) :=
  h.fport t d w (by cases b <;> [exact start_live r; exact stop_live r])

theorem fdst (t : Ends) (d : Keys H) (w : Bind H) (r : PLine H) (b : Bool) :
    (h.fields t d w).2.2 (X.a (dst r b)) = lor t.2.2 d w (dst r b) :=
  h.fport t d w (by cases b <;> [exact stop_live r; exact start_live r])

theorem momentum (hw : Wired H) (p : Momentum) (ℓ : Fin H.l → Momentum) (i : Blank H) (j : Fin 2) :
    photonMomentum₂ C ![] (h.mom p p ℓ) (X.a (dock i j)) =
      if j = 0 then -feed H p p ℓ i.1 else feed H p p ℓ i.1 := by
  classical
  let a := X.a (dock i j)
  have he (r : PLine H) := h.links p p ℓ r
    (fun b k => if b = a then k else 0) (fun b k => by split <;> simp)
  unfold a at he
  rw [photonMomentum₂,h.sum_g]
  have heq := congrArg (realize p p ℓ) (funext (hw i j))
  simp only [he,Finset.univ_eq_empty,Finset.sum_empty,h.stop_iff,h.start_iff,zero_add,feed]
  simpa only [socketFlow,map_sum,map_sub,apply_ite,map_neg,map_zero] using heq

theorem ct_vertex (hw : Wired H) (P : Params) (D : Ct) (x : Paint H) (p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H) (i : Blank H) :
    localVertex P D C gr (h.flav x) p (h.mom p p ℓ) (h.fields t d w)
      (X.z i) = ctTerm P D (H.A i.1).grade (feed H p p ℓ i.1) (d.2 i.1) := by
  let a := fun j => pc κ (X.z i) j (by rw [h.kind];rfl)
  have hs (j) : a j = X.a (pick i j) :=
    ps_ext (h.ct i j).1.symm (h.ct i j).2.symm
  simp only [localVertex,h.grade,vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind i)]
  change photonCtFactor _ (photonMomentum₂ C ![] (h.mom p p ℓ) (a 0))
    ((h.fields t d w).2.2 (a 0)) ((h.fields t d w).2.2 (a 1)) = _
  obtain ⟨h0,h1⟩ := lor_dock t d w i
  rcases sockets i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [hs,hs,ha,hb,h.momentum hw,h.fdock,h.fdock,h0,h1,ite_eq_left rfl,photonCtFactor_neg]
    rfl
  rw [hs,hs,ha,hb,h.momentum hw,h.fdock,h.fdock,h1,h0,ite_eq_right one_ne_zero,photonCtFactor_comm]
  rfl

variable (P : Params) (D : Ct) (x : Paint H) (p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem kinetic (j : ELine H) :
    psiMomentum₂ C ![p] (h.mom p p ℓ) (X.v (head j)) = realize p p ℓ (pF j) := by
  rw [← h.heads,psiMomentum₂_of_isRight (X.e j).2]
  exact h.mom_e p p ℓ j

theorem open_mom (i : Fin (H.m+1)) :
    psiMomentum₂ C ![p] (h.mom p p ℓ) (X.v (.inl i)) = incoming H p p ℓ i := by
  cases i using Fin.cases with
  | zero =>
    rw [psiMomentum₂_of_inl h.input,incoming,Fin.cons_zero]
    rfl
  | succ j =>
    rw [incoming,Fin.cons_succ]
    exact h.kinetic p ℓ (.inl j)

theorem open_factor (i : Fin (H.m+1)) :
    localVertex P D C gr (h.flav x) p (h.mom p p ℓ) (h.fields t d w)
      (X.v (.inl i)).1 = atOpen P D H p p ℓ t d w.1 i := by
  rw [at_open P D _ _ _ _ _ _ _ (h.basic i) (h.level0 _),h.flav_at,h.fα,h.fβ,h.open_mom,
    node_congr (l':=fun a => a.elim t.2.2 d.1) (h.silent i) fun k => h.fA t d w k]
  rfl

theorem inner_factor (i : Fin H.r) (j : Fin (H.A i).r) :
    localVertex P D C gr (h.flav x) p (h.mom p p ℓ) (h.fields t d w)
        (X.v (.inr ⟨i,j⟩)).1 =
      node P D (x ⟨i,(H.A i).cycle j⟩) (indices (d.2 i) (w.2 i).1)
        ((H.A i).electron (feed H p p ℓ i) (pickLoop H ℓ i) j)
        ((w.2 i).2.1 j) ((w.2 i).2.2 j) ((H.A i).rule j) := by
  rw [at_node P D _ _ _ _ _ _ _ (h.legs i j) (h.level0 _),h.flav_at,h.fα,h.fβ,
    show psiMomentum₂ C ![p] (h.mom p p ℓ) (X.v (.inr ⟨i,j⟩)) =
      _ from h.kinetic p ℓ (.inr ⟨i,j⟩),side_e]
  have hl : (h.fields t d w).2.2 ∘ X.side i = indices (d.2 i) (w.2 i).1 :=
    funext fun s => h.fB t d w ⟨i,s⟩
  rw [hl]
  rfl

theorem vertex_product (hw : Wired H) :
    (∏ i, localVertex P D C gr (h.flav x) p (h.mom p p ℓ) (h.fields t d w) i) =
      (∏ j, atOpen P D H p p ℓ t d w.1 j) *
      ∏ i, siteTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) (w.2 i) := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sigma,mul_assoc]
  simp only [h.ct_vertex hw,h.open_factor,h.inner_factor,siteTerm,colors,Finset.prod_mul_distrib]

theorem electron_product [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      spine P H p p ℓ w.1 * ∏ i,
        spinTerm P (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i) (colors x i) (w.2 i) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [h.heads,h.tails,h.flav_at,h.fα,h.fβ,h.mom_e,side_e,
    head,tail,tint,alpha,Marked.beta,Fin.cons_succ,Fin.snoc_castSucc]
  rfl

theorem photon (j : PLine H) :
    light P (h.mom p p ℓ (.inr (X.g j))) ((h.fields t d w).2.2 (X.g j).1)
      ((h.fields t d w).2.2 (X.g j).head) =
    light P (realize p p ℓ (pG j)) (lor t.2.2 d w (start j)) (lor t.2.2 d w (stop j)) := by
  rw [h.mom_g,h.fromPort,h.toPort,h.fsrc,h.fdst,src,dst]
  cases X.rev j
  · rfl
  · simp only [↓reduceIte,Mixed.light_neg]
    exact Mixed.light_comm ..

theorem photon_product [Fintype (PhotonLine C)] :
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
      Marked.links P H p p ℓ d *
      ∏ i, internalTerm P (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i) (w.2 i) := by
  change (∏ g : PhotonLine C, light P (h.mom p p ℓ (.inr g))
    ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) = _
  rw [h.prod_g,Fintype.prod_sum_type,Fintype.prod_sigma]
  have e (a : Tip H.b H.r) : lor t.2.2 d w (outerPort a) = atTip d a := by
    rcases a with j|⟨i,j⟩
    · rfl
    fin_cases j <;> rfl
  simp only [h.photon,start,stop,e,side_g]
  rfl

theorem point (hw : Wired H) :
    (∏ i, localVertex P D C gr (h.flav x) p (h.mom p p ℓ) (h.fields t d w) i) *
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
    spinPath P D H p p ℓ t d w.1 * ∏ i, pieceTerm P D (H.A i)
      (feed H p p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i) (w.2 i) := by
  rw [h.vertex_product P D x p ℓ t d w hw,h.electron_product,h.photon_product]
  simp only [pieceTerm,spinPath,Finset.prod_mul_distrib]
  ring

theorem amplitude (hw : Wired H) :
    Graded.contractionAmplitude P (flavors P) D C (h.flav x) gr ![p] ![]
      (h.mom p p ℓ) (fun _ => t.1) (fun _ => t.2.1) ![] =
    ∑ d, onHost P D H p p ℓ t d *
      ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) w := by
  classical
  rw [Graded.contractionAmplitude,h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (independent (spinPath P D H p p ℓ t d) (fun i =>
    pieceTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i)))
  exact Finset.sum_congr rfl fun w _ => h.point P D x p ℓ t d w hw

theorem signs : (fermionSign C : ℂ) = ∏ i, (-1:ℂ)^(H.A i).n := by
  rw [h.sign]
  push_cast
  rfl

theorem normalization : Mixed.norm H.l = Mixed.norm H.s * ∏ i, Mixed.norm (H.A i).d := by
  rw [h.count]
  unfold Mixed.norm
  push_cast
  rw [mul_add,pow_add,Finset.mul_sum,mul_inv,← Finset.prod_pow_eq_pow_sum,Finset.prod_inv_distrib]

theorem integrand (hw : Wired H) (P : Params) (D : Ct) (p : Momentum)
    (t : Ends) (ℓ : Fin H.l → Momentum) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr H.l ![p] ![] (h.mom p p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) ![] =
      raw P D H p p t ℓ := by
  classical
  rw [routedIntegrand,Graded.regulatedAmplitude,h.sum_flav,h.signs]
  change _ * (Mixed.norm H.l * _) = _
  simp only [h.normalization,h.amplitude P D _ p ℓ t hw,h.weights,raw,remove_I]
  conv_lhs => arg 2;arg 2;arg 2;ext;rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let F := fun (i : Fin H.r) (f : Colors (H.A i)) =>
    weight P f * ∑ w, pieceTerm P D (H.A i) (feed H p p ℓ i) (pickLoop H ℓ i) (d.2 i) f w
  have e : (∑ x : Paint H, (∏ i, weight P (colors x i)) *
      (onHost P D H p p ℓ t d * ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p p ℓ i)
        (pickLoop H ℓ i) (d.2 i) (colors x i) w)) =
      onHost P D H p p ℓ t d * ∏ i, ∑ f, F i f := by
    rw [← by_flavor,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (∏ i, F i (colors x i)) = _ from Finset.prod_mul_distrib]
    ring
  simp only [← show ∀ (x : Paint H) (i : Fin H.r), colors x i = fun j => x ⟨i,j⟩ from
    fun _ _ => rfl,e]
  simp only [F,Finset.prod_mul_distrib]
  ring

theorem value (hw : Wired H) (ha : Conserved X) (hi : Invertible X) (P : Params) (D : Ct)
    (p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![] =
      jointEnergyFirstIntegral H.l (raw P D H p p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.loops (h.mom p p)
    (h.conserved ha p) (matrix X) hi.unit (offset X p p) (h.map p p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrand hw P D p t))

end Valid

end QED.FourLoop.Shares.Line
end
