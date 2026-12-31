module

public import QED.FourLoop.MuonTau.ShellShares.LocalFactors
public import QED.FourLoop.MuonTau.ShellShares.HostSum

/-! Colour and spin factorization of the routed self-energy rows. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel Graded PowerCounting
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own)
open OrderNine (Ct lower)
open ChainPilot ChainPilot.Marked
open Mixed (Id Duo Ends Cell FieldsAt indices on)
open OneLoop TwoLoop.Insertion ChainProof.SetANest

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct} {B : Host}
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
variable {g : Grading κ} {X : Shares.Line.Data C B}
variable (h : Shares.Line.Valid X g)
variable (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
variable (x : Loops B → Flavour n) (p : Momentum)
variable (ℓ : Fin B.l → Momentum) (t : Ends) (d : Keys B) (w : Bind B)

include hp hd he in
private theorem selfCycles_open_factor (i : Fin (B.m+1)) :
    allAt P (leptonFlavors P H) D g (h.fields t d w).1 (h.fields t d w).2.1 (h.fields t d w).2.2
      ![p] ![] (h.mom p p ℓ)
      (hostColoring (leptonFlavors P H) (selfCycles h P) x) (X.v (.inl i)).1 =
    atOpen P (E none) B p p ℓ t d w.1 i := by
  rw [flavour_at_open _ _ _ _ _ _ _ _ (h.basic i) (h.level0 _),
    hostColor_open _ _ _ _ (selfCycles_open h i), h.fα, h.fβ, h.open_mom]
  rw [openNode_agree hp hd he]
  apply Shares.Line.node_congr (h.silent i)
  intro k
  exact h.fA t d w k

private theorem selfCycles_inner_factor (i : Fin B.r) (j : Fin (B.A i).r) :
    allAt P (leptonFlavors P H) D g (h.fields t d w).1 (h.fields t d w).2.1 (h.fields t d w).2.2
      ![p] ![] (h.mom p p ℓ)
      (hostColoring (leptonFlavors P H) (selfCycles h P) x) (X.v (.inr ⟨i,j⟩)).1 =
      flavourNode P (leptonFlavors P H) D (x ⟨i,(B.A i).cycle j⟩) (indices (d.2 i) (w.2 i).1)
        ((B.A i).electron (feed B p p ℓ i) (pickLoop B ℓ i) j)
        ((w.2 i).2.1 j) ((w.2 i).2.2 j) ((B.A i).rule j) := by
  rw [flavour_at_node _ _ _ _ _ _ _ _ (h.legs i j) (h.level0 _),
    hostColor_closed _ _ _ _ _ (selfCycles_closed h P i j), h.fα, h.fβ,
    show psiMomentum₂ C ![p] (h.mom p p ℓ) (X.v (.inr ⟨i,j⟩)) =
      _ from h.kinetic p ℓ (.inr ⟨i,j⟩), side_e]
  have hl : (h.fields t d w).2.2 ∘ X.side i = indices (d.2 i) (w.2 i).1 :=
    funext fun s => h.fB t d w ⟨i,s⟩
  rw [hl]
  rfl

private theorem selfCycles_ct_factor (hw : Wired B) (i : Blank B) :
    allAt P (leptonFlavors P H) D g (h.fields t d w).1 (h.fields t d w).2.1 (h.fields t d w).2.2
      ![p] ![] (h.mom p p ℓ)
      (hostColoring (leptonFlavors P H) (selfCycles h P) x) (X.z i) =
    flavourCt P D (B.A i.1).grade (feed B p p ℓ i.1) (d.2 i.1) := by
  rw [allAt_photonCt _ _ _ D (h.flav (fun _ => OrderNine.electron)) _ _ _ (h.kind i)]
  exact h.ct_vertex hw P (photonTerms D) (fun _ => OrderNine.electron) p ℓ t d w i

include hp hd he in
private theorem selfCycles_vertex_product (hw : Wired B) :
    (∏ i, allAt P (leptonFlavors P H) D g (h.fields t d w).1 (h.fields t d w).2.1 (h.fields t d w).2.2
      ![p] ![] (h.mom p p ℓ)
      (hostColoring (leptonFlavors P H) (selfCycles h P) x) i) =
      (∏ j, atOpen P (E none) B p p ℓ t d w.1 j) *
      ∏ i, flavourSites P (leptonFlavors P H) D (B.A i) (feed B p p ℓ i) (pickLoop B ℓ i)
        (d.2 i) (pieceColors x i) (w.2 i) := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sigma,mul_assoc]
  simp only [selfCycles_ct_factor h x p ℓ t d w hw,
    selfCycles_open_factor h hp hd he x p ℓ t d w,
    selfCycles_inner_factor h x p ℓ t d w, flavourSites, pieceColors, Finset.prod_mul_distrib]

private theorem selfCycles_electron_product [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator
      ((leptonFlavors P H).mass (hostColoring (leptonFlavors P H) (selfCycles h P) x e.1)) P.ε
      (h.mom p p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      spine P B p p ℓ w.1 * ∏ i,
        flavourSpins P (leptonFlavors P H) (B.A i) (feed B p p ℓ i) (pickLoop B ℓ i)
          (pieceColors x i) (w.2 i) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [h.heads,h.tails,h.fα,h.fβ,h.mom_e,side_e,
    Marked.head,Marked.tail,alpha,Marked.beta,Fin.cons_succ,Fin.snoc_castSucc,
    hostColor_open _ _ _ _ (selfCycles_open h _),
    hostColor_closed _ _ _ _ _ (selfCycles_closed h P _ _), pieceColors, flavourSpins]
  rfl

include hp hd he in
private theorem selfCycles_point (hw : Wired B) :
    (∏ i, allAt P (leptonFlavors P H) D g (h.fields t d w).1 (h.fields t d w).2.1 (h.fields t d w).2.2
      ![p] ![] (h.mom p p ℓ)
      (hostColoring (leptonFlavors P H) (selfCycles h P) x) i) *
    (∏ e : FermionLine C, (1/I) * electronPropagator
      ((leptonFlavors P H).mass (hostColoring (leptonFlavors P H) (selfCycles h P) x e.1)) P.ε
      (h.mom p p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
    spinPath P (E none) B p p ℓ t d w.1 * ∏ i, flavourPiece P (leptonFlavors P H) D (B.A i)
      (feed B p p ℓ i) (pickLoop B ℓ i) (d.2 i) (pieceColors x i) (w.2 i) := by
  rw [selfCycles_vertex_product h hp hd he x p ℓ t d w hw,
    selfCycles_electron_product h x p ℓ t d w, h.photon_product]
  simp only [flavourPiece,spinPath,Finset.prod_mul_distrib]
  ring

include hp hd he in
theorem selfCycles_amplitude (hw : Wired B) :
    contractionAmplitude P (leptonFlavors P H) D C (hostColoring (leptonFlavors P H) (selfCycles h P) x)
      g ![p] ![] (h.mom p p ℓ) (fun _ => t.1) (fun _ => t.2.1) ![] =
      ∑ d, onHost P (E none) B p p ℓ t d *
      ∏ i, ∑ w, flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p p ℓ i)
        (pickLoop B ℓ i) (d.2 i) (pieceColors x i) w := by
  rw [Graded.contractionAmplitude,h.constrain t.1 t.2.1 t.2.2]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (independent (spinPath P (E none) B p p ℓ t d) (fun i =>
    flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p p ℓ i) (pickLoop B ℓ i) (d.2 i) (pieceColors x i)))
  exact Finset.sum_congr rfl fun w _ => selfCycles_point h hp hd he x p ℓ t d w hw

include hp hd he in
/-- The routed amplitude factors into the open electron host and independently
summed polarization elements. -/
theorem selfCycles_integrand (hw : Wired B) (hgrade : ∀ i, (B.A i).grade ≤ 1) :
    (fermionSign C : ℂ) * routedIntegrand P (leptonFlavors P H) D C g B.l
      ![p] ![] (h.mom p p ℓ) (fun _ => t.1) (fun _ => t.2.1) ![] =
      blockRaw P H E B p p t ℓ := by
  have hpi : (![p] : Fin 1 → Momentum) = fun _ => p := by
    funext i
    fin_cases i
    rfl
  rw [hpi]
  refine hostSum_routed hp hd he hgrade p p ℓ t ![] ![] (h.mom p p ℓ) (selfCycles h P)
    h.signs h.normalization (fun x => ?_)
  rw [← hpi]
  exact selfCycles_amplitude h hp hd he x p ℓ t hw

end
end QED.FourLoop.MuonTau

end
