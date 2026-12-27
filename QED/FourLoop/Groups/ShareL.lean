/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LabelsL
public import QED.FourLoop.Groups.LimitsB
public import QED.FourLoop.Roster.CampaignShares

/-!
# Group IV(a) needs no share of the electron counterterms

The groups II(a), II(b), II(c) contain self-energy and vertex subgraphs of more than one loop. Their
subtraction uses a share of the electron counterterms of level `1` or `2`, whose graphs have another
label. For group IV(a) there is nothing of this kind:
* `IsSetIVa.electron_subgraph`: a set of vertices with one incoming (and so one outgoing) electron
  line and at most one outer photon line is the whole graph, or it is at most one vertex together
  with vertices of the vacuum-polarization element. So no proper subgraph is a self-energy or a
  vertex correction of the electron. Such a correction is a one-particle-irreducible subgraph with a
  loop. A single vertex has none. At total graded order `9` a vertex outside the element has one
  photon field and shares no fermion line with the element, so at most one line joins it to the
  element, and cutting that line separates them. The element alone has no electron line entering it,
  and a single vertex of it has no loop;
* `IsSetIVa.counterterm`: the only counterterm vertices are level-`0` `photonCt`;
* `shapeAmplitude_IVa_congr`: the sum of the group reads only the coefficient `d₃` of level `0`, so
  a replacement of electron counterterms at any level changes nothing;
* `routed_IVa`: no choice of shares in `CampaignShares` moves anything to or from the group.

So the statement that the group has the coefficient `A` is `IsOrderNineLimit` without a share, and
the version with a share is equivalent to it (`isOrderNineShareLimitAt_IVa_iff`). That the limit
exists is not proved in this file; it is `QED.FourLoop.Link.isOrderNineLimit_IVa` in
`QED.FourLoop.SetFour.GroupTheorem`.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The counterterms in the sum -/

/-- The value of a graph whose counterterm vertices are level-`0` `photonCt` reads only the
coefficient `d₃` of level `0`. -/
theorem contractionValue_photonOnly (P : Params) (Φ : Lepton.Flavors Fields) {A B : Ct}
    (h : A.d₃ 0 = B.d₃ 0)
    (hg : ∀ t : Graded.CtVertex κ, κ t.1 = .photonCt ∧ g t = 0)
    (pO pI k : Fin 1 → Momentum) (i j μ : Fin 1 → Fin 4) :
    Graded.contractionValue P Φ A C g pO pI k i j μ =
      Graded.contractionValue P Φ B C g pO pI k i j μ := by
  have hr (φ : Graded.Flavoring Fields κ) (q : Line C → Momentum) :
      Graded.contractionAmplitude P Φ A C φ g pI k q i j μ =
        Graded.contractionAmplitude P Φ B C φ g pI k q i j μ := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : κ t = .gauge
    · exact QED.GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht
    · obtain ⟨hk, h0⟩ := hg ⟨t, ht⟩
      simp only [ht, ↓reduceDIte, h0, h]
      rw [QED.TwoLoop.Relabel.vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ hk,
        QED.TwoLoop.Relabel.vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ hk]
  simp only [Graded.contractionValue, Graded.regulatedAmplitude, hr]

/-- **The sum of the graphs of IV(a) reads only the photon counterterm of level `0`**: two sets of
counterterms with the same `d₃` at level `0` give the same sum. -/
theorem shapeAmplitude_IVa_congr {A B : Ct} (h : A.d₃ 0 = B.d₃ 0) (P : Params) :
    shapeAmplitude (fun C g => IsSetIVa C g) P A = shapeAmplitude (fun C g => IsSetIVa C g) P B := by
  classical
  funext p' p ε μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _ ?_))
  have hC := (Finset.mem_filter.mp hC).2
  exact contractionValue_photonOnly _ _ h
    (hC.2.counterterm (Finset.mem_filter.mp hg).2 hC.1) _ _ _ _ _ _

/-- **No choice of shares moves a part of the amplitude to or from group IV(a).** -/
theorem routed_IVa (s : Scheme) :
    routed (lookup roster) s .IVa = shapeAmplitude fun C g => IsSetIVa C g := by
  rw [← raw_IVa]
  simp [routed, move]

/-- **A share at any level changes nothing.** If the share exists for all counterterms that are
renormalized on shell through order `e⁴`, the statement with the level-`k` electron counterterms
replaced by it is the statement without a share.
The photon counterterm of level `k` is kept in the replacement. -/
theorem isOrderNineShareLimitAt_IVa_iff (k : ℕ)
    {Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop} {A : ℝ}
    (hS : ∀ P D, Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
      ∃ s, Share P D s) :
    IsOrderNineShareLimitAt k (fun C g => IsSetIVa C g) Share A ↔
      IsOrderNineLimit (fun C g => IsSetIVa C g) A := by
  have key (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum) :
      Graded.IsFamilyVertexLimit P (electronFlavors P) (D.withLevel k (fun _ => s) (D.d₃ k))
          (fun C g => IsOnePI C ∧ IsSetIVa C g) 9 p' p =
        Graded.IsFamilyVertexLimit P (electronFlavors P) D
          (fun C g => IsOnePI C ∧ IsSetIVa C g) 9 p' p := by
    have h : (D.withLevel k (fun _ => s) (D.d₃ k)).d₃ 0 = D.d₃ 0 := by
      by_cases hk : 0 = k
      · subst hk; simp [Graded.Counterterms.withLevel]
      · simp [Graded.Counterterms.withLevel, hk]
    have h' := shapeAmplitude_IVa_congr h P
    funext V
    unfold Graded.IsFamilyVertexLimit
    have e (ε : ℝ) := congrFun (congrFun (congrFun h' p') p) ε
    simp only [shapeAmplitude] at e
    simp only [show electronFlavors P = flavors P from rfl, e]
  unfold IsOrderNineShareLimitAt IsOrderNineLimit
  refine forall_congr' fun P₀ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun η =>
    forall_congr' fun _ => exists_congr fun RM => forall_congr' fun M₁ => forall_congr' fun M₂ =>
    forall_congr' fun c₁ => forall_congr' fun c₂ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun δ => and_congr_right fun _ => exists_congr fun R => forall_congr' fun mγ =>
    forall_congr' fun Λ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun P => forall_congr' fun _ => and_congr_right fun _ =>
    forall_congr' fun D => forall_congr' fun hD => ?_
  simp only [key]
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    exact h s hs
  · exact fun h => ⟨hS P D hD, fun _ _ => h⟩

/-! ### Subgraphs with two electron lines -/

/-- The fermion vertices of `S` at which a fermion line enters `S`: the line comes from a vertex
outside `S` or from the external field `Ψ̄(y)`. So the word "leaves" in the name is to be read
against the direction of the line. The number of these vertices is also the number of fermion lines
that leave `S`. -/
def LeavesFermion (C : Contraction 1 1 κ) (S : Finset (Fin N)) (v : Wick.FermionVertex κ) : Prop :=
  v.1 ∈ S ∧ ∀ w, C.1.1 (.inr v) = .inr w → w.1 ∉ S

/-- The photon fields of `S` that are contracted with the external photon or with a field outside
`S`. -/
def LeavesPhoton (C : Contraction 1 1 κ) (S : Finset (Fin N)) (z : Wick.PhotonSlot κ) : Prop :=
  z.1 ∈ S ∧ ∀ w, C.1.2 (.inr z) = .inr w → w.1 ∉ S

/-- If a set of vertices contains one vertex of a fermion line but not all of it, a fermion line
enters it at a vertex of this line. -/
theorem leaves_of_partial {S : Finset (Fin N)} {v w : Wick.FermionVertex κ}
    (h : C.1.1.SameCycle (.inr v) (.inr w)) (hv : v.1 ∈ S) (hw : w.1 ∉ S) :
    ∃ u, LeavesFermion C S u ∧ C.1.1.SameCycle (.inr v) (.inr u) := by
  classical
  by_contra! hn
  have step (n : ℕ) : ∃ u : Wick.FermionVertex κ, (C.1.1 ^ n) (.inr v) = .inr u ∧ u.1 ∈ S := by
    induction n with
    | zero => exact ⟨v, rfl, hv⟩
    | succ n ih =>
      obtain ⟨u, hu, hS⟩ := ih
      have hs : C.1.1.SameCycle (.inr v) (.inr u) := ⟨n, by simpa using hu⟩
      have := hn u
      by_contra hc
      refine this ⟨hS, fun x hx hxS => hc ⟨x, ?_, hxS⟩⟩ hs
      rw [pow_succ', Equiv.Perm.mul_apply, hu, hx]
  obtain ⟨n, -, hn'⟩ := h.exists_pow_eq'
  obtain ⟨u, hu, hS⟩ := step n
  exact hw (Sum.inr_injective (hu.symm.trans hn') ▸ hS)

/-- If a set of vertices contains a vertex of the open line, a fermion line enters it at a vertex of
the open line. -/
theorem leaves_of_open {S : Finset (Fin N)} {v : Fin N} (h : OnOpenLine C v) (hv : v ∈ S) :
    ∃ u, LeavesFermion C S u ∧ OnOpenLine C u.1 := by
  classical
  obtain ⟨v, rfl, h⟩ := h
  by_contra! hn
  have step (n : ℕ) : ∃ u : Wick.FermionVertex κ, (C.1.1 ^ n) (.inr v) = .inr u ∧ u.1 ∈ S := by
    induction n with
    | zero => exact ⟨v, rfl, hv⟩
    | succ n ih =>
      obtain ⟨u, hu, hS⟩ := ih
      have hs : C.1.1.SameCycle (.inr v) (.inr u) := ⟨n, by simpa using hu⟩
      by_contra hc
      refine hn u ⟨hS, fun x hx hxS => hc ⟨x, ?_, hxS⟩⟩ ⟨u, rfl, h.trans hs⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hu, hx]
  obtain ⟨n, -, hn'⟩ := h.symm.exists_pow_eq'
  obtain ⟨u, hu, -⟩ := step n
  exact nomatch hu.symm.trans hn'

/-- **The subgraphs of a graph of IV(a) with two outer electron lines and at most one outer photon
line.** Let `S` be a set of vertices that exactly one fermion line enters (so one leaves it), and of
which at most one photon field is contracted outside `S`. Then `S` contains all vertices, or `S`
consists of at most one vertex and of vertices of the vacuum-polarization element between `x` and
`y`.

A self-energy subgraph has no outer photon line and a vertex subgraph has one. So the only proper
subgraphs of these kinds are a single vertex, also together with the element that hangs on its
photon line, and parts of the element. The electron counterterms subtract none of them. -/
theorem IsSetIVa.electron_subgraph (h : IsSetIVa C g) (hg : Graded.gradedOrder κ g = 9) :
    ∃ x y : Wick.PhotonSlot κ, IsVPElement C g 1 x y ∧
      ∀ S : Finset (Fin N), (∃! v, LeavesFermion C S v) →
        (∀ z z', LeavesPhoton C S z → LeavesPhoton C S z' → z = z') →
        S = Finset.univ ∨ ∃ v, ∀ t ∈ S, t = v ∨ SameElement C x.1 t := by
  obtain ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, hx, he, hy, hx₁, hx₂, -, ⟨-, -, -, m₄, m₅, m₆⟩,
    or, hn, ko, kl, o, l, hv⟩ := h.orders hg
  refine ⟨x, y, he, fun S ⟨u, hu, hu'⟩ hp => ?_⟩
  have leg {z w : Wick.PhotonSlot κ} (e : C.1.2 (.inr z) = .inr w) (hz : z.1 ∈ S) (hw : w.1 ∉ S) :
      LeavesPhoton C S z := ⟨hz, fun w' h' => Sum.inr_injective (e.symm.trans h') ▸ hw⟩
  have legr (hz : r.1 ∈ S) : LeavesPhoton C S r := ⟨hz, fun w h' => by
    rw [← hr, (C.2 _).1] at h'
    exact nomatch h'⟩
  have o₀ : OnOpenLine C s.1 := (o s).mpr (by simp)
  have o₁ : OnOpenLine C s₁.1 := (o s₁).mpr (by simp)
  have o₂ : OnOpenLine C s₂.1 := (o s₂).mpr (by simp)
  have l₀ : SameElement C r.1 t.1 := (l t).mpr (by simp)
  have l₁ : SameElement C r.1 t₁.1 := (l t₁).mpr (by simp)
  have l₂ : SameElement C r.1 t₂.1 := (l t₂).mpr (by simp)
  have hyo : ¬ OnOpenLine C y.1 := fun h => he.1 (h.same he.2.2.1.symm)
  have slot {a : Fin N} (ha : κ a = .gauge) : ∃ z : Wick.PhotonSlot κ, z.1 = a :=
    ⟨⟨a, ⟨0, by simp [ha, Wick.VertexKind.photonSlots]⟩⟩, rfl⟩
  have opens {a : Fin N} (ha : OnOpenLine C a) : a = s.1 ∨ a = s₁.1 ∨ a = s₂.1 := by
    obtain ⟨z, rfl⟩ := slot (ko a ha)
    exact ((o z).mp ha).imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
  have loops {a : Fin N} (ha : SameElement C r.1 a) :
      a = r.1 ∨ a = t.1 ∨ a = t₁.1 ∨ a = t₂.1 := by
    obtain ⟨z, rfl⟩ := slot (kl a ha)
    exact ((l z).mp ha).imp (congrArg _) (Or.imp (congrArg _) (Or.imp (congrArg _) (congrArg _)))
  -- an element that `S` contains only in part is the one where the fermion line enters
  have whole {a b : Fin N} (hab : SameElement C a b) (ha : a ∈ S) (hau : ¬ SameElement C a u.1) :
      b ∈ S := by
    rcases hab with rfl | ⟨v, w, rfl, rfl, hc⟩
    · exact ha
    by_contra hb
    obtain ⟨u', h₁, h₂⟩ := leaves_of_partial hc ha hb
    exact hau (hu' u' h₁ ▸ sameElement_fermion.mpr h₂)
  by_cases hop : ∃ a ∈ S, OnOpenLine C a
  · obtain ⟨a, ha, hao⟩ := hop
    have huo : OnOpenLine C u.1 := by
      obtain ⟨u', h₁, h₂⟩ := leaves_of_open hao ha
      exact hu' u' h₁ ▸ h₂
    have closed {a b : Fin N} (hna : ¬ OnOpenLine C a) (hab : SameElement C a b) (ha : a ∈ S) :
        b ∈ S := whole hab ha (not_same_of_open hna huo)
    by_cases hlo : ∃ b ∈ S, SameElement C r.1 b
    · left
      obtain ⟨b, hb, hbl⟩ := hlo
      have hrS : r.1 ∈ S := closed (fun h => or (h.same hbl.symm)) hbl.symm hb
      have hL {c : Fin N} (hc : SameElement C r.1 c) : c ∈ S := closed or hc hrS
      have inside {z w : Wick.PhotonSlot κ} (e : C.1.2 (.inr z) = .inr w) (hz : z.1 ∈ S)
          (hzr : z ≠ r) : w.1 ∈ S := by
        by_contra hw
        exact hzr (hp _ _ (leg e hz hw) (legr hrS))
      have hyS : y.1 ∈ S := inside (photon_symm hy) (hL l₀) m₄
      have hxS : x.1 ∈ S := closed hyo he.2.2.1.symm hyS
      have hsS : s.1 ∈ S := inside (photon_symm hx) hxS fun e => hn (e ▸ .refl _)
      have hs₁ : s₁.1 ∈ S := inside (photon_symm hx₁) (hL l₁) m₅
      have hs₂ : s₂.1 ∈ S := inside (photon_symm hx₂) (hL l₂) m₆
      refine Finset.eq_univ_iff_forall.mpr fun c => ?_
      rcases hv c with h | h | h
      · rcases opens h with rfl | rfl | rfl <;> assumption
      · exact hL h
      · exact closed he.1 h hxS
    · right
      push Not at hlo
      have legs {b : Fin N} (hb : b ∈ S) (hbo : OnOpenLine C b) :
          ∃ z, LeavesPhoton C S z ∧ (z.1 = b ∨ b = s.1 ∧ z = y) := by
        rcases opens hbo with rfl | rfl | rfl
        · by_cases hxS : x.1 ∈ S
          · exact ⟨y, leg hy (closed he.1 he.2.2.1 hxS) fun h => hlo _ h l₀, .inr ⟨rfl, rfl⟩⟩
          · exact ⟨s, leg hx hb hxS, .inl rfl⟩
        · exact ⟨s₁, leg hx₁ hb fun h => hlo _ h l₁, .inl rfl⟩
        · exact ⟨s₂, leg hx₂ hb fun h => hlo _ h l₂, .inl rfl⟩
      refine ⟨a, fun b hb => ?_⟩
      rcases hv b with h | h | h
      · obtain ⟨z, hz, ez⟩ := legs ha hao
        obtain ⟨z', hz', ez'⟩ := legs hb h
        obtain rfl := hp _ _ hz hz'
        rcases ez with rfl | ⟨rfl, rfl⟩ <;> rcases ez' with e | ⟨rfl, e⟩
        · exact .inl e.symm
        · exact absurd (e ▸ hao) hyo
        · exact absurd (e ▸ h) hyo
        · exact .inl rfl
      · exact absurd h (hlo b hb)
      · exact .inr h
  · right
    push Not at hop
    by_cases hlo : ∃ b ∈ S, SameElement C r.1 b
    · obtain ⟨a, ha, hal⟩ := hlo
      refine ⟨a, fun b hb => ?_⟩
      rcases hv b with h | h | h
      · exact absurd h (hop b hb)
      · refine .inl ?_
        by_cases hul : SameElement C r.1 u.1
        · -- the fermion line enters on the loop, so the element is inside or outside
          have hxS (h : y.1 ∈ S) : x.1 ∈ S := whole he.2.2.1.symm h fun h' =>
            hn (hul.trans (h'.symm.trans he.2.2.1.symm))
          have legs {b : Fin N} (hb : b ∈ S) (hbl : SameElement C r.1 b) :
              ∃ z, LeavesPhoton C S z ∧ (z.1 = b ∨ b = t.1 ∧ z = x) := by
            rcases loops hbl with rfl | rfl | rfl | rfl
            · exact ⟨r, legr hb, .inl rfl⟩
            · by_cases hyS : y.1 ∈ S
              · exact ⟨x, leg (photon_symm hx) (hxS hyS) fun h => hop _ h o₀, .inr ⟨rfl, rfl⟩⟩
              · exact ⟨t, leg (photon_symm hy) hb hyS, .inl rfl⟩
            · exact ⟨t₁, leg (photon_symm hx₁) hb fun h => hop _ h o₁, .inl rfl⟩
            · exact ⟨t₂, leg (photon_symm hx₂) hb fun h => hop _ h o₂, .inl rfl⟩
          obtain ⟨z, hz, ez⟩ := legs ha hal
          obtain ⟨z', hz', ez'⟩ := legs hb h
          obtain rfl := hp _ _ hz hz'
          rcases ez with rfl | ⟨rfl, rfl⟩ <;> rcases ez' with e | ⟨rfl, e⟩
          · exact e.symm
          · exact absurd (e ▸ hal) hn
          · exact absurd (e ▸ h) hn
          · rfl
        · -- the whole loop is in `S`, with two outer photon lines
          have hL {c : Fin N} (hc : SameElement C r.1 c) : c ∈ S :=
            whole (hal.symm.trans hc) ha fun h' => hul (hal.trans h')
          exact absurd (hp _ _ (leg (photon_symm hx₁) (hL l₁) fun h => hop _ h o₁)
            (legr (hL (.refl _)))) m₅
      · exact .inr h
    · push Not at hlo
      exact ⟨x.1, fun b hb => .inr (((hv b).resolve_left (hop b hb)).resolve_left (hlo b hb))⟩

end QED.FourLoop

end
