/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Definitions
public import QED.FourLoop.Roster.SourceAll
public import QED.ChainProof.SetALinkSum
public import QED.ChainProof.EnumWitness
public import QED.ChainProof.SetCLinkSEEnum

/-!
# The four families are invariant under relabelling and decidable

Each of the four predicates of the share definitions is invariant under a relabelling of the
vertices and equivalent to a nested form whose existential quantifiers are fixed one after the
other, so that the kernel evaluates it on a row of a table. A decidable invariant predicate selects
rows of a complete table: `Picked`.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink QED.ChainProof.SetALink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.Graded OrderNine.Campaign OrderNine.Campaign.Source

variable {N nf na K : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-! ### Invariance -/

section Relabel
variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem cycle_relabel (C : Contraction nf na κ) (x y : Fin nf ⊕ Wick.FermionVertex κ) :
    (relabelK π hκ C).1.1.SameCycle (extFK π hκ x) (extFK π hκ y) ↔ C.1.1.SameCycle x y := by
  have key : ∀ i : ℤ, ((relabelK π hκ C).1.1 ^ i) (extFK π hκ x) =
      extFK π hκ ((C.1.1 ^ i) x) := by
    intro i
    have e : (relabelK π hκ C).1.1 = (extFK π hκ).permCongrHom C.1.1 := rfl
    rw [e, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (extFK π hκ).injective (by rw [← key, hi])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩

theorem twoLoop_relabel {C : Contraction 1 0 κ} (h : IsTwoLoopVPSelfEnergy C) :
    IsTwoLoopVPSelfEnergy (relabelK π hκ C) := by
  obtain ⟨a, c, sa, sc, x, y, ha, hc, h0, h1, h2, hsa, hsc, hx, hy, hr⟩ := h
  refine ⟨fvMap π hκ a, fvMap π hκ c, psMap π hκ sa, psMap π hκ sc, psMap π hκ x,
    psMap π hκ y, by simp only [fvMap_val, hκ, ha], by simp only [fvMap_val, hκ, hc], ?_, ?_, ?_,
    by simp only [psMap_fst, fvMap_val, hsa], by simp only [psMap_fst, fvMap_val, hsc], ?_, ?_, ?_⟩
  · rw [show (.inl 0 : Fin 1 ⊕ Wick.FermionVertex κ') = extFK π hκ (.inl 0) from rfl,
      relabelK_fst_apply, h0, extFK_inr]
  · rw [relabelK_fst_inr₀, h1, extFK_inr]
  · rw [relabelK_fst_inr₀, h2]
    rfl
  · rw [relabelK_snd_inr₀, hx, extPK_inr]
  · rw [relabelK_snd_inr₀, hy, extPK_inr]
  · rcases hr with ⟨kx, hyx, hne, hex⟩ | ⟨u, w, hu, hw, hsep, huw, hex⟩
    · refine Or.inl ⟨by simp only [psMap_fst, hκ, kx], by simp only [psMap_fst, hyx],
        fun e => hne ((psMap π hκ).injective e), fun t => ?_⟩
      obtain ⟨t, rfl⟩ := π.surjective t
      simp only [fvMap_val, psMap_fst, π.injective.eq_iff]
      exact hex t
    · refine Or.inr ⟨fvMap π hκ u, fvMap π hκ w, by simp [hu], by simp [hw],
        fun i h => hsep i ((cycle_relabel π hκ C (.inl i) (.inr u)).1 h),
        (cycle_relabel π hκ C (.inr u) (.inr w)).2 huw, fun t => ?_⟩
      obtain ⟨t, rfl⟩ := π.surjective t
      simp only [fvMap_val, π.injective.eq_iff]
      rcases hex t with h | h | ⟨v, hv, hcv⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨fvMap π hκ v, by simp [hv],
          (cycle_relabel π hκ C (.inr u) (.inr v)).2 hcv⟩)

theorem chain_relabel {n : ℕ} {C : Contraction 1 0 κ} (h : IsVPChainSelfEnergy n C) :
    IsVPChainSelfEnergy n (relabelK π hκ C) := by
  obtain ⟨a, c, src, dst, ha, hc, h0, h1, h2, hs, ht, hl, hi, hex⟩ := h
  refine ⟨fvMap π hκ a, fvMap π hκ c, fun i => psMap π hκ (src i), fun i => psMap π hκ (dst i),
    by simp only [fvMap_val, hκ, ha], by simp only [fvMap_val, hκ, hc], ?_, ?_, ?_,
    by simp only [psMap_fst, fvMap_val, hs], by simp only [psMap_fst, fvMap_val, ht],
    fun i => by rw [relabelK_snd_inr₀, hl, extPK_inr], fun i => ?_, fun t => ?_⟩
  · rw [show (.inl 0 : Fin 1 ⊕ Wick.FermionVertex κ') = extFK π hκ (.inl 0) from rfl,
      relabelK_fst_apply, h0, extFK_inr]
  · rw [relabelK_fst_inr₀, h1, extFK_inr]
  · rw [relabelK_fst_inr₀, h2]
    rfl
  · rcases hi i with ⟨kx, ky, hne, u, w, hu, hw, huw, hwu⟩ | ⟨kx, hyx, hne⟩
    · refine Or.inl ⟨by simp only [psMap_fst, hκ, kx], by simp only [psMap_fst, hκ, ky],
        by simpa only [psMap_fst, ne_eq, π.injective.eq_iff] using hne,
        fvMap π hκ u, fvMap π hκ w, by simp only [fvMap_val, psMap_fst, hu],
        by simp only [fvMap_val, psMap_fst, hw], ?_, ?_⟩
      · rw [relabelK_fst_inr₀, huw, extFK_inr]
      · rw [relabelK_fst_inr₀, hwu, extFK_inr]
    · exact Or.inr ⟨by simp only [psMap_fst, hκ, kx], by simp only [psMap_fst, hyx],
        fun e => hne ((psMap π hκ).injective e)⟩
  · obtain ⟨t, rfl⟩ := π.surjective t
    simp only [fvMap_val, psMap_fst, π.injective.eq_iff]
    exact hex t

end Relabel

theorem relabel_back {C : Contraction nf na κ} (π : Equiv.Perm (Fin N))
    (h : ∀ t, κ' (π t) = κ t) (h' : ∀ t, κ (π.symm t) = κ' t) :
    relabelK π.symm h' (relabelK π h C) = C := by
  have f (x : Fin nf ⊕ Wick.FermionVertex κ) : extFK π.symm h' (extFK π h x) = x := by
    rcases x with x | x
    · rfl
    · rw [extFK_inr,extFK_inr]
      exact congrArg _ (Subtype.ext (by simp))
  have g (x : Fin na ⊕ Wick.PhotonSlot κ) : extPK π.symm h' (extPK π h x) = x := by
    rcases x with x | x
    · rfl
    · rw [extPK_inr,extPK_inr]
      exact congrArg _ (ps_ext (by simp) (by simp))
  apply Subtype.ext
  refine Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun x => ?_)
  · conv_lhs => rw [← f x]
    rw [relabelK_fst_apply,relabelK_fst_apply,f]
  · conv_lhs => rw [← g x]
    rw [relabelK_snd_apply,relabelK_snd_apply,g]

/-! ### Nested forms -/

/-- The loop through `u` is closed and carries `w` and every vertex outside the list `s`. -/
def Closed (C : Contraction nf na κ) (u w : Wick.FermionVertex κ) (s : List (Fin N)) : Prop :=
  (∀ i : Fin nf, ¬ (C.1.1).SameCycle (.inl i) (.inr u)) ∧ (C.1.1).SameCycle (.inr u) (.inr w) ∧
    ∀ t : Fin N, t ∈ s ∨ ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inr u) (.inr v)

instance (C : Contraction nf na κ) (u w s) : Decidable (Closed C u w s) := by
  unfold Closed; infer_instance

/-- The insertion clause of set (a) with the open line removed. -/
def Loop (C : Contraction nf na κ) (x y : Wick.PhotonSlot κ) (s : List (Fin N)) : Prop :=
  (κ x.1 = .photonCt ∧ y.1 = x.1 ∧ y ≠ x ∧ ∀ t : Fin N, t ∈ s ∨ t = x.1) ∨
    ∃ u : Wick.FermionVertex κ, u.1 = x.1 ∧ ∃ w : Wick.FermionVertex κ, w.1 = y.1 ∧ Closed C u w s

instance (C : Contraction nf na κ) (x y s) : Decidable (Loop C x y s) := by
  unfold Loop; infer_instance

/-- The photon that joins the vertices `a` and `c` carries one insertion. -/
def LegsA (C : Contraction nf na κ) (a c : Fin N) (l : List (Fin N)) : Prop :=
  ∃ sa : Wick.PhotonSlot κ, sa.1 = a ∧ ∃ sc : Wick.PhotonSlot κ, sc.1 = c ∧
    ∃ x, C.1.2 (.inr sa) = .inr x ∧ ∃ y, C.1.2 (.inr sc) = .inr y ∧ Loop C x y l

instance (C : Contraction nf na κ) (a c l) : Decidable (LegsA C a c l) := by
  unfold LegsA; infer_instance

/-- One second-order element between the fields `d` and `s`. -/
def Link (C : Contraction nf na κ) (d s : Wick.PhotonSlot κ) : Prop :=
  (κ d.1 = .gauge ∧ κ s.1 = .gauge ∧ d.1 ≠ s.1 ∧
    ∃ u : Wick.FermionVertex κ, u.1 = d.1 ∧ ∃ w : Wick.FermionVertex κ, w.1 = s.1 ∧
      C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u) ∨
  (κ d.1 = .photonCt ∧ s.1 = d.1 ∧ s ≠ d)

instance (C : Contraction nf na κ) (x y) : Decidable (Link C x y) := by
  unfold Link; infer_instance

/-- Two second-order elements in a row between the fields `x` and `y`. -/
def Pair (C : Contraction nf na κ) (x y : Wick.PhotonSlot κ) (l : List (Fin N)) : Prop :=
  ∃ s, Link C x s ∧ ∃ d, C.1.2 (.inr s) = .inr d ∧ Link C d y ∧
    ∀ t : Fin N, t ∈ l ∨ t = x.1 ∨ t = s.1 ∨ t = d.1 ∨ t = y.1

instance (C : Contraction nf na κ) (x y s) : Decidable (Pair C x y s) := by
  unfold Pair; infer_instance

/-- The photon that joins the vertices `a` and `c` carries two insertions in a row. -/
def LegsC (C : Contraction nf na κ) (a c : Fin N) (l : List (Fin N)) : Prop :=
  ∃ sa : Wick.PhotonSlot κ, sa.1 = a ∧ ∃ sc : Wick.PhotonSlot κ, sc.1 = c ∧
    ∃ x, C.1.2 (.inr sa) = .inr x ∧ ∃ y, C.1.2 (.inr y) = .inr sc ∧ Pair C x y l

instance (C : Contraction nf na κ) (a c l) : Decidable (LegsC C a c l) := by
  unfold LegsC; infer_instance

def TestSelfA (C : Contraction 1 0 κ) : Prop :=
  ∃ a, C.1.1 (.inl 0) = .inr a ∧ κ a.1 = .gauge ∧ ∃ c, C.1.1 (.inr a) = .inr c ∧ κ c.1 = .gauge ∧
    C.1.1 (.inr c) = .inl 0 ∧ LegsA C a.1 c.1 [a.1,c.1]

def TestVertexA (C : Contraction 1 1 κ) : Prop :=
  ∃ a, C.1.1 (.inl 0) = .inr a ∧ κ a.1 = .gauge ∧ ∃ b, C.1.1 (.inr a) = .inr b ∧ κ b.1 = .gauge ∧
    ∃ c, C.1.1 (.inr b) = .inr c ∧ κ c.1 = .gauge ∧ C.1.1 (.inr c) = .inl 0 ∧
    (∃ sb : Wick.PhotonSlot κ, sb.1 = b.1 ∧ C.1.2 (.inl 0) = .inr sb) ∧
    LegsA C a.1 c.1 [a.1,b.1,c.1]

def TestSelfC (C : Contraction 1 0 κ) : Prop :=
  ∃ a, C.1.1 (.inl 0) = .inr a ∧ κ a.1 = .gauge ∧ ∃ c, C.1.1 (.inr a) = .inr c ∧ κ c.1 = .gauge ∧
    C.1.1 (.inr c) = .inl 0 ∧ LegsC C a.1 c.1 [a.1,c.1]

def TestVertexC (C : Contraction 1 1 κ) : Prop :=
  ∃ a, C.1.1 (.inl 0) = .inr a ∧ κ a.1 = .gauge ∧ ∃ b, C.1.1 (.inr a) = .inr b ∧ κ b.1 = .gauge ∧
    ∃ c, C.1.1 (.inr b) = .inr c ∧ κ c.1 = .gauge ∧ C.1.1 (.inr c) = .inl 0 ∧
    (∃ sb : Wick.PhotonSlot κ, sb.1 = b.1 ∧ C.1.2 (.inl 0) = .inr sb) ∧
    LegsC C a.1 c.1 [a.1,b.1,c.1]

instance : DecidablePred (TestSelfA (κ:=κ)) := fun _ => by unfold TestSelfA; infer_instance
instance : DecidablePred (TestVertexA (κ:=κ)) := fun _ => by unfold TestVertexA; infer_instance
instance : DecidablePred (TestSelfC (κ:=κ)) := fun _ => by unfold TestSelfC; infer_instance
instance : DecidablePred (TestVertexC (κ:=κ)) := fun _ => by unfold TestVertexC; infer_instance

theorem test_selfA (C : Contraction 1 0 κ) : IsTwoLoopVPSelfEnergy C ↔ TestSelfA C := by
  constructor
  · rintro ⟨a, c, sa, sc, x, y, ha, hc, h0, h1, h2, hsa, hsc, hx, hy, hr⟩
    refine ⟨a,h0,ha,c,h1,hc,h2,sa,hsa,sc,hsc,x,hx,y,hy,?_⟩
    rcases hr with ⟨u,v,w,z⟩ | ⟨u,w,hu,hw,a1,a2,a3⟩
    · exact .inl ⟨u,v,w,by simpa [or_assoc] using z⟩
    · exact .inr ⟨u,hu,w,hw,a1,a2,by simpa [or_assoc] using a3⟩
  · rintro ⟨a,h0,ha,c,h1,hc,h2,sa,hsa,sc,hsc,x,hx,y,hy,hr⟩
    refine ⟨a, c, sa, sc, x, y, ha, hc, h0, h1, h2, hsa, hsc, hx, hy, ?_⟩
    rcases hr with ⟨u,v,w,z⟩ | ⟨u,hu,w,hw,a1,a2,a3⟩
    · exact .inl ⟨u,v,w,by simpa [or_assoc] using z⟩
    · exact .inr ⟨u,w,hu,hw,a1,a2,by simpa [or_assoc] using a3⟩

theorem test_vertexA (C : Contraction 1 1 κ) : ThreeLoop.IsSetA C ↔ TestVertexA C := by
  constructor
  · rintro ⟨a,b,c,sa,sb,sc,x,y,ha,hb,hc,h0,h1,h2,h3,hsb,tb,hsa,hsc,hx,hy,hr⟩
    refine ⟨a,h0,ha,b,h1,hb,c,h2,hc,h3,⟨sb,hsb,tb⟩,sa,hsa,sc,hsc,x,hx,y,hy,?_⟩
    rcases hr with ⟨u,v,w,z⟩ | ⟨u,w,hu,hw,a1,a2,a3⟩
    · exact .inl ⟨u,v,w,by simpa [or_assoc] using z⟩
    · exact .inr ⟨u,hu,w,hw,a1,a2,by simpa [or_assoc] using a3⟩
  · rintro ⟨a,h0,ha,b,h1,hb,c,h2,hc,h3,⟨sb,hsb,tb⟩,sa,hsa,sc,hsc,x,hx,y,hy,hr⟩
    refine ⟨a,b,c,sa,sb,sc,x,y,ha,hb,hc,h0,h1,h2,h3,hsb,tb,hsa,hsc,hx,hy,?_⟩
    rcases hr with ⟨u,v,w,z⟩ | ⟨u,hu,w,hw,a1,a2,a3⟩
    · exact .inl ⟨u,v,w,by simpa [or_assoc] using z⟩
    · exact .inr ⟨u,w,hu,hw,a1,a2,by simpa [or_assoc] using a3⟩

theorem test_selfC (C : Contraction 1 0 κ) : IsVPChainSelfEnergy 2 C ↔ TestSelfC C := by
  constructor
  · rintro ⟨a, c, src, dst, ha, hc, h0, h1, h2, hs, ht, hl, hi, hex⟩
    refine ⟨a,h0,ha,c,h1,hc,h2,src 0,hs,dst 2,ht,dst 0,hl 0,src 2,hl 2,src 1,?_,dst 1,hl 1,?_,?_⟩
    · rcases hi 0 with ⟨k,l,n,u,w,hu,hw,x,y⟩ | h
      · exact .inl ⟨k,l,n,u,hu,w,hw,x,y⟩
      · exact .inr h
    · rcases hi 1 with ⟨k,l,n,u,w,hu,hw,x,y⟩ | h
      · exact .inl ⟨k,l,n,u,hu,w,hw,x,y⟩
      · exact .inr h
    · intro t
      have h := hex t
      simp only [Fin.exists_fin_two] at h
      simpa [or_assoc] using h
  · rintro ⟨a,h0,ha,c,h1,hc,h2,sa,hsa,sc,hsc,x,hx,y,hy,s,hs,d,hd,he,hex⟩
    refine ⟨a,c,![sa,s,y],![x,d,sc],ha,hc,h0,h1,h2,hsa,hsc,?_,?_,?_⟩
    · intro i; fin_cases i <;> [exact hx; exact hd; exact hy]
    · intro i
      fin_cases i
      · rcases hs with ⟨k,l,n,u,hu,w,hw,x,y⟩ | h
        · exact .inl ⟨k,l,n,u,w,hu,hw,x,y⟩
        · exact .inr h
      · rcases he with ⟨k,l,n,u,hu,w,hw,x,y⟩ | h
        · exact .inl ⟨k,l,n,u,w,hu,hw,x,y⟩
        · exact .inr h
    · intro t
      rw [Fin.exists_fin_two]
      have h := hex t
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at h
      simpa [or_assoc] using h

theorem test_vertexC (C : Contraction 1 1 κ) : VPChain.IsVPChain 2 C ↔ TestVertexC C := by
  constructor
  · rintro ⟨a, b, c, sb, src, dst, ha, hb, hc, h0, h1, h2, h3, hsb, tb, hs, ht, hl, hi, hex⟩
    refine ⟨a,h0,ha,b,h1,hb,c,h2,hc,h3,⟨sb,hsb,tb⟩,src 0,hs,dst 2,ht,dst 0,hl 0,src 2,hl 2,
      src 1,?_,dst 1,hl 1,?_,?_⟩
    · rcases hi 0 with ⟨k,l,n,u,w,hu,hw,x,y⟩ | h
      · exact .inl ⟨k,l,n,u,hu,w,hw,x,y⟩
      · exact .inr h
    · rcases hi 1 with ⟨k,l,n,u,w,hu,hw,x,y⟩ | h
      · exact .inl ⟨k,l,n,u,hu,w,hw,x,y⟩
      · exact .inr h
    · intro t
      have h := hex t
      simp only [Fin.exists_fin_two] at h
      simpa [or_assoc] using h
  · rintro ⟨a,h0,ha,b,h1,hb,c,h2,hc,h3,⟨sb,hsb,tb⟩,sa,hsa,sc,hsc,x,hx,y,hy,s,hs,d,hd,he,hex⟩
    refine ⟨a,b,c,sb,![sa,s,y],![x,d,sc],ha,hb,hc,h0,h1,h2,h3,hsb,tb,hsa,hsc,?_,?_,?_⟩
    · intro i; fin_cases i <;> [exact hx; exact hd; exact hy]
    · intro i
      fin_cases i
      · rcases hs with ⟨k,l,n,u,hu,w,hw,x,y⟩ | h
        · exact .inl ⟨k,l,n,u,w,hu,hw,x,y⟩
        · exact .inr h
      · rcases he with ⟨k,l,n,u,hu,w,hw,x,y⟩ | h
        · exact .inl ⟨k,l,n,u,w,hu,hw,x,y⟩
        · exact .inr h
    · intro t
      rw [Fin.exists_fin_two]
      have h := hex t
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at h
      simpa [or_assoc] using h

/-! ### Selected rows of a complete table -/

/-- Keep the entries flagged `true`. -/
def pick {α : Type*} : List Bool → List α → List α
  | true :: l, a :: r => a :: pick l r
  | false :: l, _ :: r => pick l r
  | _, _ => []

theorem pick_eq {α : Type*} (p : α → Bool) : ∀ l : List α, l.filter p = pick (l.map p) l
  | [] => rfl
  | a :: l => by
    cases h : p a <;> simp [pick,h,pick_eq p l]

variable (T : Table nf na K) [Rooted nf na]
  (p : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Prop)
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (p (N:=N) (κ:=κ))]

/-- The rows of a table with property `p`. -/
def chosen (N : ℕ) : List (Entry nf na K N) := (T.rows N).filter fun e => decide (p e.rep)

def chosenAt : Orbit.ListAt nf na K where
  rows N := (chosen T p N).map Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible,s.degree,s.grades⟩
  distinct n := by
    rw [List.map_map]
    exact (T.checked n).sublist ((List.filter_sublist ..).map _)

/-- **An invariant decidable class of graphs is a finite sum of rows.** -/
theorem chosen_formula (hT : T.Complete)
    (hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction nf na κ), p C → p (relabelK π hκ C))
    (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ D nf na (fun C _ => IsOnePI C ∧ p C) K pOut pIn kIn αOut βIn μ =
      ∑ N ∈ Finset.range (K+1), ((chosen T p N).map fun e => ((fermionSign e.rep : ℤ) : ℂ) *
        contractionValue P Φ D e.rep e.grad pOut pIn kIn αOut βIn μ).sum := by
  classical
  have key := (chosenAt T p).formula P Φ D _ _ _ hmom αOut βIn μ
  simp only [chosenAt,List.map_map,Function.comp_def,Entry.sample] at key
  rw [← key]
  unfold selectedPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have ho := (Finset.mem_filter.mp hg).2
  constructor
  · rintro ⟨hi,hc⟩
    obtain ⟨e,he,hh⟩ := List.mem_map.mp (hT C g hi ho).2
    obtain ⟨π,hκ,hC,hG⟩ := (identifies e.irreducible hi).mp hh
    refine ⟨e.sample,List.mem_map_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true ?_⟩),π,hκ,hC,hG⟩
    have hs (t) : e.kinds (π.symm t) = _ := (hκ (π.symm t)).symm.trans (by rw [π.apply_symm_apply])
    have hb := hinv π.symm hs C hc
    subst hC
    rwa [relabel_back] at hb
  · rintro ⟨r,hr,π,hκ,rfl,rfl⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hp := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨(isOnePI_relabelK_iff _ _ _).mpr e.irreducible,hinv π hκ _ hp⟩

end QED.FourLoop.Shares
end
