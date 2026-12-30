/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement

/-!
# Contractions with the same field slots
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- The availability of fermion fields and number of photon fields at each vertex. -/
structure FieldSlots (N : ℕ) where
  /-- The vertices with one pair of fermion fields. -/
  spin : Fin N → Prop
  /-- The number of photon fields at each vertex. -/
  light : Fin N → ℕ
  /-- Fermion field availability is decidable. -/
  decSpin : DecidablePred spin

/-- The field slots of a sequence of vertex kinds. -/
abbrev fieldSlots (κ : Fin N → Wick.VertexKind) : FieldSlots N :=
  ⟨fun t => κ t ≠ .photonCt, fun t => (κ t).photonSlots, inferInstance⟩

/-- The available fields determine the slot description. -/
theorem FieldSlots.ext' {S T : FieldSlots N} (hs : S.spin = T.spin)
    (hl : S.light = T.light) : S = T := by
  cases S
  cases T
  dsimp at hs hl
  subst_vars
  congr
  apply Subsingleton.elim

/-- The Wick pairing of the fields for a fixed slot description. -/
abbrev SlotPairing (nf na : ℕ) (S : FieldSlots N) :=
  {c : Equiv.Perm (Fin nf ⊕ Subtype S.spin) ×
    Equiv.Perm (Fin na ⊕ (Σ t, Fin (S.light t))) //
      ∀ b, c.2 (c.2 b) = b ∧ c.2 b ≠ b}

/-- Changing the vertex kinds without changing their field slots transports a contraction. -/
def slotCast (h : fieldSlots κ = fieldSlots κ') :
    Contraction nf na κ ≃ Contraction nf na κ' :=
  Equiv.cast (congrArg (SlotPairing nf na) h)

/-- Transport by equal field slots is heterogeneous equality of the pairing. -/
theorem slotCast_heq (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ) :
    HEq C (slotCast h C) := by
  unfold slotCast
  exact (cast_heq (congrArg (SlotPairing nf na) h) C).symm

/-- The fermion slot labels are identical when the field slots are identical. -/
theorem spinSlots_eq (h : fieldSlots κ = fieldSlots κ') :
    Wick.FermionVertex κ = Wick.FermionVertex κ' :=
  congrArg (fun S : FieldSlots N => Subtype S.spin) h

/-- The photon slot labels are identical when the field slots are identical. -/
theorem lightSlots_eq (h : fieldSlots κ = fieldSlots κ') :
    Wick.PhotonSlot κ = Wick.PhotonSlot κ' :=
  congrArg (fun S : FieldSlots N => Σ t, Fin (S.light t)) h

private abbrev SSpin (S : FieldSlots N) := Subtype S.spin
private abbrev SLight (S : FieldSlots N) := Σ t, Fin (S.light t)
private abbrev SFermion {S : FieldSlots N} (C : SlotPairing nf na S) :=
  {t : SSpin S // (C.1.1 (.inr t)).isRight}

private abbrev sKey {S : FieldSlots N} (a : SLight S) : ℕ := 2 * a.1.val + a.2.val

private abbrev SPhoton {S : FieldSlots N} (C : SlotPairing nf na S) :=
  {a : SLight S // ∃ b, C.1.2 (.inr a) = .inr b ∧ sKey a < sKey b}

private abbrev SLine {S : FieldSlots N} (C : SlotPairing nf na S) :=
  SFermion C ⊕ SPhoton C

private def sTail {S : FieldSlots N} {C : SlotPairing nf na S} (f : SFermion C) :=
  (C.1.1 (.inr f.1)).getRight f.2

private def sHead {S : FieldSlots N} {C : SlotPairing nf na S} (g : SPhoton C) :=
  (C.1.2 (.inr g.1)).getRight (Sum.isRight_iff.mpr (g.2.imp fun _ h => h.1))

private def sEnds {S : FieldSlots N} {C : SlotPairing nf na S} :
    SLine C → Fin N × Fin N
  | .inl f => ((sTail f).1, f.1.1)
  | .inr g => (g.1.1, (sHead g).1)

private def sLabel {S : FieldSlots N} {C : SlotPairing nf na S} :
    SLine C → ℕ
  | .inl f => f.1.1.val
  | .inr g => N + sKey g.1

private def sJoined {S : FieldSlots N} (C : SlotPairing nf na S) (D : Set (SLine C))
    (u w : Fin N) : Prop :=
  ∃ f : SLine C, f ∉ D ∧ (sEnds f = (u, w) ∨ sEnds f = (w, u))

private theorem sEnds_eq (C : Contraction nf na κ) :
    @Line.ends _ _ _ _ C = @sEnds _ _ _ (fieldSlots κ) C := by
  funext f
  cases f <;> rfl

private theorem sJoined_eq (C : Contraction nf na κ) :
    WickModel.Joined C = sJoined (S := fieldSlots κ) C := by
  funext D u w
  unfold WickModel.Joined sJoined
  rw [sEnds_eq]; rfl

private def sOnePI {S : FieldSlots N} (C : SlotPairing nf na S) : Prop :=
  ((∀ i j : Fin nf, C.1.1 (.inl i) ≠ .inl j) ∧
    ∀ i j : Fin na, C.1.2 (.inl i) ≠ .inl j) ∧
  (∀ u w : Fin N, Relation.ReflTransGen (sJoined C ∅) u w) ∧
  ∀ f : SLine C, ¬ ¬ Relation.ReflTransGen (sJoined C {f}) (sEnds f).1 (sEnds f).2

/-- One-particle irreducibility depends only on the pairing of the field slots. -/
theorem slotCast_onePI (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ) :
    IsOnePI (slotCast h C) ↔ IsOnePI C := by
  have eqn {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) :
      IsOnePI C = sOnePI (S := fieldSlots κ) C := by
    unfold IsOnePI ExternalsAttached VerticesConnected IsBridge sOnePI
    rw [sJoined_eq, sEnds_eq]; rfl
  rw [eqn, eqn]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) :
      sOnePI (cast (congrArg (SlotPairing nf na) h) C) ↔ sOnePI C := by
    subst T
    rfl
  exact hh h C

private def sSign {S : FieldSlots N} (C : SlotPairing nf na S) : ℤ :=
  letI := S.decSpin
  (-1) ^ Fintype.card (SSpin S) * (Equiv.Perm.sign C.1.1 : ℤ)

/-- The Wick sign depends only on the fermion fields and their pairing. -/
theorem slotCast_sign (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ) :
    fermionSign (slotCast h C) = fermionSign C := by
  change sSign (S := fieldSlots κ') (slotCast h C) = sSign (S := fieldSlots κ) C
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) :
      sSign (cast (congrArg (SlotPairing nf na) h) C) = sSign C := by
    subst T
    rfl
  exact hh h C

private abbrev SClasses {S : FieldSlots N} (C : SlotPairing nf na S) :=
  Quotient (Equiv.Perm.SameCycle.setoid C.1.1)

private def sClosed {S : FieldSlots N} (C : SlotPairing nf na S) (t : SSpin S) : Bool :=
  decide (∀ i : Fin nf, Quotient.mk (Equiv.Perm.SameCycle.setoid C.1.1) (.inl i) ≠
    Quotient.mk (Equiv.Perm.SameCycle.setoid C.1.1) (.inr t))

/-- The tag of a fermion vertex is present precisely when its permutation cycle is closed. -/
private theorem tag_isSome_iff (C : Contraction nf na κ) (t : Wick.FermionVertex κ) :
    (tag C (.inr t)).isSome = sClosed (S := fieldSlots κ) C t := by
  unfold tag classify orbit sClosed
  split
  · rename_i h
    exact (decide_eq_true h).symm
  · rename_i h
    exact (decide_eq_false h).symm

/-- Whether a fermion field is on a closed loop is unchanged by slot transport. -/
theorem slotCast_closed (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ)
    (t : Wick.FermionVertex κ) :
    (tag (slotCast h C) (.inr (cast (spinSlots_eq h) t))).isSome =
      (tag C (.inr t)).isSome := by
  rw [tag_isSome_iff, tag_isSome_iff]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) (t : SSpin S) :
      sClosed (S := T) (cast (congrArg (SlotPairing nf na) h) C)
        (cast (congrArg SSpin h) t) = sClosed (S := S) C t := by
    subst T
    rfl
  exact hh h C t

private def sChord {S : FieldSlots N} {C : SlotPairing nf na S} (f : SLine C) : Prop :=
  Relation.ReflTransGen (sJoined C {g | sLabel g ≤ sLabel f}) (sEnds f).1 (sEnds f).2

private theorem sLabel_eq (C : Contraction nf na κ) :
    @Line.label _ _ _ _ C = @sLabel _ _ _ (fieldSlots κ) C := by
  funext f
  cases f <;> rfl

private theorem sChord_eq (C : Contraction nf na κ) :
    @IsChord _ _ _ _ C = @sChord _ _ _ (fieldSlots κ) C := by
  funext f
  unfold IsChord sChord
  rw [sJoined_eq, sEnds_eq, sLabel_eq]; rfl

private def sCount {S : FieldSlots N} (C : SlotPairing nf na S) : ℕ :=
  letI := S.decSpin
  (Finset.univ.filter fun f : SLine C => sChord f).card

private def sChordMomentum {S : FieldSlots N} {C : SlotPairing nf na S} {L : ℕ}
    (ℓ : Fin L → Vec) (f : SLine C) : Vec :=
  letI := S.decSpin
  if h : (Finset.univ.filter fun g : SLine C => sChord g ∧ sLabel g < sLabel f).card < L
    then ℓ ⟨_, h⟩ else 0

private def sExternal {S : FieldSlots N} (C : SlotPairing nf na S)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (v : Fin N) : Vec :=
  letI := S.decSpin
  (∑ i, if ∃ t : SSpin S, t.1 = v ∧ C.1.1 (.inr t) = .inl i then pi i else 0)
  + (∑ j, if ∃ a : SLight S, a.1 = v ∧ C.1.2 (.inl j) = .inr a then q j else 0)
  - (∑ i, if ∃ t : SSpin S, t.1 = v ∧ C.1.1 (.inl i) = .inr t then po i else 0)

private def sMomentum {S : FieldSlots N} (C : SlotPairing nf na S) {L : ℕ}
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (ℓ : Fin L → Vec) (f : SLine C) : Vec :=
  letI := S.decSpin
  if sChord f then sChordMomentum ℓ f else
    ∑ v ∈ Finset.univ.filter (fun v => Relation.ReflTransGen
        (sJoined C {g | g = f ∨ sChord g}) (sEnds f).1 v),
      (sExternal C po pi q v
        + ∑ g ∈ Finset.univ.filter (fun g : SLine C => sChord g),
          ((if (sEnds g).2 = v then sChordMomentum ℓ g else 0)
            - (if (sEnds g).1 = v then sChordMomentum ℓ g else 0)))

private theorem sChordMomentum_eq (C : Contraction nf na κ) {L : ℕ}
    (ℓ : Fin L → Vec) :
    @chordMomentum _ _ _ _ _ C ℓ = @sChordMomentum _ _ _ (fieldSlots κ) C L ℓ := by
  funext f
  unfold chordMomentum sChordMomentum
  have he : (Finset.univ.filter fun x : Line C =>
      sChord (S := fieldSlots κ) x ∧ sLabel (S := fieldSlots κ) x <
        sLabel (S := fieldSlots κ) f).card =
      (Finset.univ.filter fun x : SLine (S := fieldSlots κ) C =>
        sChord (S := fieldSlots κ) (C := C) x ∧
        sLabel (S := fieldSlots κ) (C := C) x < sLabel (S := fieldSlots κ) (C := C) f).card := by
    congr
  simp only [sChord_eq, sLabel_eq]
  split_ifs
  · congr 1
    exact Fin.ext he
  · omega
  · omega
  · rfl

private theorem sExternal_eq (C : Contraction nf na κ) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) :
    externalMomentum C po pi q = sExternal (S := fieldSlots κ) C po pi q := by
  unfold externalMomentum sExternal
  rfl

/-- The number of independent loop momenta is unchanged by slot transport. -/
theorem slotCast_count (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ) :
    loopCount (slotCast h C) = loopCount C := by
  have eqn {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) :
      loopCount C = sCount (S := fieldSlots κ) C := by
    unfold loopCount sCount
    rw [sChord_eq]
    congr
  rw [eqn, eqn]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) :
      sCount (cast (congrArg (SlotPairing nf na) h) C) = sCount C := by
    subst T
    rfl
  exact hh h C

/-- The internal lines are the same upon transporting the pairing along equal slots. -/
theorem slotCast_lines (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ) :
    Line C = Line (slotCast h C) := by
  change SLine (S := fieldSlots κ) C = SLine (S := fieldSlots κ') (slotCast h C)
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) :
      SLine C = SLine (cast (congrArg (SlotPairing nf na) h) C) := by
    subst T
    rfl
  exact hh h C

/-- The canonical loop routing is identical on the transported lines. -/
theorem slotCast_momentum (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) {L : ℕ} (ℓ : Fin L → Vec) :
    HEq (lineMomentum₂ C po pi q ℓ) (lineMomentum₂ (slotCast h C) po pi q ℓ) := by
  have eqn {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) :
      lineMomentum₂ C po pi q ℓ = sMomentum (S := fieldSlots κ) C po pi q ℓ := by
    unfold lineMomentum₂ sMomentum
    simp only [sChord_eq, sJoined_eq, sEnds_eq, sChordMomentum_eq, sExternal_eq]
    funext f
    congr
  rw [eqn, eqn]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) :
      HEq (sMomentum C po pi q ℓ)
        (sMomentum (cast (congrArg (SlotPairing nf na) h) C) po pi q ℓ) := by
    subst T
    rfl
  exact hh h C

/-- The frozen vertex factor at a single labelled vertex. -/
def bookVertexFactor {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (C : Contraction nf na κ) (g : Grading κ)
    (pi : Fin nf → Vec) (q : Fin na → Vec)
    (φ : Flavoring F κ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (w : Line C → Vec) (t : Fin N) : ℂ :=
  let f := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
  vertex P D g α β lor f (Φ.mass f) t (psiMomentum₂ C pi w) (photonMomentum₂ C q w)

private abbrev STable (F : Type) {S : FieldSlots N} (C : SlotPairing nf na S) :=
  (SSpin S → F) → (SSpin S → Fin 4) → (SSpin S → Fin 4) →
    (SLight S → Fin 4) → (SLine C → Vec) → Fin N → ℂ

private def sFlavor {F : Type} {S : FieldSlots N} (Φ : Lepton.Flavors F)
    (φ : SSpin S → F) : Fin nf ⊕ SSpin S → F
  | .inl _ => Φ.openLine
  | .inr t => φ t

private def sPreserves {F : Type} {S : FieldSlots N} (Φ : Lepton.Flavors F)
    (C : SlotPairing nf na S) (φ : SSpin S → F) : Prop :=
  ∀ a, sFlavor Φ φ (C.1.1 a) = sFlavor Φ φ a

private abbrev SClosedLoop {S : FieldSlots N} (C : SlotPairing nf na S) :=
  {r : Quotient (Equiv.Perm.SameCycle.setoid C.1.1) //
    ∀ i : Fin nf, Quotient.mk _ (.inl i) ≠ r}

private def sWeight {F : Type} {S : FieldSlots N} (Φ : Lepton.Flavors F)
    (C : SlotPairing nf na S) (φ : SSpin S → F) : ℝ :=
  letI := S.decSpin
  ∏ r : SClosedLoop C, Φ.coeff (sFlavor Φ φ r.1.out)

private def sRaw {F : Type} {S : FieldSlots N} (P : Params) (Φ : Lepton.Flavors F)
    (C : SlotPairing nf na S) (V : STable F C) (φ : SSpin S → F)
    (w : SLine C → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  letI := S.decSpin
  ∑ α : SSpin S → Fin 4, ∑ β : SSpin S → Fin 4, ∑ lor : SLight S → Fin 4,
    (if (∀ i t, C.1.1 (.inl i) = .inr t → α t = a i) ∧
        (∀ t i, C.1.1 (.inr t) = .inl i → β t = b i) ∧
        (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) then 1 else 0) *
      ((∏ t, V φ α β lor w t) *
        (∏ f : SFermion C, (1 / I) *
          QED.OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε (w (.inl f))
            (β f.1) (α (sTail f))) *
        ∏ g : SPhoton C, (1 / I) *
          QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (w (.inr g))
            (lor g.1) (lor (sHead g)))

private def sRegulated {F : Type} [Fintype F] [DecidableEq F] {S : FieldSlots N}
    (P : Params) (Φ : Lepton.Flavors F) (C : SlotPairing nf na S) (V : STable F C)
    (w : SLine C → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  letI := S.decSpin
  ∑ φ ∈ (Finset.univ : Finset (SSpin S → F)).filter (sPreserves Φ C),
    (sWeight Φ C φ : ℂ) * sRaw P Φ C V φ w a b μ

private theorem sRegulated_scale {F : Type} [Fintype F] [DecidableEq F] {S : FieldSlots N}
    (P : Params) (Φ : Lepton.Flavors F) (C : SlotPairing nf na S) (V W : STable F C)
    (w : SLine C → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (v : Fin N) (c : ℂ)
    (hv : ∀ φ α β lor t, W φ α β lor w t =
      if t = v then c * V φ α β lor w t else V φ α β lor w t) :
    sRegulated P Φ C W w a b μ = c * sRegulated P Φ C V w a b μ := by
  unfold sRegulated
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_left_comm c]
  congr 1
  unfold sRaw
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  have hp : (∏ t, W φ α β lor w t) = c * ∏ t, V φ α β lor w t := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    have he : (∏ t ∈ Finset.univ.erase v, W φ α β lor w t) =
        ∏ t ∈ Finset.univ.erase v, V φ α β lor w t :=
      Finset.prod_congr rfl fun t ht => by rw [hv, ite_eq_right (Finset.mem_erase.mp ht).1]
    rw [he, hv, ite_eq_left rfl]
    ring
  rw [hp]
  ring

private theorem sRegulated_eq {F : Type} [Fintype F] [DecidableEq F] (P : Params)
    (Φ : Lepton.Flavors F) (D : Counterterms F) (C : Contraction nf na κ) (g : Grading κ)
    (pi : Fin nf → Vec) (q : Fin na → Vec) (w : Line C → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude P Φ D C g pi q w a b μ =
      sRegulated (S := fieldSlots κ) P Φ C (bookVertexFactor P Φ D C g pi q) w a b μ := by
  unfold Graded.regulatedAmplitude sRegulated
  have ef (φ : Flavoring F κ) :
      @Graded.fermionFlavor _ Φ nf N κ φ = sFlavor (nf := nf) (S := fieldSlots κ) Φ φ := by
    funext t
    cases t <;> rfl
  have ep (φ : Flavoring F κ) :
      Graded.Preserves Φ C φ = sPreserves (S := fieldSlots κ) Φ C φ := by
    unfold Graded.Preserves sPreserves
    rw [ef]
  have ew (φ : Flavoring F κ) :
      Graded.loopWeight Φ C φ = sWeight (S := fieldSlots κ) Φ C φ := by
    unfold Graded.loopWeight sWeight
    rw [ef]
  simp only [ep, ew]
  refine Finset.sum_congr rfl fun φ _ => congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude sRaw bookVertexFactor vertex
  rfl

/-- If corresponding vertex factors agree except for a common multiple at one vertex,
the regulated amplitude is multiplied by that same constant. -/
theorem slotCast_amplitude {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ)
    (g : Grading κ) (g' : Grading κ') (pi : Fin nf → Vec) (q : Fin na → Vec)
    (w : Line C → Vec) (w' : Line (slotCast h C) → Vec) (hw : HEq w w')
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (v : Fin N) (c : ℂ)
    (hv : ∀ (φ : Flavoring F κ) (φ' : Flavoring F κ')
      (α β : Wick.FermionVertex κ → Fin 4) (α' β' : Wick.FermionVertex κ' → Fin 4)
      (lor : Wick.PhotonSlot κ → Fin 4) (lor' : Wick.PhotonSlot κ' → Fin 4),
      HEq φ φ' → HEq α α' → HEq β β' → HEq lor lor' →
      ∀ t, bookVertexFactor P Φ D (slotCast h C) g' pi q φ' α' β' lor' w' t =
        if t = v then c * bookVertexFactor P Φ D C g pi q φ α β lor w t
        else bookVertexFactor P Φ D C g pi q φ α β lor w t) :
    Graded.regulatedAmplitude P Φ D (slotCast h C) g' pi q w' a b μ =
      c * Graded.regulatedAmplitude P Φ D C g pi q w a b μ := by
  rw [sRegulated_eq, sRegulated_eq]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S)
      (V : STable F C) (W : STable F (cast (congrArg (SlotPairing nf na) h) C))
      (w : SLine C → Vec) (w' : SLine (cast (congrArg (SlotPairing nf na) h) C) → Vec)
      (hw : HEq w w')
      (hv : ∀ (φ : SSpin S → F) (φ' : SSpin T → F) (α β : SSpin S → Fin 4)
        (α' β' : SSpin T → Fin 4) (lor : SLight S → Fin 4) (lor' : SLight T → Fin 4),
        HEq φ φ' → HEq α α' → HEq β β' → HEq lor lor' →
        ∀ t, W φ' α' β' lor' w' t =
          if t = v then c * V φ α β lor w t else V φ α β lor w t) :
      sRegulated P Φ (cast (congrArg (SlotPairing nf na) h) C) W w' a b μ =
        c * sRegulated P Φ C V w a b μ := by
    subst T
    cases hw
    exact sRegulated_scale P Φ C V W w a b μ v c
      (fun φ α β lor t => hv φ φ α β α β lor lor HEq.rfl HEq.rfl HEq.rfl HEq.rfl t)
  exact hh h C _ _ w w' hw hv

/-- Transport does not change the vertex label of a fermion field. -/
theorem spinCast_val (h : fieldSlots κ = fieldSlots κ') (t : Wick.FermionVertex κ) :
    (cast (spinSlots_eq h) t).1 = t.1 := by
  have hh {S T : FieldSlots N} (h : S = T) (t : SSpin S) :
      (cast (congrArg SSpin h) t).1 = t.1 := by
    subst T
    rfl
  exact hh h t

/-- Transport does not change the vertex label of a photon field. -/
theorem lightCast_val (h : fieldSlots κ = fieldSlots κ') (t : Wick.PhotonSlot κ) :
    (cast (lightSlots_eq h) t).1 = t.1 := by
  have hh {S T : FieldSlots N} (h : S = T) (t : SLight S) :
      (cast (congrArg SLight h) t).1 = t.1 := by
    subst T
    rfl
  exact hh h t

/-- The pairing of each external photon with its vertex field is preserved by transport. -/
theorem slotCast_photon (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ)
    (j : Fin na) (s : Wick.PhotonSlot κ) :
    (slotCast h C).1.2 (.inl j) = .inr (cast (lightSlots_eq h) s) ↔
      C.1.2 (.inl j) = .inr s := by
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S) (s : SLight S) :
      (cast (congrArg (SlotPairing nf na) h) C).1.2 (.inl j) =
        .inr (cast (congrArg SLight h) s) ↔ C.1.2 (.inl j) = .inr s := by
    subst T
    rfl
  exact hh h C s

/-- A transported fermion-field function takes the same value at the same vertex label. -/
theorem spinSlot_read {X : Type} (h : fieldSlots κ = fieldSlots κ') (t : Fin N)
    (ht : κ t ≠ .photonCt) (ht' : κ' t ≠ .photonCt)
    (f : Wick.FermionVertex κ → X) (f' : Wick.FermionVertex κ' → X) (hf : HEq f f') :
    f ⟨t, ht⟩ = f' ⟨t, ht'⟩ := by
  have hh {S T : FieldSlots N} (h : S = T) (ht : S.spin t) (ht' : T.spin t)
      (f : SSpin S → X) (f' : SSpin T → X) (hf : HEq f f') :
      f ⟨t, ht⟩ = f' ⟨t, ht'⟩ := by
    subst T
    cases hf
    rfl
  exact hh h ht ht' f f' hf

/-- A transported photon-field function takes the same value at the same vertex and
photon slot numbers. -/
theorem lightSlot_read {X : Type} (h : fieldSlots κ = fieldSlots κ') (t : Fin N)
    (i : Fin (κ t).photonSlots) (i' : Fin (κ' t).photonSlots) (hi : i.val = i'.val)
    (f : Wick.PhotonSlot κ → X) (f' : Wick.PhotonSlot κ' → X) (hf : HEq f f') :
    f ⟨t, i⟩ = f' ⟨t, i'⟩ := by
  have hh {S T : FieldSlots N} (h : S = T) (i : Fin (S.light t)) (i' : Fin (T.light t))
      (hi : i.val = i'.val) (f : SLight S → X) (f' : SLight T → X) (hf : HEq f f') :
      f ⟨t, i⟩ = f' ⟨t, i'⟩ := by
    subst T
    cases hf
    rw [Fin.ext hi]
  exact hh h i i' hi f f' hf

private def sPsi {S : FieldSlots N} (C : SlotPairing nf na S) (pi : Fin nf → Vec)
    (w : SLine C → Vec) (t : SSpin S) : Vec :=
  match h : C.1.1 (.inr t) with
  | .inl i => pi i
  | .inr _ => w (.inl ⟨t, by simp [h]⟩)

private def sPhotonMomentum {S : FieldSlots N} (C : SlotPairing nf na S)
    (q : Fin na → Vec) (w : SLine C → Vec) (a : SLight S) : Vec :=
  letI := S.decSpin
  (∑ j, if C.1.2 (.inl j) = .inr a then q j else 0) +
    ∑ g : SPhoton C, ((if sHead g = a then w (.inr g) else 0)
      - (if g.1 = a then w (.inr g) else 0))

/-- Fermion momenta at the vertices are preserved by transporting the line momenta. -/
theorem slotCast_psi (h : fieldSlots κ = fieldSlots κ') (C : Contraction nf na κ)
    (pi : Fin nf → Vec) (w : Line C → Vec) (w' : Line (slotCast h C) → Vec)
    (hw : HEq w w') :
    HEq (psiMomentum₂ C pi w) (psiMomentum₂ (slotCast h C) pi w') := by
  have he {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (w : Line C → Vec) :
      psiMomentum₂ C pi w = sPsi (S := fieldSlots κ) C pi w := by
    funext t
    unfold psiMomentum₂ sPsi
    split <;> split <;> rename_i h₁ h₂ <;> first | rfl | simp_all
  rw [he, he]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S)
      (w : SLine C → Vec) (w' : SLine (cast (congrArg (SlotPairing nf na) h) C) → Vec)
      (hw : HEq w w') :
      HEq (sPsi C pi w) (sPsi (cast (congrArg (SlotPairing nf na) h) C) pi w') := by
    subst T
    cases hw
    rfl
  exact hh h C w w' hw

/-- Photon momenta at the vertices are preserved by transporting the line momenta. -/
theorem slotCast_photonMomentum (h : fieldSlots κ = fieldSlots κ')
    (C : Contraction nf na κ) (q : Fin na → Vec)
    (w : Line C → Vec) (w' : Line (slotCast h C) → Vec) (hw : HEq w w') :
    HEq (photonMomentum₂ C q w) (photonMomentum₂ (slotCast h C) q w') := by
  have he {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (w : Line C → Vec) :
      photonMomentum₂ C q w = sPhotonMomentum (S := fieldSlots κ) C q w := by
    rfl
  rw [he, he]
  have hh {S T : FieldSlots N} (h : S = T) (C : SlotPairing nf na S)
      (w : SLine C → Vec) (w' : SLine (cast (congrArg (SlotPairing nf na) h) C) → Vec)
      (hw : HEq w w') :
      HEq (sPhotonMomentum C q w)
        (sPhotonMomentum (cast (congrArg (SlotPairing nf na) h) C) q w') := by
    subst T
    cases hw
    rfl
  exact hh h C w w' hw

end

end QED.Textbook.Insertion

end
