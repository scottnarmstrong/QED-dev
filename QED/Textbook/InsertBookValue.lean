/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertBookShape
public import QED.Textbook.InsertBookGrade

/-!
# The amplitude of a promoted gauge vertex
-/

@[expose] public section

open Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.ChainProof.RepsIntBB QED.TwoLoop
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Replacing an ordinary vertex by a gauge counterterm leaves its field slots unchanged. -/
theorem promote_slots (v : Fin N) (hv : κ v = .gauge) :
    fieldSlots κ = fieldSlots (changeKind κ v .gaugeCt) := by
  apply FieldSlots.ext'
  · funext t
    by_cases ht : t = v
    · subst t
      change (κ v ≠ .photonCt) = (changeKind κ v .gaugeCt v ≠ .photonCt)
      simp [hv]
    · change (κ t ≠ .photonCt) = (changeKind κ v .gaugeCt t ≠ .photonCt)
      rw [changeKind_away _ _ ht]
  · funext t
    by_cases ht : t = v
    · subst t
      change (κ v).photonSlots = (changeKind κ v .gaugeCt v).photonSlots
      simp [hv, Wick.VertexKind.photonSlots]
    · change (κ t).photonSlots = (changeKind κ v .gaugeCt t).photonSlots
      rw [changeKind_away _ _ ht]

private theorem vertexFactor_gauge
    (t : Fin N) (ht : κ t = .gauge) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q t =
      I * e * QED.Dirac.gamma (lor ⟨t, ⟨0, by simp [ht, Wick.VertexKind.photonSlots]⟩⟩)
        (α ⟨t, by simp [ht]⟩) (β ⟨t, by simp [ht]⟩) := by
  unfold Wick.vertexFactor
  split <;> rename_i hh <;> first | rfl | cases ht.symm.trans hh

private theorem vertexFactor_gaugeCt
    (t : Fin N) (ht : κ t = .gaugeCt) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q t =
      I * ((d₁ * e : ℝ) : ℂ) *
        QED.Dirac.gamma (lor ⟨t, ⟨0, by simp [ht, Wick.VertexKind.photonSlots]⟩⟩)
          (α ⟨t, by simp [ht]⟩) (β ⟨t, by simp [ht]⟩) := by
  unfold Wick.vertexFactor
  split <;> rename_i hh <;> first | rfl | cases ht.symm.trans hh

private theorem vertexFactor_fermionCt
    (t : Fin N) (ht : κ t = .fermionCt) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q t =
      -I * (((d₂ : ℂ) • QED.Dirac.slash (p ⟨t, by simp [ht]⟩) +
        ((dm * m : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
        (α ⟨t, by simp [ht]⟩) (β ⟨t, by simp [ht]⟩)) := by
  unfold Wick.vertexFactor
  split <;> rename_i hh <;> first | rfl | cases ht.symm.trans hh

private theorem vertexFactor_photonCt
    (t : Fin N) (ht : κ t = .photonCt) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q t =
      let k := q ⟨t, ⟨0, by simp [ht, Wick.VertexKind.photonSlots]⟩⟩
      let μ := lor ⟨t, ⟨0, by simp [ht, Wick.VertexKind.photonSlots]⟩⟩
      let ν := lor ⟨t, ⟨1, by simp [ht, Wick.VertexKind.photonSlots]⟩⟩;
      -(I / 2) * ((d₃ * (QED.Minkowski.dot k k * QED.Minkowski.metric μ ν -
        k μ * k ν) : ℝ) : ℂ) := by
  unfold Wick.vertexFactor
  split <;> rename_i hh <;> first | rfl | cases ht.symm.trans hh

private theorem vertexFactor_same (h : fieldSlots κ = fieldSlots κ') (t : Fin N)
    (ht : κ t = κ' t) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (α' β' : Wick.FermionVertex κ' → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (lor' : Wick.PhotonSlot κ' → Fin 4)
    (p : Wick.FermionVertex κ → Vec) (p' : Wick.FermionVertex κ' → Vec)
    (q : Wick.PhotonSlot κ → Vec) (q' : Wick.PhotonSlot κ' → Vec)
    (ha : HEq α α') (hb : HEq β β') (hl : HEq lor lor') (hp : HEq p p') (hq : HEq q q') :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q t =
      Wick.vertexFactor e d₁ d₂ dm d₃ m α' β' lor' p' q' t := by
  cases hk : κ t
  · have hk' := ht.symm.trans hk
    rw [vertexFactor_gauge t hk, vertexFactor_gauge t hk']
    rw [spinSlot_read h t _ _ α α' ha, spinSlot_read h t _ _ β β' hb,
      lightSlot_read h t ⟨0, by simp [hk, Wick.VertexKind.photonSlots]⟩
        ⟨0, by simp [hk', Wick.VertexKind.photonSlots]⟩ rfl lor lor' hl]
  · have hk' := ht.symm.trans hk
    rw [vertexFactor_gaugeCt t hk, vertexFactor_gaugeCt t hk']
    rw [spinSlot_read h t _ _ α α' ha, spinSlot_read h t _ _ β β' hb,
      lightSlot_read h t ⟨0, by simp [hk, Wick.VertexKind.photonSlots]⟩
        ⟨0, by simp [hk', Wick.VertexKind.photonSlots]⟩ rfl lor lor' hl]
  · have hk' := ht.symm.trans hk
    rw [vertexFactor_fermionCt t hk, vertexFactor_fermionCt t hk']
    rw [spinSlot_read h t _ _ α α' ha, spinSlot_read h t _ _ β β' hb,
      spinSlot_read h t _ _ p p' hp]
  · have hk' := ht.symm.trans hk
    rw [vertexFactor_photonCt t hk, vertexFactor_photonCt t hk']
    dsimp only
    rw [lightSlot_read h t ⟨0, by simp [hk, Wick.VertexKind.photonSlots]⟩
        ⟨0, by simp [hk', Wick.VertexKind.photonSlots]⟩ rfl lor lor' hl,
      lightSlot_read h t ⟨1, by simp [hk, Wick.VertexKind.photonSlots]⟩
        ⟨1, by simp [hk', Wick.VertexKind.photonSlots]⟩ rfl lor lor' hl,
      lightSlot_read h t ⟨0, by simp [hk, Wick.VertexKind.photonSlots]⟩
        ⟨0, by simp [hk', Wick.VertexKind.photonSlots]⟩ rfl q q' hq]

omit [Fintype F] [DecidableEq F] in
private theorem vertex_flavour_same (h : fieldSlots κ = fieldSlots κ') (t : Fin N)
    (ht : κ t = κ' t) (Φ : Lepton.Flavors F)
    (φ : Flavoring F κ) (φ' : Flavoring F κ') (hf : HEq φ φ') :
    (if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩) =
      (if h : κ' t = .photonCt then Φ.openLine else φ' ⟨t, h⟩) := by
  by_cases hh : κ t = .photonCt
  · rw [dite_eq_left hh, dite_eq_left (ht.symm.trans hh)]
  · have hh' : κ' t ≠ .photonCt := fun e => hh (ht.trans e)
    rw [dite_eq_right hh, dite_eq_right hh']
    exact spinSlot_read h t hh hh' φ φ' hf

omit [Fintype F] [DecidableEq F] in
private theorem promoted_vertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (v : Fin N) (hv : κ v = .gauge) (k : ℕ)
    (pi : Fin nf → Vec) (q : Fin na → Vec)
    (φ : Flavoring F κ) (φ' : Flavoring F (changeKind κ v .gaugeCt))
    (α β : Wick.FermionVertex κ → Fin 4)
    (α' β' : Wick.FermionVertex (changeKind κ v .gaugeCt) → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4)
    (lor' : Wick.PhotonSlot (changeKind κ v .gaugeCt) → Fin 4)
    (w : Line C → Vec) (w' : Line (slotCast (promote_slots v hv) C) → Vec)
    (hw : HEq w w') (hf : HEq φ φ') (ha : HEq α α') (hb : HEq β β') (hl : HEq lor lor')
    (hd : ∀ f, D.d₁ f k = D.d₁ Φ.openLine k) (t : Fin N) :
    bookVertexFactor P Φ D (slotCast (promote_slots v hv) C)
        (changeGrade g v .gaugeCt k) pi q φ' α' β' lor' w' t =
      if t = v then ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        bookVertexFactor P Φ D C g pi q φ α β lor w t
      else bookVertexFactor P Φ D C g pi q φ α β lor w t := by
  let h := promote_slots v hv
  by_cases ht : t = v
  · subst t
    rw [ite_eq_left rfl]
    unfold bookVertexFactor vertex
    dsimp only
    rw [vertexFactor_gaugeCt v (changeKind_at κ v .gaugeCt), vertexFactor_gauge v hv]
    have hlevel : level (changeGrade g v .gaugeCt k) v = k := by
      simp [changeGrade_at]
    rw [hlevel, hd]
    push_cast
    rw [← spinSlot_read h v (by simp [hv]) (by simp) α α' ha,
      ← spinSlot_read h v (by simp [hv]) (by simp) β β' hb,
      ← lightSlot_read h v ⟨0, by simp [hv, Wick.VertexKind.photonSlots]⟩
        ⟨0, by simp [Wick.VertexKind.photonSlots]⟩ rfl lor lor' hl]
    ring
  · rw [ite_eq_right ht]
    unfold bookVertexFactor vertex
    dsimp only
    rw [changeGrade_away g .gaugeCt k ht]
    have hk := (changeKind_away κ .gaugeCt ht).symm
    rw [← vertex_flavour_same h t hk Φ φ φ' hf]
    symm
    exact vertexFactor_same h t hk _ _ _ _ _ _ α β α' β' lor lor' _ _ _ _ ha hb hl
      (slotCast_psi h C pi w w' hw) (slotCast_photonMomentum h C q w w' hw)

/-- Replacing the marked ordinary vertex by a level-k gauge counterterm multiplies the
frozen contraction value by its shared vertex counterterm coefficient, at any prescription. -/
theorem promoted_value (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (v : Fin N) (hv : κ v = .gauge) (k : ℕ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (hd : ∀ f, D.d₁ f k = D.d₁ Φ.openLine k) :
    Graded.contractionValue P Φ D (slotCast (promote_slots v hv) C)
        (changeGrade g v .gaugeCt k) po pi q a b μ =
      ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        Graded.contractionValue P Φ D C g po pi q a b μ := by
  let h := promote_slots v hv
  unfold Graded.contractionValue
  rw [slotCast_count h C, ← QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_const_mul]
  congr 1
  funext ℓ
  have hw := slotCast_momentum h C po pi q ℓ
  have ha := slotCast_amplitude P Φ D h C g (changeGrade g v .gaugeCt k) pi q
    _ _ hw a b μ v ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ)
    (fun φ φ' α β α' β' lor lor' hf ha hb hl t =>
      promoted_vertex P Φ D C g v hv k pi q φ φ' α β α' β' lor lor' _ _ hw hf ha hb hl hd t)
  rw [ha]
  ring

/-- Under the block and clearance hypotheses the promoted contraction has the same
prescription limit times the shared gauge counterterm coefficient. -/
theorem promoted_limit (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf (na + 1) κ) (g : Grading κ) (v : Fin N) (hv : κ v = .gauge)
    (K k : ℕ) (po pi : Fin nf → Vec) (q : Fin (na + 1) → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin (na + 1) → Fin 4) (rep : F → F)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 2 * (k + 1)) / 2))
    (hU : Unshifted P Φ nf (na + 1) K po pi q)
    (hU' : Unshifted P Φ nf (na + 1) (K + 2 * (k + 1)) po pi q)
    (hd : ∀ f, D.d₁ f k = D.d₁ Φ.openLine k) (hc : IsOnePI C) (hg : gradedOrder κ g = K) :
    limitValue P Φ D (slotCast (promote_slots v hv) C)
        (changeGrade g v .gaugeCt k) po pi q a b μ =
      ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        limitValue P Φ D C g po pi q a b μ := by
  let B := slotCast (promote_slots v hv) C
  let g' := changeGrade g v .gaugeCt k
  have hc' : IsOnePI B := (slotCast_onePI _ C).2 hc
  have hg' : gradedOrder (changeKind κ v .gaugeCt) g' = K + 2 * (k + 1) := by
    rw [show g' = changeGrade g v .gaugeCt k from rfl, promote_order g v hv, hg]
  have h₁ := limitValue_tendsto (P := P) a b μ hB
    (hD.blocked (show gradedOrder κ g < 2 * ((K + 2 * (k + 1)) / 2 + 1) by omega))
    (External.of_one hc (by omega)) ⟨0, hU C g hc hg⟩
  have h₂ := limitValue_tendsto (P := P) a b μ hB
    (hD.blocked (show gradedOrder (changeKind κ v .gaugeCt) g' <
      2 * ((K + 2 * (k + 1)) / 2 + 1) by omega))
    (External.of_one hc' (by omega)) ⟨0, hU' B g' hc' hg'⟩
  have h₃ := h₁.const_mul (((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ))
  refine tendsto_nhds_unique h₂ (h₃.congr fun ε => ?_)
  exact (promoted_value {P with ε} Φ D C g v hv k po pi q a b μ hd).symm

end

end QED.Textbook.Insertion

end
