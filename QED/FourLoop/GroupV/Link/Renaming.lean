/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# Renaming the photons of a word
-/

@[expose] public section


namespace QED.FourLoop.GroupV.Link

noncomputable section

section

open MeasureTheory

open QED.OrderNine (Momentum)

open QED.WickModel (Params)

open QED.ThreeLoopD.SetDTrace (sdTraceMetricSign)

open QED.ThreeLoopE.SetETrace (SeCtDual)

open scoped Classical

variable {u v : PlacedWord} {π : Equiv.Perm Photon}

/-- Membership in the loop labels is transported by the relabeling. -/
private theorem tag_mem (hw : v.w = u.w.map π) (l : Photon) :
    l ∈ u.photons ↔ π l ∈ v.photons := by
  simp only [PlacedWord.photons, hw, List.mem_toFinset]
  exact (List.mem_map_of_injective π.injective).symm

/-- The permutation restricts to an equivalence of the loop labels. -/
private def tagEquiv (hw : v.w = u.w.map π) : ↥u.photons ≃ ↥v.photons :=
  π.subtypeEquiv (tag_mem hw)

/-- Marking a word commutes with relabeling its loop letters. -/
private theorem pts_map (hw : v.w = u.w.map π) (hp : v.p = u.p) :
    v.sites = u.sites.map (Option.map π) := by
  simp only [PlacedWord.sites, hw, hp]
  cases u.p <;>
    simp only [markedWord, List.map_append, List.map_cons, List.map_nil, List.map_map,
      ← List.map_take, ← List.map_drop, Function.comp_def, Option.map_some, Option.map_none]

/-- The two marked words have the same site positions. -/
private theorem pts_length (hw : v.w = u.w.map π) (hp : v.p = u.p) :
    u.sites.length = v.sites.length := by
  rw [pts_map hw hp, List.length_map]

/-- A site in the relabeled word carries the relabeling of its original letter. -/
private theorem pts_get (hw : v.w = u.w.map π) (hp : v.p = u.p)
    (i : Fin u.sites.length) :
    v.sites.get (i.cast (pts_length hw hp)) = Option.map π (u.sites.get i) := by
  simp only [List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem_of_eq (pts_map hw hp), List.getElem_map]

/-- Relabeling preserves the cut between the two groups of sites. -/
private theorem cut_eq (hw : v.w = u.w.map π) (hp : v.p = u.p) : v.cut = u.cut := by
  simp only [PlacedWord.cut, hp, ← pts_length hw hp]

/-- Transport exponent assignments along the equality of site counts. -/
private def powersEquiv (h : u.sites.length = v.sites.length) : u.Insertions ≃ v.Insertions :=
  Equiv.piCongrLeft (fun _ => Fin 5) (finCongr h)

/-- Corresponding sites carry the same exponent. -/
private theorem powersEquiv_apply (h : u.sites.length = v.sites.length)
    (a : u.Insertions) (i : Fin u.sites.length) : powersEquiv h a (finCongr h i) = a i :=
  Equiv.piCongrLeft_apply_apply (fun _ => Fin 5) (finCongr h) a i

/-- The conditions for the mass insertions do not change under renaming. -/
private theorem jets_mem (h : u.sites.length = v.sites.length) (hc : v.cut = u.cut)
    (j k : ℕ) (a : u.Insertions) : a ∈ u.massOrders j k ↔ powersEquiv h a ∈ v.massOrders j k := by
  simp only [PlacedWord.massOrders, Reference.massOrders, Finset.mem_filter, Finset.mem_univ,
      true_and, hc]
  have last_eq : (∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → a i = 0) ↔
      ∀ i : Fin v.sites.length, i.val + 1 = v.sites.length → powersEquiv h a i = 0 := by
    refine (finCongr h).forall_congr ?_
    intro i
    simp only [finCongr_apply_coe, powersEquiv_apply, ← h]
  have sum_eq (p : ℕ → Prop) [DecidablePred p] :
      (∑ i : Fin u.sites.length, if p i.val then (a i).val else 0) =
        ∑ i : Fin v.sites.length, if p i.val then (powersEquiv h a i).val else 0 := by
    refine Fintype.sum_equiv (finCongr h) _ _ ?_
    intro i
    simp only [finCongr_apply_coe, powersEquiv_apply]
  rw [last_eq, sum_eq (fun n => n < u.cut), sum_eq (fun n => u.cut ≤ n)]

/-- Permute the momentum coordinates along with their labels. -/
private def loopEquiv (hw : v.w = u.w.map π) : Reference.PhotonMomenta u.w ≃ᵐ
    Reference.PhotonMomenta v.w :=
  MeasurableEquiv.piCongrLeft (fun _ => Momentum) (tagEquiv hw)

/-- Corresponding loop coordinates carry the same momentum. -/
private theorem loopEquiv_apply (hw : v.w = u.w.map π) (x : Reference.PhotonMomenta u.w) (l :
    ↥u.photons) :
    loopEquiv hw x (tagEquiv hw l) = x l :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) (tagEquiv hw) x l

/-- The contour shift commutes with transport of a loop coordinate. -/
private theorem moved_eq (hw : v.w = u.w.map π) (b : ℝ) (x : Reference.PhotonMomenta u.w) (l :
    ↥u.photons) :
    shiftedMomenta u.w b x l = shiftedMomenta v.w b (loopEquiv hw x) (tagEquiv hw l) := by
  have hu : l.val ∈ u.w.toFinset := l.property
  have hv : (tagEquiv hw l).val ∈ v.w.toFinset := (tagEquiv hw l).property
  simp only [shiftedMomenta, dite_eq_left hu, dite_eq_left hv]
  exact congrArg (shiftedBy b) (loopEquiv_apply hw x l).symm

/-- A prefix contains equally many occurrences of each corresponding label. -/
private theorem prefix_count (hw : v.w = u.w.map π) (hp : v.p = u.p) (n : ℕ) (l : ↥u.photons) :
    (v.sites.take n).count (some (tagEquiv hw l).val) = (u.sites.take n).count (some l.val) := by
  rw [pts_map hw hp, ← List.map_take]
  exact List.count_map_of_injective _ (Option.map π) π.optionCongr.injective (some l.val)

/-- The momentum of each line is invariant under the permutation of the loop momenta. -/
private theorem mom_eq (hw : v.w = u.w.map π) (hp : v.p = u.p) (z : ℝ)
    (ξ ξ' : Photon → Reference.ComplexMomentum) (hξ : ∀ l : ↥u.photons, ξ l =
        ξ' (tagEquiv hw l)) (i : ℕ) :
    lineMomentum u z ξ i = lineMomentum v z ξ' i := by
  unfold lineMomentum
  congr 1
  refine Fintype.sum_equiv (tagEquiv hw) _ _ ?_
  intro l
  rw [prefix_count hw hp, hξ l]

/-- Reindex the Lorentz sum while preserving the ordered product at its sites. -/
private theorem matrix_eq (hw : v.w = u.w.map π) (hp : v.p = u.p) (z : ℝ)
    (ξ ξ' : Photon → Reference.ComplexMomentum) (hξ : ∀ l : ↥u.photons, ξ l = ξ' (tagEquiv hw l))
    (V : ℕ → ℂ) (Y : LineFactor) (b : Fin 3) (μ : Fin 4) :
    lineMatrix u z ξ V Y b μ = lineMatrix v z ξ' V Y b μ := by
  symm
  unfold lineMatrix
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (tagEquiv hw)).symm _ _ ?_
  intro r
  simp only [Equiv.piCongrLeft_symm_apply]
  rw [(tagEquiv hw).prod_comp (fun l => sdTraceMetricSign (r l))]
  congr 1
  apply congrArg (fun factors : List SeCtDual => factors.reverse.prod)
  rw [List.ofFn_congr (pts_length hw hp).symm]
  congr 1
  funext i
  have eta_eq : transferCoeff v i.val = transferCoeff u i.val := by simp only [transferCoeff, hp,
      cut_eq hw hp]
  simp only [Fin.val_cast, pts_get hw hp, ← pts_length hw hp, eta_eq,
    ← mom_eq hw hp z ξ ξ' hξ]
  cases u.sites.get i with
  | none => rfl
  | some l =>
    by_cases hl : l ∈ u.photons
    · simp only [Option.map_some, dite_eq_left hl, dite_eq_left ((tag_mem hw l).mp hl)]
      rfl
    · simp only [Option.map_some, dite_eq_right hl, dite_eq_right (mt (tag_mem hw l).mpr hl)]

/-- The factors of the lines agree for corresponding numbers of insertions. -/
private theorem baseGap_eq (h : u.sites.length = v.sites.length) (a : u.Insertions) :
    bareLine u a = bareLine v (powersEquiv h a) := by
  funext i p c b
  by_cases hi : i < u.sites.length
  · have hi' : i < v.sites.length := h ▸ hi
    have ha : powersEquiv h a ⟨i, hi'⟩ = a ⟨i, hi⟩ := powersEquiv_apply h a ⟨i, hi⟩
    simp only [bareLine, dite_eq_left hi, dite_eq_left hi', ha]
  · have hi' : ¬i < v.sites.length := by rwa [← h]
    simp only [bareLine, dite_eq_right hi, dite_eq_right hi']

/-- The spin projection commutes with relabeling the underlying matrix. -/
private theorem spin_eq (hw : v.w = u.w.map π) (hp : v.p = u.p) (q : Projection)
    (a : u.Insertions) (z b : ℝ) (x : Reference.PhotonMomenta u.w) :
    spinFactor q u a z b x = spinFactor q v (powersEquiv (pts_length hw hp) a) z b (loopEquiv hw x)
        := by
  unfold spinFactor
  congr 1
  funext s μ
  rw [← baseGap_eq (pts_length hw hp) a]
  exact matrix_eq hw hp z _ _ (moved_eq hw b x) 1 _ s μ

/-- The photon factor is a product over the permuted loop coordinates. -/
private theorem photons_eq (hw : v.w = u.w.map π) (P : Params) (x : Reference.PhotonMomenta u.w) :
    regulatedPhotons P u x = regulatedPhotons P v (loopEquiv hw x) := by
  unfold regulatedPhotons photonWeight
  refine Fintype.prod_equiv (tagEquiv hw) _ _ ?_
  intro l
  simp only [loopEquiv_apply]

/-- The permutation of the loop momenta preserves the measure, so the integrals agree. -/
private theorem atom_eq (hw : v.w = u.w.map π) (hp : v.p = u.p) (P : Params) (q : Projection)
    (z : ℝ) (a : u.Insertions) :
    bareValue P q z u a = bareValue P q z v (powersEquiv (pts_length hw hp) a) := by
  unfold bareValue
  calc
    _ = ∫ x : Reference.PhotonMomenta u.w, bareIntegrand P q z v (powersEquiv (pts_length hw hp) a)
        (loopEquiv hw x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        unfold bareIntegrand
        rw [photons_eq hw P x, spin_eq hw hp q a z (contourShift P) x]
    _ = _ := (volume_measurePreserving_piCongrLeft (fun _ => Momentum) (tagEquiv
        hw)).integral_comp' _

/-- A renaming of the photons does not change the value of a placed word: the places of the mass
insertions correspond, and so do the values; from the statements it depends on. -/
theorem bareValue_rename_of : IntegrableJointIntegrand → BareValueRename := by
  intro _ P _ q u v _ _ π hw hp j k _ z _
  refine Finset.sum_equiv (powersEquiv (pts_length hw hp))
    (jets_mem (pts_length hw hp) (cut_eq hw hp) j k) ?_
  intro a _
  exact atom_eq hw hp P q z a

end

end

end QED.FourLoop.GroupV.Link
