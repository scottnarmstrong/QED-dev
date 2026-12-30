/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertRelabel
public import QED.Textbook.InsertGrading

/-!
# Relabelling a pole-clearing contour
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.TwoLoop.JointIntegralInvariance
open QED.GradedProof.X0 QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- The presence of a closed fermion cycle is unchanged by arbitrary relabelling. -/
theorem ordinaryTag_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf na κ) (t : Wick.FermionVertex κ) :
    (tag (relabelK π hκ C) (.inr (fvMap π hκ t))).isSome =
      (tag C (.inr t)).isSome := by
  have hh : (∀ i : Fin nf, orbit (relabelK π hκ C) (.inl i) ≠
      orbit (relabelK π hκ C) (.inr (fvMap π hκ t))) ↔
      (∀ i : Fin nf, orbit C (.inl i) ≠ orbit C (.inr t)) := by
    refine forall_congr' fun i => not_congr ?_
    exact ⟨fun h => Quotient.sound ((sameCycle_relabelK_iff π hκ C
      (.inl i) (.inr t)).mpr (Quotient.exact h)),
      fun h => Quotient.sound ((sameCycle_relabelK_iff π hκ C
        (.inl i) (.inr t)).mp (Quotient.exact h))⟩
  unfold tag classify
  by_cases h : ∀ i : Fin nf, orbit C (.inl i) ≠ orbit C (.inr t)
  · rw [dite_eq_left h, dite_eq_left (hh.mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun h' => h (hh.mp h'))]
    rfl

private theorem carried_relabel {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf na κ) (i : Line C) (m : ℝ) :
    Carried P Φ ((relabelCorrK π hκ C).line i) m ↔ Carried P Φ i m := by
  rcases i with f | u
  · change (∃ x, (cycleOf (fermionLineEquivK π hκ C f) = none → x = Φ.openLine) ∧
        Φ.mass x = m) ↔ ∃ x, (cycleOf f = none → x = Φ.openLine) ∧ Φ.mass x = m
    have hh : cycleOf (fermionLineEquivK π hκ C f) = none ↔ cycleOf f = none := by
      have ht : (cycleOf (fermionLineEquivK π hκ C f)).isSome =
          (cycleOf f).isSome := ordinaryTag_relabel π hκ C f.1
      cases h₁ : cycleOf (fermionLineEquivK π hκ C f) <;>
        cases h₂ : cycleOf f <;> simp_all
    simp only [hh]
  · rfl

private theorem momentum_at {L : ℕ} (r : Row L) (q : Vec) (t : Times L) (v : Spaces L) :
    momentum r q (fun j => Fin.cons (t j) (v j)) =
      Fin.cons (offset r q (fun _ => t) v) (reading r v + Fin.tail q) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;>
    simp [momentum, offset, reading, Finset.sum_apply, Fin.tail]

private theorem lineMomentum_cast {L L' : ℕ} (h : L' = L)
    (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (x : Loops L) (i : Line C) :
    lineMomentum₂ C po pi q x i =
      lineMomentum₂ C po pi q (fun j : Fin L' => x (Fin.cast h j)) i := by
  subst L'
  rfl

private theorem gap_transport {L L' : ℕ} (r : Row L) (r' : Row L')
    (q q' : Vec) (s : Times L) (s' : Times L') (m δ : ℝ) (rev : Bool)
    (hg : Gap r q (fun _ => s) m δ)
    (h : ∀ v' : Spaces L', ∃ v : Spaces L,
      offset r' q' (fun _ => s') v' =
        (if rev then -offset r q (fun _ => s) v else offset r q (fun _ => s) v) ∧
      reading r' v' + Fin.tail q' =
        (if rev then -(reading r v + Fin.tail q) else reading r v + Fin.tail q)) :
    ∃ δ', Gap r' q' (fun _ => s') m δ' := by
  let d := ‖Fin.tail q‖ + ‖Fin.tail q'‖
  let K := 2 + 2 * d ^ 2
  have hK : 0 < K := by unfold K; positivity
  have hK1 : 1 ≤ K := by unfold K; nlinarith [sq_nonneg d]
  refine ⟨δ / K, div_pos hg.positive hK, (div_le_iff₀ hK).mpr ?_, ?_⟩
  · simpa using hg.small.trans hK1
  · intro v'
    obtain ⟨v, ht, hv⟩ := h v'
    have hs : sq3 (reading r' v' + Fin.tail q') = sq3 (reading r v + Fin.tail q) := by
      rw [hv]
      cases rev
      · rfl
      · simp only [ite_true, sq3, Pi.neg_apply, neg_sq]
    have he : offset r' q' (fun _ => s') v' ^ 2 = offset r q (fun _ => s) v ^ 2 := by
      rw [ht]
      cases rev <;> simp
    have hnorm : ‖reading r' v' + Fin.tail q'‖ = ‖reading r v + Fin.tail q‖ := by
      rw [hv]
      cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true, norm_neg]
    have hcost₁ : ‖reading r' v'‖ ≤ ‖reading r v‖ + d := by
      calc
        _ ≤ ‖reading r' v' + Fin.tail q'‖ + ‖Fin.tail q'‖ := by
          simpa using norm_sub_le (reading r' v' + Fin.tail q') (Fin.tail q')
        _ = ‖reading r v + Fin.tail q‖ + ‖Fin.tail q'‖ := by rw [hnorm]
        _ ≤ ‖reading r v‖ + d := by
          unfold d
          linarith only [norm_add_le (reading r v) (Fin.tail q)]
    have hcost : 1 + ‖reading r' v'‖ ^ 2 ≤ K * (1 + ‖reading r v‖ ^ 2) := by
      unfold K
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcost₁ 2,
        sq_nonneg (‖reading r v‖ - d),
        mul_nonneg (sq_nonneg d) (sq_nonneg ‖reading r v‖)]
    rw [hs, he]
    calc
      _ ≤ (δ / K) * (K * (1 + ‖reading r v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcost (div_nonneg hg.positive.le hK.le)
      _ = δ * (1 + ‖reading r v‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
      _ ≤ _ := hg.margin v

/-- A constant displacement of the loop energies that clears the poles of a
relabeled graph yields a constant displacement clearing the original graph. -/
theorem ordinaryClear_of_relabel {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (hc : IsOnePI C) (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j)
    (s : Times (n (relabelK π hκ C)))
    (hs : LineClear P Φ po pi q (relabelK π hκ C) (fun _ => s)) :
    ∃ t : Times (n C), LineClear P Φ po pi q C (fun _ => t) := by
  let B := relabelK π hκ C
  let R := relabelCorrK π hκ C
  have hsum : ∑ v, externalMomentum C po pi q v = 0 := by
    rw [sum_externalMomentum hc.1, hm, sub_self]
  have hV := (verticesConnected_relabelK_iff π hκ C).mpr hc.2.1
  have hL : n B = n C := loopCount_relabelK π hκ C hc.2.1
  obtain ⟨M, hM, c, hr⟩ := R.exists_routing_change hc.2.1 hV
    (externalMomentum_relabelK π hκ C po pi q) hsum rfl hL
  let S : Times (n C) := fun j => s (Fin.cast hL.symm j)
  let t : Times (n C) := matrixAct ℝ M S + fun j => c j 0
  let A := matrixAct (Fin 3 → ℝ) M
  have hdet : LinearMap.det A ≠ 0 := by
    rw [det_matrixAct_pi]
    exact pow_ne_zero _ (by exact_mod_cast hM.ne_zero)
  let E := A.equivOfDetNeZero hdet
  refine ⟨t, continuous_const, fun i => ?_⟩
  obtain ⟨m, δ, hgap, hmasses⟩ := hs.allowance (R.line i)
  refine ⟨m, ?_⟩
  have htrans : ∀ v : Spaces (n C), ∃ u : Spaces (n B),
      offset (coefficients C i) (extPart C po pi q i) (fun _ => t) v =
        (if R.rev i then -offset (coefficients B (R.line i))
          (extPart B po pi q (R.line i)) (fun _ => s) u
          else offset (coefficients B (R.line i))
            (extPart B po pi q (R.line i)) (fun _ => s) u) ∧
      reading (coefficients C i) v + Fin.tail (extPart C po pi q i) =
        (if R.rev i then -(reading (coefficients B (R.line i)) u +
          Fin.tail (extPart B po pi q (R.line i)))
          else reading (coefficients B (R.line i)) u +
            Fin.tail (extPart B po pi q (R.line i))) := by
    intro v
    let u : Spaces (n C) := E.symm (v - fun j => Fin.tail (c j))
    let uB : Spaces (n B) := fun j => u (Fin.cast hL j)
    let x : Loops (n C) := fun j => Fin.cons (S j) (u j)
    have hu : A u = v - fun j => Fin.tail (c j) := E.apply_symm_apply _
    have hx : matAct M x + c = fun j => Fin.cons (t j) (v j) := by
      funext j μ
      refine Fin.cases ?_ (fun k => ?_) μ
      · simp [x, t, matAct, matrixAct_apply, Finset.sum_apply]
      · have hh := congrFun (congrFun hu j) k
        simpa [x, A, matrixAct_apply, matAct, Finset.sum_apply, Fin.tail] using
          (eq_sub_iff_add_eq.mp hh)
    have hxB : (fun j : Fin (n B) => x (Fin.cast hL j)) =
        fun j => Fin.cons (s j) (uB j) := by
      funext j
      simp [x, S, uB]
    have hp := congrFun (hr x) i
    change (if R.rev i then -lineMomentum₂ B po pi q x (R.line i)
      else lineMomentum₂ B po pi q x (R.line i)) =
        lineMomentum₂ C po pi q (matAct M x + c) i at hp
    rw [lineMomentum_cast hL B po pi q x (R.line i), hxB, hx,
      momentum_eq, momentum_eq, momentum_at, momentum_at] at hp
    refine ⟨uB, ?_, ?_⟩
    · have hh := congrFun hp 0
      cases hr' : R.rev i <;> simpa [hr'] using hh.symm
    · funext j
      have hh := congrFun hp j.succ
      cases hr' : R.rev i <;>
        simpa only [hr', Bool.false_eq_true, ite_false, ite_true, Fin.cons_succ, Pi.neg_apply]
          using hh.symm
  obtain ⟨δ', hg⟩ := gap_transport (coefficients B (R.line i)) (coefficients C i)
    (extPart B po pi q (R.line i)) (extPart C po pi q i) s t m δ (R.rev i) hgap htrans
  exact ⟨δ', hg, fun m' hm' => hmasses m' ((carried_relabel P Φ π hκ C i m').mpr hm')⟩

end

end QED.Textbook.Insertion

end
