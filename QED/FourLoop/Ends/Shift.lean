/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LabelLimit
import QED.DimReg.GaussSub
import QED.DimReg.GaussCert.Route
import QED.FourLoop.LoopA.LabelIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A shift of the loop momenta

* `moveOk`: the lines of a label are those of a second family after a shift;
* `packVal_shift`: **the label has the same value in both families** on the mass shell, for `d` near
  `4`.
-/

@[expose] public section

open Matrix Finset Filter Topology
open QED.Algebra.CompactCert (dgt idx)
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussCert hiding labOk dens
open QED.DimReg.GaussForm QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace QED.FourLoop.Ends

noncomputable section

/-- Every line of `S` with a positive power is, up to the sign `±1`, a line of `S'` with the same
number after the shift of the loop momenta by `c`. The squared masses agree at `z = 1`. -/
def moveOk (S S' : Sec) (L κ : ℕ) (c : List ℤ) : Bool :=
  (List.range S.N).all fun i => Nat.beq (dgt κ i) 6 ||
    decide ((S.var i).a + (S.var i).b = (S'.var i).a + (S'.var i).b) &&
    [1, -1].any fun s : ℤ =>
      ((List.range L).all fun j => decide ((S'.var i).u.getD j 0 = s * (S.var i).u.getD j 0)) &&
      decide ((S'.var i).u.getD L 0 = s * ((S.var i).u.getD L 0 +
        ((List.range L).map fun j => c.getD j 0 * (S.var i).u.getD j 0).sum))

/-- The shift adds the external momentum with coefficient `c` to each loop momentum. -/
private def shiftMatrix {L : ℕ} (c : List ℤ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (fun j => if i = j.castSucc then 1 else 0)
    (Fin.snoc (α := fun _ => ℝ) (fun j : Fin L => (c.getD j 0 : ℝ)) 1 i)

/-- The shift has identity loop block. -/
private theorem shift_loopBlock {L : ℕ} (c : List ℤ) :
    loopBlock (shiftMatrix (L := L) c) = 1 := by
  ext i j
  simp [loopBlock, shiftMatrix, Matrix.one_apply]

/-- The external momentum has no loop component after the shift. -/
private theorem shift_last_loop {L : ℕ} (c : List ℤ) (j : Fin L) :
    shiftMatrix c (Fin.last L) j.castSucc = 0 := by
  simp [shiftMatrix, (Fin.castSucc_ne_last j).symm]

/-- The external component of the shifted line is the old component plus the loop shift. -/
private theorem shift_vec_last {L : ℕ} (c : List ℤ) (u : Fin (L + 1) → ℝ) :
    vecMul u (shiftMatrix c) (Fin.last L) =
      u (Fin.last L) + ∑ j : Fin L, u j.castSucc * (c.getD j 0 : ℝ) := by
  simp [vecMul, dotProduct, shiftMatrix, Fin.sum_univ_castSucc, add_comm]

/-- A shifted line keeps its loop coefficients. -/
private theorem shift_vec_loop {L : ℕ} (c : List ℤ) (u : Fin (L + 1) → ℝ) (j : Fin L) :
    vecMul u (shiftMatrix c) j.castSucc = u j.castSucc := by
  simp [vecMul, dotProduct, shiftMatrix, mul_ite]

/-- The check supplies equal masses and a signed shift for every positive-power line. -/
private theorem checked_shift {S S' : Sec} {L κ : ℕ} {c : List ℤ} {i : ℕ}
    (hmove : moveOk S S' L κ c = true) (hi : i < S.N) (hp : 6 < dgt κ i) :
    (S'.var i).a + (S'.var i).b = (S.var i).a + (S.var i).b ∧
    ∃ s : ℝ, s ^ 2 = 1 ∧
      (S'.var i).vec L = s • vecMul ((S.var i).vec L) (shiftMatrix c) := by
  have h := List.all_eq_true.mp hmove i (List.mem_range.mpr hi)
  have hne : dgt κ i ≠ 6 := hp.ne'
  simp only [Bool.or_eq_true, Nat.beq_eq, hne, false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨hm, s, hs, hloop, hlast⟩ := h
  refine ⟨hm.symm, (s : ℝ), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> norm_num
  · funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Pi.smul_apply, smul_eq_mul, shift_vec_last]
      rw [list_sum_eq] at hlast
      simpa only [Var.vec, Fin.val_last, Fin.val_castSucc, Int.cast_mul, Int.cast_add,
        Int.cast_sum, mul_comm (c.getD _ 0 : ℝ)] using
        congrArg (fun a : ℤ => (a : ℝ)) hlast
    · rw [Pi.smul_apply, smul_eq_mul, shift_vec_loop]
      change ((S'.var i).u.getD j 0 : ℝ) = (s : ℝ) * ((S.var i).u.getD j 0 : ℝ)
      exact_mod_cast (decide_eq_true_eq.mp
        (List.all_eq_true.mp hloop j (List.mem_range.mpr j.isLt)))

/-- The sign disappears from each line's quadratic form, leaving matrix congruence. -/
private theorem shifted_line_form {S S' : Sec} {L : ℕ} {c : List ℤ}
    {i : Fin S.N} {i' : Fin S'.N} (hS : S.Shell L) (hS' : S'.Shell L)
    {s : ℝ} (hs : s ^ 2 = 1)
    (hu : (S'.var i').vec L = s • vecMul ((S.var i).vec L) (shiftMatrix c)) :
    (S'.form L 1).B (S'.lines i') =
      (shiftMatrix c)ᵀ * (S.form L 1).B (S.lines i) * shiftMatrix c := by
  rw [hS'.form_eq, hS.form_eq, mul_vecMulVec, vecMulVec_mul, mulVec_transpose, hu]
  ext a b
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (vecMul ((S.var i).vec L) (shiftMatrix c) a *
      vecMul ((S.var i).vec L) (shiftMatrix c) b) * hs

/-- Extending by zero leaves only the line matrices that obey the shift. -/
private theorem shifted_face_form {L K K' m : ℕ} {E : GaussForm L K} {E' : GaussForm L K'}
    {g : Fin m ↪ Fin K} {g' : Fin m ↪ Fin K'} (c : List ℤ)
    (hB : ∀ i, E'.B (g' i) = (shiftMatrix c)ᵀ * E.B (g i) * shiftMatrix c)
    (x : Fin m → ℝ) :
    E'.Q (mellinZeroExtend g' x) =
      (shiftMatrix c)ᵀ * E.Q (mellinZeroExtend g x) * shiftMatrix c := by
  simp only [Q_extend, hB, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The shift preserves the loop block of the quadratic form. -/
private theorem shifted_loopBlock {L : ℕ} (c : List ℤ)
    (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    loopBlock ((shiftMatrix c)ᵀ * Q * shiftMatrix c) = loopBlock Q := by
  rw [loopBlock_congr (shift_last_loop c), shift_loopBlock, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- The Gaussian depends only on the preserved loop block, Schur complement, and mass sum. -/
private theorem shifted_gauss {L K K' m : ℕ} {E : GaussForm L K} {E' : GaussForm L K'}
    {g : Fin m ↪ Fin K} {g' : Fin m ↪ Fin K'} (c : List ℤ) (d s : ℝ) (x : Fin m → ℝ)
    (hB : ∀ i, E'.B (g' i) = (shiftMatrix c)ᵀ * E.B (g i) * shiftMatrix c)
    (hm : ∀ i, E'.m (g' i) = E.m (g i)) (hE : ∀ i, (E.B i).IsSymm)
    (hdet : (loopBlock (E.Q (mellinZeroExtend g x))).det ≠ 0) :
    E'.gauss d s (mellinZeroExtend g' x) = E.gauss d s (mellinZeroExtend g x) := by
  have hlast : shiftMatrix c (Fin.last L) (Fin.last L) ^ 2 = 1 := by simp [shiftMatrix]
  have hU : (loopBlock (shiftMatrix (L := L) c)).det ≠ 0 := by simp [shift_loopBlock]
  simp only [gauss, shifted_face_form c hB x, sum_extend_mul, hm, shifted_loopBlock,
    schur_congr (shift_last_loop c) hlast hU (isSymm_Q hE _) hdet]

/-- With no numerator, precisely the selected lines can have a digit other than six. -/
private theorem checked_off_digits {S : Sec} {L R κ : ℕ} {e : Lab}
    (hl : labOk S L R κ e = true) (he : e.b = none)
    (i : Fin (S.N + S.M)) (hi : i ∉ Set.range ((lineEmb S κ).trans S.lines)) :
    dgt κ i = 6 := by
  by_cases hlt : (i : ℕ) < S.N
  · let j : Fin S.N := ⟨i, hlt⟩
    have hj : S.lines j = i := Fin.ext rfl
    have hle : dgt κ j ≤ 6 := by
      apply le_of_not_gt
      intro hp
      obtain ⟨a, ha⟩ := (selected_iff j).2 hp
      exact hi ⟨a, by rw [Function.Embedding.trans_apply, ha, hj]⟩
    exact le_antisymm hle (checked_line hl j).1
  · have hn : numOk S L κ e = true := by
      simp only [labOk, Bool.and_eq_true] at hl
      exact hl.1.2
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hn
    have h := hn.2 ((i : ℕ) - S.N) (by have := i.isLt; omega)
    rwa [show S.N + ((i : ℕ) - S.N) = i from by omega] at h

/-- The checked rank and power conditions give a basis among the selected lines. -/
private theorem checked_base {P : Prob} {k R κ : ℕ} {e : Lab}
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hl : labOk (P.sec k) P.L R κ e = true) :
    ∃ q, IsBase (loopPart (P.vecs k ∘ lineEmb (P.sec k) κ)) q := by
  have hc : (e.cert (P.sec k) P.L κ).ok P.L R = true := by
    simp only [labOk, Bool.and_eq_true] at hl
    exact hl.2
  exact base_of_choices (P := P) (fun _ ha => (cert_circuit hc ha).2) (checked_conv hr hl hc)

/-- The zero lift of the density on the selected face has the original label's value. -/
private theorem face_value {L K N m : ℕ} {E : GaussForm L K} {g₀ : Fin N ↪ Fin K}
    {n : Fin K → ℤ} {d s : ℝ} (f : Fin m ↪ Fin N)
    (hF : E.Lines g₀ s ∧ E.Valued g₀ d s) (hd : 0 < d)
    (hdet : (loopBlock (E.Q (mellinZeroExtend (f.trans g₀) (fun _ => 1)))).det ≠ 0)
    (hpos : ∀ i, 1 ≤ n (g₀ (f i))) (hoff : ∀ i ∉ Set.range (f.trans g₀), n i = 0) :
    HasVal (E.dens (f.trans g₀) d s n 0) (E.val g₀ d s n) := by
  let g := f.trans g₀
  have hl : E.Lines g s := ⟨hF.1.symm, fun i => hF.1.line (f i), fun i => hF.1.mass (f i),
    ⟨fun _ => 1, fun _ => zero_lt_one, hdet⟩⟩
  have hr : Set.range g ⊆ Set.range g₀ := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hLift : Lift g n 0 := by
    refine ⟨fun i => ?_, fun i hi => by simp [hoff i hi]⟩
    change 1 ≤ n (g₀ (f i)) + (0 : ℤ)
    simpa only [add_zero] using hpos i
  exact (hF.2.val_sub hd hF.1 hl hr (fun i hi => (hoff i hi).le)).2 0 hLift

/-- Equal powers and shifted Gaussian forms give the same value on the selected faces. -/
private theorem value_eq_of_shift {L K K' N N' m : ℕ} {E : GaussForm L K} {E' : GaussForm L K'}
    {g₀ : Fin N ↪ Fin K} {g₀' : Fin N' ↪ Fin K'} {n : Fin K → ℤ} {n' : Fin K' → ℤ}
    {d s : ℝ} {f : Fin m ↪ Fin N} {f' : Fin m ↪ Fin N'} (c : List ℤ)
    (hF : E.Lines g₀ s ∧ E.Valued g₀ d s) (hF' : E'.Lines g₀' s ∧ E'.Valued g₀' d s)
    (hd : 0 < d) (hpos : ∀ i, 1 ≤ n (g₀ (f i)))
    (hp : ∀ i, n' (g₀' (f' i)) = n (g₀ (f i)))
    (hoff : ∀ i ∉ Set.range (f.trans g₀), n i = 0)
    (hoff' : ∀ i ∉ Set.range (f'.trans g₀'), n' i = 0)
    (hB : ∀ i, E'.B (g₀' (f' i)) = (shiftMatrix c)ᵀ * E.B (g₀ (f i)) * shiftMatrix c)
    (hm : ∀ i, E'.m (g₀' (f' i)) = E.m (g₀ (f i)))
    (hdet : ∀ x ∈ orth (Fin m),
      (loopBlock (E.Q (mellinZeroExtend (f.trans g₀) x))).det ≠ 0) :
    E.val g₀ d s n = E'.val g₀' d s n' := by
  have h1 : (fun _ : Fin m => (1 : ℝ)) ∈ orth (Fin m) := mem_orth.2 fun _ => zero_lt_one
  have hdet' : (loopBlock (E'.Q (mellinZeroExtend (f'.trans g₀') (fun _ => 1)))).det ≠ 0 := by
    rw [shifted_face_form c (g := f.trans g₀) (g' := f'.trans g₀') hB, shifted_loopBlock]
    exact hdet _ h1
  have hv := face_value f hF hd (hdet _ h1) hpos hoff
  have hv' := face_value f' hF' hd hdet' (fun i => (hp i).symm ▸ hpos i) hoff'
  refine (hv.congr ?_).unique hv'
  intro x hx
  have hg := shifted_gauss c d s x (g := f.trans g₀) (g' := f'.trans g₀')
    hB hm hF.1.symm (hdet x hx)
  rw [GaussForm.dens, GaussForm.dens, insPow_zero, insPow_zero, hg]
  simp only [Function.Embedding.trans_apply, Pi.zero_apply, hp]

/-- A label without numerators that passes the check of convergence on the mass shell. A second
family, on the mass shell, has the same lines after a shift of the loop momenta. Then both labels
have the same value for all `d` near `4`. The first family is taken at `z = 1`, where the external
square is `-1`. -/
theorem packVal_shift :
  ∀ (L : ℕ) (secs secs' : List Sec) (k k' K : ℕ) (D D' : ℤ) (R κ κ' : ℕ) (e : Lab) (c : List ℤ),
    (⟨L, -1, 0, secs⟩ : Prob).Shell k 0 D → (⟨L, -1, 0, secs'⟩ : Prob).Shell k' 0 D' →
    (∀ d z : ℝ, Irr d → z ≤ 1 → (⟨L, 0, -1, secs⟩ : Prob).Fine d z k) →
    ((⟨L, 0, -1, secs⟩ : Prob).sec k).N = ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N →
    ((⟨L, 0, -1, secs⟩ : Prob).sec k).N + ((⟨L, 0, -1, secs⟩ : Prob).sec k).M = K →
    ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N + ((⟨L, -1, 0, secs'⟩ : Prob).sec k').M = K →
    κ / 16 ^ K = k → κ' / 16 ^ K = k' → (∀ a < K, dgt κ a = dgt κ' a) →
    rankOk ((⟨L, 0, -1, secs⟩ : Prob).sec k).N ((⟨L, 0, -1, secs⟩ : Prob).bases k) R = true →
    labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true → e.b = none →
    moveOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) ((⟨L, -1, 0, secs'⟩ : Prob).sec k') L κ c = true →
    ∀ᶠ d : ℝ in toFour, (⟨L, 0, -1, secs⟩ : Prob).packVal K d 1 κ =
      (⟨L, -1, 0, secs'⟩ : Prob).packVal K d 1 κ' := by
  intro L secs secs' k k' K D D' R κ κ' e c hs hs' hfine hN hK hK' hk hk' hdigits hr hl he hmove
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  let P' : Prob := ⟨L, -1, 0, secs'⟩
  let S := P.sec k
  let S' := P'.sec k'
  let E := S.form L 1
  let E' := S'.form L 1
  let m := (selected S κ).length
  let f : Fin m ↪ Fin S.N := lineEmb S κ
  let f' : Fin m ↪ Fin S'.N := f.trans (finCongr hN).toEmbedding
  let g := f.trans S.lines
  let g' := f'.trans S'.lines
  let jMap : Fin (S.N + S.M) ≃ Fin (S'.N + S'.M) := finCongr (hK.trans hK'.symm)
  have hmap (i : Fin m) : jMap (g i) = g' i := Fin.ext rfl
  have hidx (i : Fin (S.N + S.M)) : idx _ κ' (jMap i) = idx _ κ i := by
    have hi : (i : ℕ) < K := hK ▸ i.isLt
    change (dgt κ' i : ℤ) - 6 = (dgt κ i : ℤ) - 6
    rw [hdigits i hi]
  have hp (i : Fin m) : idx _ κ' (g' i) = idx _ κ (g i) := (hmap i) ▸ hidx (g i)
  have hselected (i : Fin m) : 6 < dgt κ (f i) := (selected_iff (f i)).1 ⟨i, rfl⟩
  have hpos (i : Fin m) : 1 ≤ idx _ κ (g i) := by
    have := hselected i
    change 1 ≤ (dgt κ (f i) : ℤ) - 6
    omega
  have hoff (i : Fin (S.N + S.M)) (hi : i ∉ Set.range g) : idx _ κ i = 0 := by
    simp [idx, checked_off_digits hl he i hi]
  have hoff' (i : Fin (S'.N + S'.M)) (hi : i ∉ Set.range g') : idx _ κ' i = 0 := by
    obtain ⟨j, rfl⟩ := jMap.surjective i
    rw [hidx]
    apply hoff
    rintro ⟨a, rfl⟩
    exact hi ⟨a, (hmap a).symm⟩
  have hforms (i : Fin m) : E'.m (g' i) = E.m (g i) ∧
      E'.B (g' i) = (shiftMatrix c)ᵀ * E.B (g i) * shiftMatrix c := by
    obtain ⟨hm, s, hsign, hu⟩ := checked_shift hmove (f i).isLt (hselected i)
    refine ⟨?_, shifted_line_form (i := f i) (i' := f' i) hs.shell hs'.shell hsign hu⟩
    change ((S'.var (f i)).a : ℝ) + ((S'.var (f i)).b : ℝ) * 1 =
      ((S.var (f i)).a : ℝ) + ((S.var (f i)).b : ℝ) * 1
    simpa only [mul_one, Int.cast_add] using congrArg (fun a : ℤ => (a : ℝ)) hm
  have hb := checked_base (P := P₀) hr hl
  have hdet (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      (loopBlock (E.Q (mellinZeroExtend g x))).det ≠ 0 :=
    (QED.FourLoop.LoopA.det_pos_zero hs hb hx).ne'
  filter_upwards [toFour_dims, toFour_irr] with d hd hI
  have hd₀ : 0 < d := (by norm_num : (0 : ℝ) < 4).trans hd.1
  have hF := hfine d 1 hI le_rfl
  have hF' := hs'.fine hI (t := (1 : ℝ)) (by norm_num)
  have hsq : P.sq 1 = -1 := by norm_num [P, Prob.sq]
  have hsq' : P'.sq 1 = -1 := hs'.sq 1
  change E.Lines S.lines (P.sq 1) ∧ E.Valued S.lines d (P.sq 1) at hF
  change E'.Lines S'.lines (P'.sq 1) ∧ E'.Valued S'.lines d (P'.sq 1) at hF'
  rw [hsq] at hF
  rw [hsq'] at hF'
  rw [Prob.packVal_eq (show S.K = K from hK) hk, Prob.packVal_eq (show S'.K = K from hK') hk']
  change E.val S.lines d (P.sq 1) (idx _ κ) = E'.val S'.lines d (P'.sq 1) (idx _ κ')
  rw [hsq, hsq']
  exact value_eq_of_shift (f := f) (f' := f') c hF hF' hd₀ hpos hp hoff hoff'
    (fun i => (hforms i).2) (fun i => (hforms i).1) hdet

end

end QED.FourLoop.Ends

end
