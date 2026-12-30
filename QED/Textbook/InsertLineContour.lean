/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertComplexRoute
public import QED.Textbook.InsertStatement
public import QED.TwoLoop.JointIntegralInvariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The transported imaginary contour of the ordinary insertion
-/

@[expose] public section

open Complex QED.WickModel QED.PowerCounting QED.LeptonFamilies QED.Graded
open QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.TwoLoop.JointIntegralInvariance
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)

private theorem imaginary_cast {N' na' L : ℕ} {κ' : Fin N' → Wick.VertexKind}
    (B : Contraction nf na' κ') (q' : Fin na' → Vec)
    (h : n B = L) (c y : Loops L) (i : Line B) :
    imaginaryMomenta B po pi q' (fun _ j => c (Fin.cast h j) 0)
      (fun j => y (Fin.cast h j)) i =
      QED.PowerCounting.lc (fun j : Fin L => loopCoeff B i j.val)
        (extPart B po pi q' i)
        (QED.PowerCounting.move (fun _ j => c j 0) I (times y) (spaces y)) := by
  subst L
  rfl

/-- The affine routing change duplicates the momentum of the split fermion line
on the transported imaginary-energy contour, and preserves the other momenta. -/
theorem ordinary_momenta_transport
    (h : n (appendInsertion C f) = n C)
    (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Loops (n C))
    (hr : ∀ (x : Loops (n C)) (i : Line (appendInsertion C f)),
      lineMomentum₂ C po pi q x (sourceLine f i) =
        lineMomentum₂ (appendInsertion C f) po pi (Fin.snoc q 0) (matAct M x + c) i)
    (x : Loops (n C)) (i : Line (appendInsertion C f)) :
    imaginaryMomenta (appendInsertion C f) po pi (Fin.snoc q 0)
      (fun _ j => c (Fin.cast h j) 0)
      (fun j => matAct M x (Fin.cast h j) + Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) i =
        imaginaryMomenta C po pi q 0 x (sourceLine f i) := by
  let B := appendInsertion C f
  let y : Loops (n C) := matAct M x + fun j => Fin.cons 0 (Fin.tail (c j))
  change imaginaryMomenta B po pi (Fin.snoc q 0) (fun _ j => c (Fin.cast h j) 0)
    (fun j => y (Fin.cast h j)) i = _
  rw [imaginary_cast po pi B (Fin.snoc q 0) h c y i]
  have hh := complexAffine M c (coefficients C (sourceLine f i))
    (fun j : Fin (n C) => loopCoeff B i j.val)
    (extPart C po pi q (sourceLine f i)) (extPart B po pi (Fin.snoc q 0) i)
    (fun z => by
      simpa only [lineMomentum₂_eq_loopCoeff, momentum, coefficients] using hr z i)
    (QED.PowerCounting.move 0 I (times x) (spaces x))
  rw [imaginary_move_affine] at hh
  exact hh.symm

/-- The real integration coordinates on the transported contour range over all
new loop coordinates, because the loop matrix is unimodular. -/
theorem ordinary_coordinates_surjective
    (h : n (appendInsertion C f) = n C)
    (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Loops (n C))
    (hm : IsUnit M.det) :
    Function.Surjective (fun (x : Loops (n C)) (j : Fin (n (appendInsertion C f))) =>
      matAct M x (Fin.cast h j) + Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) := by
  let A := matrixAct (Fin 4 → ℝ) M
  have hd : |LinearMap.det A| = 1 := by
    rw [det_matrixAct_pi, abs_pow, abs_intCast_det_eq_one hm, one_pow]
  have hn : LinearMap.det A ≠ 0 := by
    intro he
    rw [he, abs_zero] at hd
    exact zero_ne_one hd
  intro y
  let b : Loops (n C) := fun j => y (Fin.cast h.symm j) - Fin.cons 0 (Fin.tail (c j))
  obtain ⟨x, hx⟩ := (A.equivOfDetNeZero hn).surjective b
  change matAct M x = b at hx
  refine ⟨x, funext fun j => ?_⟩
  change matAct M x (Fin.cast h j) + Fin.cons 0 (Fin.tail (c (Fin.cast h j))) = y j
  rw [hx]
  simp [b]

private theorem imaginary_offset {L : ℕ} (r : Row L) (p : Vec)
    (θ : Shift L) (x : Loops L) :
    (QED.PowerCounting.lc r p
      (QED.PowerCounting.move θ I (times x) (spaces x)) 0).re =
        offset r p θ (spaces x) := by
  rw [move_line, mk_zero]
  simp [Complex.mul_re]

private theorem imaginary_space {L : ℕ} (r : Row L) (p : Vec)
    (θ : Shift L) (x : Loops L) :
    (fun j : Fin 3 => (QED.PowerCounting.lc r p
      (QED.PowerCounting.move θ I (times x) (spaces x)) j.succ).re) =
        reading r (spaces x) + Fin.tail p := by
  rw [move_line]
  funext j
  simp [QED.ChainProof.RepsIntBB.mk]

private theorem reading_bound (a b d : Fin 3 → ℝ) (h : b = a + d) :
    1 + ‖b‖ ^ 2 ≤ 2 * (1 + ‖d‖ ^ 2) * (1 + ‖a‖ ^ 2) := by
  have hnorm : ‖b‖ ≤ ‖a‖ + ‖d‖ := by rw [h]; exact norm_add_le a d
  have hsq : ‖b‖ ^ 2 ≤ (‖a‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm _
  nlinarith [sq_nonneg (‖a‖ - ‖d‖), mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖d‖)]

/-- A line with a quantitative mass gap on the old imaginary-energy contour
retains such a gap on a contour obtained by the affine routing change. -/
theorem ordinary_gap_transport
    (h : n (appendInsertion C f) = n C)
    (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Loops (n C))
    (hM : IsUnit M.det)
    (hr : ∀ (x : Loops (n C)) (i : Line (appendInsertion C f)),
      lineMomentum₂ C po pi q x (sourceLine f i) =
        lineMomentum₂ (appendInsertion C f) po pi (Fin.snoc q 0) (matAct M x + c) i)
    (i : Line (appendInsertion C f)) (m δ : ℝ)
    (hg : Gap (coefficients C (sourceLine f i)) (extPart C po pi q (sourceLine f i)) 0 m δ) :
    ∃ δ', Gap (coefficients (appendInsertion C f) i)
      (extPart (appendInsertion C f) po pi (Fin.snoc q 0) i)
      (fun _ j => c (Fin.cast h j) 0) m δ' := by
  let B := appendInsertion C f
  let r := coefficients C (sourceLine f i)
  let r' := coefficients B i
  let p := extPart C po pi q (sourceLine f i)
  let p' := extPart B po pi (Fin.snoc q 0) i
  let θ : Shift (n B) := fun _ j => c (Fin.cast h j) 0
  let d := Fin.tail p - Fin.tail p'
  let k : ℝ := 2 * (1 + ‖d‖ ^ 2)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 1 ≤ k := by dsimp [k]; nlinarith [sq_nonneg ‖d‖]
  refine ⟨δ / k, ⟨div_pos hg.positive hk, (div_le_iff₀ hk).2 ?_, ?_⟩⟩
  · simpa only [one_mul] using hg.small.trans hk1
  · intro v
    let y : Loops (n B) := fun j => Fin.cons 0 (v j)
    obtain ⟨x, hx⟩ := ordinary_coordinates_surjective f h M c hM y
    have hs : spaces y = v := by funext j t; rfl
    have hmom := ordinary_momenta_transport f po pi q h M c hr x i
    change imaginaryMomenta B po pi (Fin.snoc q 0) θ _ i =
      imaginaryMomenta C po pi q 0 x (sourceLine f i) at hmom
    change (fun j => matAct M x (Fin.cast h j) +
      Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) = y at hx
    rw [hx] at hmom
    have hspace := congrArg (fun w : CVec => fun j : Fin 3 => (w j.succ).re) hmom
    have hoff := congrArg (fun w : CVec => (w 0).re) hmom
    change (fun j : Fin 3 =>
      (QED.PowerCounting.lc r' p'
        (QED.PowerCounting.move θ I (times y) (spaces y)) j.succ).re) =
      (fun j : Fin 3 => (QED.PowerCounting.lc r p
        (QED.PowerCounting.move 0 I (times x) (spaces x)) j.succ).re) at hspace
    change (QED.PowerCounting.lc r' p'
        (QED.PowerCounting.move θ I (times y) (spaces y)) 0).re =
      (QED.PowerCounting.lc r p
        (QED.PowerCounting.move 0 I (times x) (spaces x)) 0).re at hoff
    rw [imaginary_space, imaginary_space, hs] at hspace
    rw [imaginary_offset, imaginary_offset, hs] at hoff
    have hd : reading r' v = reading r (spaces x) + d := by
      dsimp [d]
      calc
        _ = (reading r' v + Fin.tail p') - Fin.tail p' := by abel
        _ = _ := by rw [hspace]; abel
    have hb := reading_bound (reading r (spaces x)) (reading r' v) d hd
    change δ / k * (1 + ‖reading r' v‖ ^ 2) ≤
      sq3 (reading r' v + Fin.tail p') + m ^ 2 - offset r' p' θ v ^ 2
    rw [hspace, hoff]
    calc
      _ ≤ δ / k * (k * (1 + ‖reading r (spaces x)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (div_pos hg.positive hk).le
      _ = δ * (1 + ‖reading r (spaces x)‖ ^ 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
      _ ≤ _ := hg.margin (spaces x)

end

end QED.Textbook.Insertion

end
