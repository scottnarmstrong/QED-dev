/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetNumRel
import QED.DimReg.LineFaceCheck

/-!
# A numerator in two families

Two integral families can contain the same integral with one numerator: a change of the loop
momenta maps the lines and the numerator of the first to those of the second. The two families
may have different numbers of lines and different polynomials.

* `LineFamily.val_eq_of_faces`: the values without numerators agree on a common face.
* `JetFamily.certVal_eq_of_numTrans`: the values with a numerator agree if the first derivatives
  of the two polynomials are the same on the face, up to the relabelling of the lines. This is a
  finite check (`numTransOk`); the momenta do not occur in it.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.Algebra.IBPCert QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr poch)

namespace QED.DimReg.LineCont

/-- **Agreement of two line families on a common face**, given by the embeddings `e` and `e'` of
its lines, at powers that are positive on the face and zero off it. The label `q` lists the lines
of the face and `B` certifies the convergence. -/
theorem LineFamily.val_eq_of_faces {N N' M : ℕ} (F : LineFamily N) (F' : LineFamily N')
    (hLp : F.Lp = F'.Lp) (e : Fin M ↪ Fin N) (e' : Fin M ↪ Fin N') {G G' : NPoly}
    (hG : F.S.G = G) (hG' : F'.S.G = G')
    (hface : ∀ x : Fin M → ℝ, G.eval (mellinZeroExtend e x) = G'.eval (mellinZeroExtend e' x))
    {q : List ℤ} (hq : ∀ j : Fin N, (j : ℕ) ∈ lineFaceActive N q ↔ j ∈ Set.range e)
    {B : List (ℕ × List ℤ)} (hB : lineFaceBasisOk N G (lineFaceActive N q) B = true)
    (hlin : ∀ j ∉ Set.range e, ∃ t ∈ G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range e, i ≠ j → t.1.getD i 0 = 0)
    (hlin' : ∀ j ∉ Set.range e', ∃ t ∈ G', 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range e', i ≠ j → t.1.getD i 0 = 0)
    {n : Fin N → ℤ} {n' : Fin N' → ℤ} (h1 : ∀ i, 1 ≤ n (e i)) (h : ∀ i, n (e i) = n' (e' i))
    (h0 : ∀ j ∉ Set.range e, n j = 0) (h0' : ∀ j ∉ Set.range e', n' j = 0)
    {d : ℂ} (hd : Irr d) : F.val n d = F'.val n' d := by
  have key {N : ℕ} {e : Fin M ↪ Fin N} {n : Fin N → ℤ} (h1 : ∀ i, 1 ≤ n (e i))
      (h0 : ∀ j ∉ Set.range e, n j = 0) (j : Fin N) : 0 ≤ n j ∧ (j ∈ Set.range e ↔ 0 < n j) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have := h1 i
      exact ⟨by omega, iff_of_true ⟨i, rfl⟩ (by omega)⟩
    · have := h0 j hj
      exact ⟨by omega, iff_of_false hj (by omega)⟩
  have k := key h1 h0
  have k' := key (fun i => h i ▸ h1 i) h0'
  refine F.val_eq_of_face F' hLp _ _ none none (fun i => by linarith [(k i).1])
    (fun i => iff_of_false (by linarith [(k i).1]) (by simp)) (fun i => by linarith [(k' i).1])
    (fun i => iff_of_false (by linarith [(k' i).1]) (by simp)) rfl e e'
    (fun j => (k j).2) (fun j => (k' j).2) h (fun x _ => by rw [hG, hG', hface x]) (by simp)
    (fun x hx => by rw [hG]; exact lineFaceBasis_eval_pos hB _ hq x hx) (hG ▸ hlin) (hG' ▸ hlin')
    (fun i => lineFaceBasisSlope G B (e i)) (lineFaceBasisDim N B)
    (lineFaceBasisDim_pos hB) (fun c s => ?_) hd
  rw [hG]
  exact eventually_integrableOn_of_lineFaceBasis G _ B hB _ hq (mellinZeroExtend _)
    (measurable_mellinZeroExtend _)
    (fun x hx => mellinZeroExtend_nonneg _ fun i => (mem_posOrthant.1 hx i).le)
    (fun x i => mellinZeroExtend_apply _ x i) c s

end QED.DimReg.LineCont

namespace QED.DimReg.F3cJet

/-- The monomials on the face `g` of the polynomial of a term, with the labels of the face family
at the label `n`; the terms with coefficient zero, from lines with power zero, are left out. -/
def numTerms (K L : ℕ) (P : ZPoly) (g : List ℕ) (n : List ℤ) (t : Option (Fin K)) : LinComb :=
  (((numPoly K L P t).filter (numOn K g)).map (numTerm K g n [])).filter fun v => v.2 != [0]

/-- The relabelling of a term of `numTerms`: line `i` of the second family is line `ρᵢ` of the
first one, and a number `ρᵢ` that is no line of the first family gives the power zero. -/
def numMap (ρ : List ℕ) (v : List ℤ × Poly) : List ℤ × Poly :=
  (v.1.getD 0 0 :: permLabel ρ v.1.tail, v.2)

/-- The label `n` is nonnegative and vanishes off the face `g`, and the polynomial of the term
has degree less than `L`. -/
def numAdm (K L : ℕ) (P : ZPoly) (g : List ℕ) (n : List ℤ) (t : Option (Fin K)) : Bool :=
  decide (∀ b : Fin K, 0 ≤ n.getD b 0 ∧ (g.contains (b : ℕ) = true ∨ n.getD b 0 = 0)) &&
    (numPoly K L P t).all fun u => decide (∑ b : Fin K, u.1.getD b 0 + 1 ≤ L)

/-- **The check that two terms agree**: the terms are admissible, the sums of the powers agree,
and `ρ` carries the monomials of the first on the face to those of the second. -/
def numTransOk (K K' L : ℕ) (P P' : ZPoly) (g g' : List ℕ) (n n' : List ℤ) (ρ : List ℕ)
    (t : Option (Fin K)) (t' : Option (Fin K')) : Bool :=
  numAdm K L P g n t && numAdm K' L P' g' n' t' &&
  decide (∑ b, toVec K n b = ∑ b, toVec K' n' b) &&
  decide (∑ b, toVec K (numLab K n t) b = ∑ b, toVec K' (numLab K' n' t') b) &&
  decide (((numTerms K L P g n t).map (numMap ρ)).Perm (numTerms K' L P' g' n' t'))

namespace JetFamily

variable {N N' K K' : ℕ}

private theorem certVal_eq_eval (A : JetFamily N K) {L : ℕ} (hL : A.F.Lp = L) {P : ZPoly}
    (hP : A.P = jetPoly K P) {n : List ℤ} {t : Option (Fin K)}
    (h : numAdm K L P (List.ofFn fun i => (A.g i : ℕ)) n t = true) {d : ℂ} (hd : Irr d) :
    A.certVal (toVec K (numLab K n t)) d = (-1) ^ (∑ b, toVec K (numLab K n t) b) *
      -LinComb.eval (A.numJ (toVec K n) d) d
        (numTerms K L P (List.ofFn fun i => (A.g i : ℕ)) n t) := by
  simp only [numAdm, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : ∀ b ∉ Set.range A.g, toVec K n b = 0 := fun b hb => (h.1 b).2.resolve_left fun hc => by
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.contains_iff_mem.1 hc)
    exact hb ⟨i, Fin.ext hi⟩
  have h0 (b : Fin K) : 0 ≤ n.getD b 0 := (h.1 b).1
  rw [certVal, toVec_numLab, A.jetVal_eq_numSum hL hP (n := toVec K n) h0 hn t
    (fun u hu => of_decide_eq_true (List.all_eq_true.1 h.2 u hu)) hd,
    A.numSum_eq_eval rfl h0 (σ := []) (B := []) rfl hd, numTerms]
  congr 2
  generalize ((numPoly K L P t).filter _).map _ = R
  induction R with
  | nil => rfl
  | cons v R ih =>
    rw [LinComb.eval_cons, ih, List.filter_cons]
    by_cases hv : v.2 = [0]
    · simp [hv, Poly.eval]
    · simp [hv, LinComb.eval_cons]

/-- **A numerator in two families.** The values at the terms `t` of the label `n` and `t'` of the
label `n'` agree if the check holds and the values of the two face families in dimension `d + 2`
agree at the labels that occur. -/
theorem certVal_eq_of_numTrans (A : JetFamily N K) (A' : JetFamily N' K') {L : ℕ}
    (hL : A.F.Lp = L) (hL' : A'.F.Lp = L) {P P' : ZPoly} (hP : A.P = jetPoly K P)
    (hP' : A'.P = jetPoly K' P') {g g' : List ℕ} (hg : (List.ofFn fun i => (A.g i : ℕ)) = g)
    (hg' : (List.ofFn fun i => (A'.g i : ℕ)) = g') {n n' : List ℤ} {ρ : List ℕ}
    {t : Option (Fin K)} {t' : Option (Fin K')}
    (h : numTransOk K K' L P P' g g' n n' ρ t t' = true) {d : ℂ} (hd : Irr d)
    (hv : ∀ v ∈ numTerms K L P g n t, A.F.val (toVec N v.1.tail) (d + 2) =
      A'.F.val (toVec N' (permLabel ρ v.1.tail)) (d + 2)) :
    A.certVal (toVec K (numLab K n t)) d = A'.certVal (toVec K' (numLab K' n' t')) d := by
  subst hg hg'
  simp only [numTransOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h3' : ∑ b, (toVec K n b : ℂ) = ∑ b, (toVec K' n' b : ℂ) := by exact_mod_cast h3
  rw [A.certVal_eq_eval hL hP h1 hd, A'.certVal_eq_eval hL' hP' h2 hd, h4,
    LinComb.eval_eq_sum, LinComb.eval_eq_sum, ← (h5.map _).sum_eq, List.map_map]
  congr 3
  refine List.map_congr_left fun v hm => ?_
  simp only [Function.comp_apply, numMap, numJ, List.getD_cons_zero, List.tail_cons, hL, hL', h3',
    hv v hm]

end JetFamily

end QED.DimReg.F3cJet
