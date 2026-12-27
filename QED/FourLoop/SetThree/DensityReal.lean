/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MajorantCross
import QED.ChainProof.SetEThreeLinks
import QED.ChainProof.SetERegIntBare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three-loop vertex density at `d = 4` is real, and its inner integrals converge

* `crossB_four_im`: `crossB ctDens 4 a` is a real number for positive photon parameters `a`.
* `crossB_perm`: it is symmetric in the three photons.
* `ae_bareIntegrable`: for almost every `a`, the integrals over the electron parameters that define
  the ten bare densities at `d = 4` converge absolutely.
-/

public section

open MeasureTheory Set
open QED.ThreeLoopE QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.DimReg QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.FourLoop.SetThree

private abbrev Re4 : Subring ℂ := Complex.ofRealHom.range

private theorem mem_of_im {z : ℂ} (h : z.im = 0) : z ∈ Re4 :=
  ⟨z.re, Complex.ext rfl (by simpa using h.symm)⟩

private theorem im_of_mem {z : ℂ} (h : z ∈ Re4) : z.im = 0 := by
  obtain ⟨x, rfl⟩ := h
  exact Complex.ofReal_im x

private theorem real_mem (x : ℝ) : (x : ℂ) ∈ Re4 := ⟨x, rfl⟩

private theorem half_mem {n : ℕ} [n.AtLeastTwo] : (1 / OfNat.ofNat n : ℂ) ∈ Re4 :=
  ⟨1 / OfNat.ofNat n, by simp⟩

private theorem integral_mem {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : ∀ᵐ x ∂μ, f x ∈ Re4) : ∫ x, f x ∂μ ∈ Re4 := by
  refine ⟨∫ x, (f x).re ∂μ, ?_⟩
  refine (integral_ofReal (μ := μ) (𝕜 := ℂ) (f := fun x => (f x).re)).symm.trans
    (integral_congr_ae (h.mono fun x hx => ?_))
  exact Complex.ext rfl (by simpa using (im_of_mem hx).symm)

private theorem eInt_mem {q : ℕ} {f : (Fin (3 + q) → ℝ) → ℂ}
    (h : ∀ α ∈ posT (3 + q), (f α).im = 0) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    eInt f a ∈ Re4 := by
  refine integral_mem ((ae_restrict_mem measurableSet_orth).mono fun y hy => mem_of_im (h _ ?_))
  rw [← orth_eq_posT, mem_orth]
  refine (Fin.forall_fin_add fun i => 0 < Fin.append a y i).2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa using mem_orth.1 ha i
  · simpa using mem_orth.1 hy i

/-- The ten bare densities are real. -/
theorem bareRho_four_im (f : Fin 10) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    (bareRho 4 f a).im = 0 := by
  have hc : ∀ α ∈ posT 8, (cBare 4 α).im = 0 := fun α hα => by
    have hw : cW α ∈ Re4 := prod_mem fun i _ => pow_mem (real_mem _) _
    obtain ⟨x, hx⟩ := densThree_f3c hα ▸ densThree_mem 2 hw fun t => intCast_mem _ (cLiftSign t)
    exact hx ▸ Complex.ofReal_im x
  have a1 := eInt_mem (q := 5) (IsBare.im (f := 0) (ν := aNu) (r := 1)
    (fun α hα => by simpa using densThree_f3a hα) (by norm_num)) ha
  have b := mul_mem (half_mem (n := 2)) (eInt_mem (q := 4) (IsBare.im (f := 1) (ν := bNu)
    (r := 1 / 2) (fun α hα => by push_cast; exact densThree_f3b hα) (by norm_num)) ha)
  have c := eInt_mem (q := 5) hc ha
  have d := eInt_mem (q := 5) (IsBare.im (f := 3) (ν := dNu) (r := 1)
    (fun α hα => by simpa using densThree_f3d hα) (by norm_num)) ha
  have g := mul_mem (half_mem (n := 2)) (eInt_mem (q := 4) (IsBare.im (f := 6) (ν := fgNu)
    (r := 1 / 2) (fun α hα => by push_cast; exact densThree_f3g hα) (by norm_num)) ha)
  have h := mul_mem (half_mem (n := 6)) (eInt_mem (q := 3) (IsBare.im (f := 7) (ν := fhNu)
    (r := 1 / 6) (fun α hα => by push_cast; exact densThree_f3h hα) (by norm_num)) ha)
  have i := mul_mem (half_mem (n := 2)) (eInt_mem (q := 4) (IsBare.im (f := 8) (ν := iNu)
    (r := 1 / 2) (fun α hα => by push_cast; exact densThree_f3i hα) (by norm_num)) ha)
  have j := mul_mem (half_mem (n := 4)) (eInt_mem (q := 3) (IsBare.im (f := 9) (ν := jNu)
    (r := 1 / 4) (fun α hα => by push_cast; exact densThree_f3j hα) (by norm_num)) ha)
  refine im_of_mem ?_
  fin_cases f
  exacts [a1, b, c, d, b, d, g, h, i, j]

/-! ### The counterterm density -/

private theorem gGauss_mem (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) :
    gGauss L e 4 β ∈ Re4 := by
  refine mul_mem ⟨gU L β ^ (-2 : ℤ), ?_⟩ ⟨_, rfl⟩
  rw [show -(4 : ℂ) / 2 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
  exact Complex.ofReal_zpow _ _

private theorem gPt_mem (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) (i : Fin 10) :
    gPt L e 4 β i ∈ Re4 := by
  fin_cases i
  all_goals exact ⟨_, rfl⟩

private theorem aeval_mem {v : Fin 10 → ℂ} (h : ∀ i, v i ∈ Re4) (P : MvPolynomial (Fin 10) ℤ) :
    MvPolynomial.aeval v P ∈ Re4 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)

private theorem ctInt_im {n : ℕ} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (ν : List ℤ)
    (T : LinComb) (α : Fin n → ℝ) : (ctInt L e ν T 4 α).im = 0 :=
  im_of_mem (mul_mem (mul_mem (prod_mem fun _ _ => pow_mem (real_mem _) _) (gGauss_mem _ _ _))
    (aeval_mem (gPt_mem _ _ _) _))

private theorem ctFac_mem (ν : List ℤ) : ctFac ν ∈ Re4 := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨(((k - 1).toNat.factorial : ℝ))⁻¹, by simp⟩

private theorem orth3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ![x, y, z] ∈ orth (Fin 3) := by
  rw [mem_orth, Fin.forall_fin_succ, Fin.forall_fin_two]
  exact ⟨hx, hy, hz⟩

private theorem ctOne_mem (m : ℤ) (T : LinComb) {x : ℝ} (hx : 0 < x) : ctOne m T 4 x ∈ Re4 :=
  mul_mem (ctFac_mem _) (eInt_mem (fun _ _ => ctInt_im _ _ _ _ _) (orth3 hx one_pos one_pos))

private theorem ctTwoA_mem (m : ℤ) (T : LinComb) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ctTwoA m T 4 x y ∈ Re4 :=
  mul_mem (ctFac_mem _) (eInt_mem (fun _ _ => ctInt_im _ _ _ _ _) (orth3 hx hy one_pos))

private theorem ctTwoB_mem (m m' : ℤ) (T : LinComb) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ctTwoB m m' T 4 x y ∈ Re4 :=
  mul_mem (ctFac_mem _) (eInt_mem (fun _ _ => ctInt_im _ _ _ _ _) (orth3 hx hy one_pos))

private theorem div_mem_of {z : ℂ} {n : ℕ} [n.AtLeastTwo] (h : z ∈ Re4) :
    z / OfNat.ofNat n ∈ Re4 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x / OfNat.ofNat n, by simp⟩

/-- The counterterm density is real. -/
theorem ctDens_four_im {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) : (ctDens 4 a).im = 0 := by
  have h := mem_orth.1 ha
  have o (m : ℤ) (T : LinComb) (i : Fin 3) := ctOne_mem m T (h i)
  have t (m k l : ℤ) (T S : LinComb) (i j : Fin 3) :=
    add_mem (ctTwoA_mem m T (h i) (h j)) (ctTwoB_mem k l S (h i) (h j))
  have f1 (i) : ctF₁ 4 (a i) ∈ Re4 := div_mem_of (o _ _ i)
  have f1' (i) : ctF₁' 4 (a i) ∈ Re4 := div_mem_of (o _ _ i)
  have s1 (i) : ctS₁ 4 (a i) ∈ Re4 := div_mem_of (o _ _ i)
  have s1' (i) : ctS₁' 4 (a i) ∈ Re4 := div_mem_of (o _ _ i)
  have f2 (i j) : ctF₂ 4 (a i) (a j) ∈ Re4 := div_mem_of (t _ _ _ _ _ i j)
  have s2 (i j) : ctS₂ 4 (a i) (a j) ∈ Re4 := div_mem_of (t _ _ _ _ _ i j)
  have v0 (i) : ctV0One 4 (a i) ∈ Re4 := o _ _ i
  have v1 (i) : ctV1One 4 (a i) ∈ Re4 := o _ _ i
  have v2 (i) : ctV2One 4 (a i) ∈ Re4 := o _ _ i
  have w0 (i j) : ctV0Two 4 (a i) (a j) ∈ Re4 := t _ _ _ _ _ i j
  have w1 (i j) : ctV1Two 4 (a i) (a j) ∈ Re4 := t _ _ _ _ _ i j
  refine im_of_mem ?_
  unfold ctDens
  have m {x y : ℂ} (hx : x ∈ Re4) (hy : y ∈ Re4) : x * y ∈ Re4 := mul_mem hx hy
  exact add_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem (sub_mem (neg_mem
    (m (s1 _) (w1 _ _))) (m (f1 _) (w0 _ _))) (m (f2 _ _) (v0 _))) (m (s2 _ _) (v1 _)))
    (m (m (s1 _) (s1' _)) (v1 _))) (m (m (s1 _) (s1 _)) (v2 _))) (m (m (f1 _) (s1 _)) (v1 _)))
    (m (add_mem (m (f1 _) (f1 _)) (m (s1 _) (f1' _))) (v0 _))

/-- **The three-loop vertex density at `d = 4` is real.** -/
theorem crossB_four_im {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) : (crossB ctDens 4 a).im = 0 := by
  refine im_of_mem (mul_mem (half_mem (n := 6)) (sum_mem fun s _ => ?_))
  have hs : a ∘ s ∈ orth (Fin 3) := mem_orth.2 fun i => mem_orth.1 ha (s i)
  exact add_mem (sum_mem fun f _ => mem_of_im (bareRho_four_im f hs))
    (mem_of_im (ctDens_four_im hs))

/-- The density is symmetric in the three photons. -/
theorem crossB_perm (ct : ℂ → (Fin 3 → ℝ) → ℂ) (d : ℂ) (s : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    crossB ct d (a ∘ s) = crossB ct d a := by
  simp only [crossB, photonSym]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft s)
    fun t : Equiv.Perm (Fin 3) => ∑ f, bareRho d f (a ∘ t) + ct d (a ∘ t)

/-! ### The electron parameters -/

/-- A density that is integrable against the regulator is integrable in the electron parameters, at
almost every point of the photon parameters. -/
theorem ae_integrableOn_append {m : ℝ} (hm : 0 < m) {q : ℕ} {B : (Fin (3 + q) → ℝ) → ℂ}
    (h : IntegrableOn (fun α => (setERegulator (phT (3 + q)) m (m, 2 * m) α : ℂ) * B α)
      (posT (3 + q))) :
    ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
      IntegrableOn (fun y => B (Fin.append a y)) (orth (Fin q)) := by
  have hm' := volume_measurePreserving_piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv
  have ha (x : Fin 3 ⊕ Fin q → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv x =
        Fin.append (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    cases j <;> simp
  have hs : MeasurableEquiv.piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv ⁻¹'
      posT (3 + q) = orth (Fin 3 ⊕ Fin q) := by
    ext x
    rw [← orth_eq_posT, Set.mem_preimage, ha, mem_orth, mem_orth, Fin.forall_fin_add, Sum.forall]
    simp
  have h0 := hm'.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (posT (3 + q))
  rw [hs] at h0
  have h1 := (h0.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  have h3 := integrableOn_sum.1 h1
  simp only [Function.comp_def, ha, Sum.elim_inl, Sum.elim_inr, reg_append] at h3
  filter_upwards [h3.prod_right_ae, ae_restrict_mem measurableSet_orth] with a h4 ha
  have hr : setERegulator Finset.univ m (m, 2 * m) a ≠ 0 := by
    refine (Finset.prod_pos fun i _ => sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg ?_))).ne'
    have := mem_orth.1 ha i
    rw [div_self hm.ne', mul_div_cancel_right₀ _ hm.ne']
    linarith
  refine (h4.const_mul ((setERegulator Finset.univ m (m, 2 * m) a : ℂ)⁻¹)).congr
    (.of_forall fun y => ?_)
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr) _

/-- **The electron parameters can be integrated first.** At almost every point of the photon
parameters, the densities of the families at `d = 4` are integrable in the electron parameters.
These are the integrals `eInt` in `bareRho 4`; f3e has the density of f3b, and f3f that of f3d. -/
theorem ae_bareIntegrable : ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
    IntegrableOn (fun y : Fin 5 → ℝ => aTerm .one 4 (Fin.append a y)) (orth (Fin 5)) ∧
    IntegrableOn (fun y : Fin 4 → ℝ => bTerm .one false 4 (Fin.append a y)) (orth (Fin 4)) ∧
    IntegrableOn (fun y : Fin 5 → ℝ => cBare 4 (Fin.append a y)) (orth (Fin 5)) ∧
    IntegrableOn (fun y : Fin 5 → ℝ => dTerm .one 4 (Fin.append a y)) (orth (Fin 5)) ∧
    IntegrableOn (fun y : Fin 4 → ℝ => fgTerm .one 4 (Fin.append a y)) (orth (Fin 4)) ∧
    IntegrableOn (fun y : Fin 3 → ℝ => fhBare 4 (Fin.append a y)) (orth (Fin 3)) ∧
    IntegrableOn (fun y : Fin 4 → ℝ => iTerm .one false 4 (Fin.append a y)) (orth (Fin 4)) ∧
    IntegrableOn (fun y : Fin 3 → ℝ => jBare 4 (Fin.append a y)) (orth (Fin 3)) := by
  let P : QED.WickModel.Params := ⟨1, 0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 0, 0⟩
  have H : BareRegInt P := bareRegInt P
  have r {q : ℕ} {B : (Fin (3 + q) → ℝ) → ℂ} (h : RegInt P B) :=
    ae_integrableOn_append (m := 1) one_pos
      (h 1 (2 * 1) one_pos (by norm_num) (by change (1 : ℝ) < 2 * 1; norm_num))
  filter_upwards [r (q := 5) H.a, r (q := 4) H.b, r (q := 5) H.c, r (q := 5) H.d, r (q := 4) H.g,
    r (q := 3) H.h, r (q := 4) H.i, r (q := 3) H.j] with x a b c d g h i j
  exact ⟨a, b, c, d, g, h, i, j⟩

end QED.FourLoop.SetThree

end
