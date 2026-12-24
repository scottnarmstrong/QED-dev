/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalCert
public import QED.ThreeLoopE.SetEMastersPhysicalValues
public import QED.ThreeLoopD.SetDMastersI3IdentifyI14Poly
public import QED.ThreeLoopD.SetDMastersD8I16Poly
public import QED.DimReg.ThreeLoopVal8BananaPoly
import QED.ThreeLoopD.SetDCertFullFace8Coordinates
import QED.ThreeLoopD.SetDMastersI3IdentifyI12
import QED.ThreeLoopD.SetDMastersI3IdentifyI14
import QED.ThreeLoopD.SetDMastersI3IdentifyI18
import QED.ThreeLoopD.SetDMastersD8I16

/-!
# The shared masters I₁₂, I₁₄, I₁₆, I₁₈ as f3c certificate values

At a label with unit powers a certificate value of the family `f3c` is described by
`F3cIsUnitValue P I n ε`: with the Euclidean sign it is the Gamma factor times the line value of
the Lee–Pomeransky polynomial `P` of the lines present, along some direction in which the integrals
converge. For the four masters shared with set (d), `P` is also the polynomial of a face of the
set (d) family, on which the masters are already identified. Hence each of them is the normalized
f3c value (`setDMasterI12_eq_f3cNormalized` and the three theorems after it), which are the
hypotheses `h12`, `h14`, `h16`, `h18` of `setEPhysicalMasters_I6Rel_of_f3c` and
`setEPhysicalMasters_I7Rel_of_f3c`.

The parameters are ordered as follows, in the lines of Laporta and Remiddi.

* `I₁₂`, `bananaPoly false`: `D₁, D₃, D₇, D₅`.
* `I₁₄`, `i14ActivePoly`: `D₃, D₅, D₆, D₇`.
* `I₁₆`, `d8I16Poly`: `D₃, D₄, D₇, D₈`.
* `I₁₈`, `tadpoleCubePoly`: `D₁, D₄, D₅`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr)
open QED.ThreeLoopD.SetDCertFull (face8HasLinearTerms face8_linear_witness)

namespace QED.ThreeLoopE

/-- The value of `I` at the label `n`, with unit powers on `M` lines whose Lee–Pomeransky
polynomial is `P`, is the Euclidean integral continued along a line of labels in some direction
`(w, h)` along which the integrals converge. -/
def F3cIsUnitValue {M : ℕ} (P : (Fin M → ℝ) → ℝ) (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ)
    (n : List ℤ) (ε : ℂ) : Prop :=
  ∃ (w : Fin M → ℕ) (h : ℕ) (v : ℂ), 0 < h ∧
    (∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) * P x ^ (-(s + h * l.re)))
      (posOrthant M)) ∧
    IsLPLineValue P w h (fun _ => 1) (4 - 2 * ε) v ∧
    (-1) ^ n.sum * I (toVec f3c.nProp n) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - M) * v

/-- **Comparison of the two families.** If `P` is the polynomial of the face `g` of the set (d)
family, on which the label `m` has unit powers, a unit value of `f3c` with polynomial `P` is the
set (d) value at `m`. -/
theorem F3cIsUnitValue.eq_val8Normalized_of_irr {M : ℕ} {P : (Fin M → ℝ) → ℝ}
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ} (hv : F3cIsUnitValue P I n ε)
    (hd : Irr (4 - 2 * ε)) (m : List ℤ) (g : Fin M ↪ Fin 9) (hg : ∀ i, g i ≠ 8)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec 9 m j) (h1 : ∀ i, toVec 9 m (g i) = 1)
    (h0 : ∀ i, 0 ≤ toVec 9 m i) (hmax : ∀ i, max 1 (toVec 9 m i) = 1)
    (hsum : ∑ i, toVec 9 m i = M) (hlin : face8HasLinearTerms m = true)
    (hP : ∀ x, lpPoly.eval (mellinZeroExtend g x) = P x)
    (hpos : ∀ x ∈ posOrthant M, 0 < P x) :
    f3cNormalized I n ε = setDVal8Normalized m ε := by
  obtain ⟨w, h, v, hh, hbase, hl, he⟩ := hv
  have h8 : toVec 9 m 8 = 0 := by
    have hn := mt (ha 8).2 (fun ⟨i, hi⟩ => hg i hi)
    have := h0 8
    omega
  have hPe : (fun x => lpPoly.eval (mellinZeroExtend g x)) = P := funext hP
  have hν : toVec 9 m ∘ g = fun _ => 1 := funext h1
  have H := val8_eq_of_isLPLineValue (toVec 9 m) h0 h8 hd g hg ha
    (fun x hx => (hP x).symm ▸ hpos x hx) (face8_linear_witness m hlin g ha) w h hh
    (by simpa only [hP] using hbase) (v := v) (by rw [hPe, hν]; exact hl)
  have hs : ∑ i, (toVec 9 m i : ℂ) = M := by exact_mod_cast hsum
  rw [f3cNormalized, setDVal8Normalized, he, H, mellinActiveFactor8, hs]
  simp only [hmax, Int.cast_one, Gamma_one, inv_one, Finset.prod_const_one, mul_one,
    div_eq_mul_inv]

theorem F3cIsUnitValue.eq_val8Normalized {M : ℕ} {P : (Fin M → ℝ) → ℝ}
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ} (hv : F3cIsUnitValue P I n ε)
    (him : ε.im ≠ 0) (m : List ℤ) (g : Fin M ↪ Fin 9) (hg : ∀ i, g i ≠ 8)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec 9 m j) (h1 : ∀ i, toVec 9 m (g i) = 1)
    (h0 : ∀ i, 0 ≤ toVec 9 m i) (hmax : ∀ i, max 1 (toVec 9 m i) = 1)
    (hsum : ∑ i, toVec 9 m i = M) (hlin : face8HasLinearTerms m = true)
    (hP : ∀ x, lpPoly.eval (mellinZeroExtend g x) = P x)
    (hpos : ∀ x ∈ posOrthant M, 0 < P x) :
    f3cNormalized I n ε = setDVal8Normalized m ε :=
  hv.eq_val8Normalized_of_irr (irr_dim him) m g hg ha h1 h0 hmax hsum hlin hP hpos

variable {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}

/-- **I₁₂** is the f3c value at its label, at irrational dimensions near four. -/
theorem setDMasterI12_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) I f3cLRI12 ε →
      setDMasterI12 ε = f3cNormalized I f3cLRI12 ε := by
  filter_upwards [setDMasterI12_eq_val8Normalized_of_irr] with ε he hd hv
  exact (he hd).trans (hv.eq_val8Normalized_of_irr hd _ (bananaEmb false) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun x => (bananaPoly_eval false x).symm)
    (bananaPoly_pos false)).symm

/-- **I₁₂** is the f3c value at its label. -/
theorem setDMasterI12_eq_f3cNormalized
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) I f3cLRI12 ε) :
    setDMasterI12 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI12 := by
  exact h.mp (eventually_nonreal_of_irr setDMasterI12_eq_f3cNormalized_of_irr)

/-- **I₁₄** is the f3c value at its label, at irrational dimensions near four. -/
theorem setDMasterI14_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue i14ActivePoly I f3cLRI14 ε → setDMasterI14 ε = f3cNormalized I f3cLRI14 ε := by
  refine Eventually.of_forall fun ε hd hv => (setDMasterI14_eq_val8Normalized_of_irr hd).trans
    (hv.eq_val8Normalized_of_irr hd _ i14ActiveEmb i14ActiveEmb_ne_last i14ActiveEmb_label
      i14Label_active (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) i14ActivePoly_eq i14ActivePoly_pos).symm

/-- **I₁₄** is the f3c value at its label. -/
theorem setDMasterI14_eq_f3cNormalized
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsUnitValue i14ActivePoly I f3cLRI14 ε) :
    setDMasterI14 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI14 := by
  exact h.mp (eventually_nonreal_of_irr setDMasterI14_eq_f3cNormalized_of_irr)

/-- **I₁₆** is the f3c value at its label, at irrational dimensions near four. -/
theorem setDMasterI16_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue d8I16Poly I f3cLRI16 ε → setDMasterI16 ε = f3cNormalized I f3cLRI16 ε := by
  filter_upwards [setDMasterI16_eq_val8Normalized_of_irr] with ε he hd hv
  exact (he hd).trans (hv.eq_val8Normalized_of_irr hd _ d8I16Emb d8I16Emb_ne_last d8I16Emb_label
    d8I16Label_active (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d8I16Poly_eq d8I16Poly_pos).symm

/-- **I₁₆** is the f3c value at its label. -/
theorem setDMasterI16_eq_f3cNormalized
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsUnitValue d8I16Poly I f3cLRI16 ε) :
    setDMasterI16 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI16 := by
  exact h.mp (eventually_nonreal_of_irr setDMasterI16_eq_f3cNormalized_of_irr)

/-- The Lee–Pomeransky polynomial of three unit tadpoles. -/
def tadpoleCubePoly (x : Fin 3 → ℝ) : ℝ := x 0 * x 1 * x 2 * (1 + x 0 + x 1 + x 2)

private def tadpoleCubeEmb : Fin 3 ↪ Fin 9 where
  toFun := ![3, 4, 5]
  inj' := by decide +kernel

private theorem tadpoleCubeEmb_label (j : Fin 9) :
    j ∈ Set.range tadpoleCubeEmb ↔ 0 < toVec 9 SetDCertI3.sdM18.1 j := by
  fin_cases j <;> decide +kernel

private theorem tadpoleCubePoly_eq (x : Fin 3 → ℝ) :
    lpPoly.eval (mellinZeroExtend tadpoleCubeEmb x) = tadpoleCubePoly x := by
  let y := mellinZeroExtend tadpoleCubeEmb x
  have he : SetDCertFull.facePointForLabel8 SetDCertI3.sdM18.1 y = y := by
    funext j
    unfold SetDCertFull.facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off tadpoleCubeEmb x (mt (tadpoleCubeEmb_label j).mp h)).symm
  have h := SetDCertFull.eval_retainFace8Terms SetDCertI3.sdM18.1 lpPolyLit y
  rw [he] at h
  have hr : SetDCertFull.retainFace8Terms SetDCertI3.sdM18.1 lpPolyLit =
      [([0,0,0,1,1,1,0,0,0],1), ([0,0,0,1,1,2,0,0,0],1),
        ([0,0,0,1,2,1,0,0,0],1), ([0,0,0,2,1,1,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 3 = x 0 := mellinZeroExtend_apply tadpoleCubeEmb x 0
  have h1 : y 4 = x 1 := mellinZeroExtend_apply tadpoleCubeEmb x 1
  have h2 : y 5 = x 2 := mellinZeroExtend_apply tadpoleCubeEmb x 2
  simp only [NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly, h0, h1, h2]
  ring

/-- **I₁₈** is the f3c value at its label, at irrational dimensions near four. -/
theorem setDMasterI18_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue tadpoleCubePoly I f3cLRI18 ε →
      setDMasterI18 ε = f3cNormalized I f3cLRI18 ε := by
  refine Eventually.of_forall fun ε hd hv => (setDMasterI18_eq_val8Normalized_of_irr hd).trans
    (hv.eq_val8Normalized_of_irr hd _ tadpoleCubeEmb (by decide +kernel) tadpoleCubeEmb_label
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) tadpoleCubePoly_eq fun x hx => ?_).symm
  have p := mem_posOrthant.mp hx
  have h0 := p 0
  have h1 := p 1
  have h2 := p 2
  unfold tadpoleCubePoly
  positivity

/-- **I₁₈** is the f3c value at its label. -/
theorem setDMasterI18_eq_f3cNormalized
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsUnitValue tadpoleCubePoly I f3cLRI18 ε) :
    setDMasterI18 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI18 := by
  exact h.mp (eventually_nonreal_of_irr setDMasterI18_eq_f3cNormalized_of_irr)

end QED.ThreeLoopE
