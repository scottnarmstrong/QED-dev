/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LowWeight
public import QED.FourLoop.SetThree.ShareLevels
public import QED.ChainProof.SetECtFacValue
public import QED.ThreeLoopE.SetECtNumS0
public import QED.ThreeLoopE.SetECtNumS1
public import QED.ThreeLoopE.SetECtNumChg
import all QED.ChainProof.SetECtFacValue
import QED.ChainProof.SetECtFacInst
import QED.ChainProof.SetECtFacLift
import QED.FourLoop.SetThree.RotateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# One- and two-loop integrals with one weight for each photon

The loop momenta are on the shifted contour `shiftPt I β`, with `0 < β s < √c` and `∑ β s < 2`. The
photon `s` has the function `photonOf w` of its squared momentum, for a weight `w` with
`PhotonWeight c w`; two photons have two independent weights.

* `twoKern`, `oneKern`: a combination `T` of labels of the two-loop families `f2a` (`s = 0`) and
  `f2b` (`s = 1`), or of the one-loop family `f1a`, with the photon functions.
* `twoA_weight`, `twoB_weight`, `one_weight`: their integrals are `π⁴` or `π²` times the integrals
  of `ctTwoA`, `ctTwoB`, `ctOne` against the weights.
* `selfTwo_weight`, `chargeTwo_weight`, `selfOne_zero_weight`, `selfOne_one_weight`,
  `chargeOne_zero_weight`, `chargeOne_one_weight`: the integrals of the traces of the self-energies
  on the shell and of the vertices at zero transfer, in terms of `ctS₂`, `ctF₂`, `ctS₁`, `ctS₁'`,
  `ctF₁`, `ctF₁'`.

In each theorem the hypothesis is that the integral converges absolutely if every photon function is
replaced by a pole of order two, `z ↦ (z + c)⁻²`. For the self-energies and the vertices this is
proved in LowIntegrable.lean.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open QED.Algebra.IBPCert QED.ThreeLoopE
open QED.Algebra.DiracTrace (dotV)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.SetECtProj QED.ChainProof.SetECrossDom QED.ChainProof.SetEThree
open QED.DimReg.DilVal

namespace QED.FourLoop.SetThree

/-! ### Fewer than three loops -/

section Loops

variable {L : ℕ}

private theorem shiftPt_snoc (a : ℂ) (β : Fin L → ℝ) (b : ℝ) (ℓ : Fin (L + 1) → Fin 4 → ℝ)
    (s : Fin L) : shiftPt a (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc =
      shiftPt a β (fun s => ℓ s.castSucc) s := by
  simp [shiftPt]

/-- **An additional Gaussian loop** on the shifted contour gives the factor `π²`. -/
theorem gaussLoop (F : (Fin L → Fin 4 → ℂ) → ℂ) (β : Fin L → ℝ) (b : ℝ) :
    ((Integrable fun ℓ => F (shiftPt I β ℓ)) → Integrable fun ℓ : Fin (L + 1) → Fin 4 → ℝ =>
      F (fun s => shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc) *
        exp (-dotV (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L))
          (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L)))) ∧
      ∫ ℓ : Fin (L + 1) → Fin 4 → ℝ,
        F (fun s => shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc) *
          exp (-dotV (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L))
            (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L))) =
        (Real.pi : ℂ) ^ 2 * ∫ ℓ, F (shiftPt I β ℓ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => Fin 4 → ℝ) (Fin.last L)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  obtain ⟨g1, g2⟩ := integral_exp_shift b
  have hs : ∀ ℓ : Fin (L + 1) → Fin 4 → ℝ,
      (fun s : Fin L => shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc) =
        shiftPt I β fun s => ℓ s.castSucc := fun ℓ => funext fun s => shiftPt_snoc I β b ℓ s
  have hfun : (fun ℓ : Fin (L + 1) → Fin 4 → ℝ =>
      F (fun s => shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc) *
        exp (-dotV (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L))
          (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L)))) =
      (fun z : (Fin 4 → ℝ) × (Fin L → Fin 4 → ℝ) => exp (-dotV (Fin.cons (I * z.1 0 + b)
        (fun j : Fin 3 => (z.1 j.succ : ℂ)) : Fin 4 → ℂ)
          (Fin.cons (I * z.1 0 + b) fun j : Fin 3 => (z.1 j.succ : ℂ))) *
            F (shiftPt I β z.2)) ∘ e := by
    funext ℓ
    rw [hs, mul_comm]
    simp [e, shiftPt, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rfl
  rw [hfun]
  refine ⟨fun h => (he.integrable_comp_emb e.measurableEmbedding).2 (g1.mul_prod h), ?_⟩
  have h3 := he.integral_comp e.measurableEmbedding
    (fun z : (Fin 4 → ℝ) × (Fin L → Fin 4 → ℝ) => exp (-dotV (Fin.cons (I * z.1 0 + b)
      (fun j : Fin 3 => (z.1 j.succ : ℂ)) : Fin 4 → ℂ)
        (Fin.cons (I * z.1 0 + b) fun j : Fin 3 => (z.1 j.succ : ℂ))) * F (shiftPt I β z.2))
  simp only [Function.comp_def]
  rw [h3, Measure.volume_eq_prod, integral_prod_mul (fun k : Fin 4 → ℝ => exp (-dotV
    (Fin.cons (I * k 0 + b) (fun j : Fin 3 => (k j.succ : ℂ)) : Fin 4 → ℂ)
      (Fin.cons (I * k 0 + b) fun j : Fin 3 => (k j.succ : ℂ)))) fun k => F (shiftPt I β k), g2]

/-- A property of the first `L` of `L + 1` loop momenta that holds almost everywhere. -/
private theorem ae_low {p : (Fin L → Fin 4 → ℝ) → Prop}
    (h : ∀ᵐ ℓ : Fin (L + 1) → Fin 4 → ℝ, p fun s => ℓ s.castSucc) : ∀ᵐ ℓ, p ℓ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => Fin 4 → ℝ) (Fin.last L)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have h1 := he.symm.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  filter_upwards [hx] with y hy
  convert hy using 2 with s
  simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The energies of the shifted contour for photon functions that are regular for `Re z > -c`. -/
def LowContour (c : ℝ) (β : Fin L → ℝ) : Prop :=
  (∀ s, 0 < β s ∧ β s < Real.sqrt c) ∧ ∑ s, β s < 2

private theorem LowContour.snoc {c : ℝ} {β : Fin L → ℝ} (h : LowContour c β) (hc : 0 < c) :
    ∃ b, LowContour c (Fin.snoc β b : Fin (L + 1) → ℝ) := by
  have h1 := Real.sqrt_pos.2 hc
  obtain ⟨b, h2, h3⟩ := exists_between (lt_min h1 (sub_pos.2 h.2))
  refine ⟨b, fun s => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun s => ?_) s
    · simpa using ⟨h2, h3.trans_le (min_le_left _ _)⟩
    · simpa using h.1 s
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    linarith [h3.trans_le (min_le_right _ _)]

end Loops

/-! ### Labels with photon functions -/

/-- The photon function `g` at the momentum `k`, times the denominator `k²`. -/
noncomputable def lineFun (g : ℂ → ℂ) (k : Fin 4 → ℂ) : ℂ := dotV k k * g (dotV k k)

/-- A pole of order two in the squared momentum. -/
noncomputable def poleTwo (c : ℝ) (z : ℂ) : ℂ := ((z + c) ^ 2)⁻¹

/-- The labels `T` of the two-loop family `f2a` (`s = 0`) or `f2b` (`s = 1`) with the functions `g`
and `h` of the two photons. -/
noncomputable def twoKern (s : Fin 2) (T : LinComb) (g h : ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ) : ℂ :=
  LinComb.eval (seCtEvalKira (seCtDen2 s (k 0) (k 1))) 4 T * (lineFun g (k 0) * lineFun h (k 1))

/-- The labels `T` of the one-loop family `f1a` with the function `g` of the photon. -/
noncomputable def oneKern (T : LinComb) (g : ℂ → ℂ) (k : Fin 1 → Fin 4 → ℂ) : ℂ :=
  LinComb.eval (seCtEvalKira (seCtDen1 (k 0))) 4 T * lineFun g (k 0)

private theorem denW_photon (f : Fin 10) (w : Fin 3 → Fin 4 → ℂ) (c : Fin 3) :
    denW f w (phLine c) = dotV (w c) (w c) := by
  have h : seTraceMomentum f (w 0) (w 1) (w 2) (c.castLE (by decide)) = w c := by
    unfold seTraceMomentum
    simp only [(coeffs_photon f c _).1]
    fin_cases c <;> simp
  simp only [denW, phLine, seTraceDen, h, (coeffs_photon f c 0).2, Int.cast_zero, add_zero]

private theorem kern_twoA (T : LinComb) (G : Fin 9 → ℂ → ℂ) (w : Fin 3 → Fin 4 → ℂ) :
    labelKern {0, 1} 1 (ctPad2 T) G (denW 0 w) =
      twoKern 0 T (G 0) (G 1) (fun s => w s.castSucc) * exp (-dotV (w (Fin.last 2))
        (w (Fin.last 2))) := by
  rw [labelKern, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide, Finset.sum_singleton,
    Finset.prod_pair (by decide), denW_photon, denW_photon, denW_photon,
    eval_pad2 (D := fun i => denW 0 w ((1 : Equiv.Perm (Fin 9)) i)) (den_two_zero w)]
  exact mul_right_comm _ _ _

private theorem kern_twoB (T : LinComb) (G : Fin 9 → ℂ → ℂ) (w : Fin 3 → Fin 4 → ℂ) :
    labelKern {0, 1} (Equiv.swap 5 6) (ctPad2 T) G (denW 7 w) =
      twoKern 1 T (G 0) (G 1) (fun s => w s.castSucc) * exp (-dotV (w (Fin.last 2))
        (w (Fin.last 2))) := by
  have hd : seCtDen2 1 (w 0) (w 1) = ![denW 7 w (Equiv.swap 5 6 0), denW 7 w (Equiv.swap 5 6 1),
      denW 7 w (Equiv.swap 5 6 3), denW 7 w (Equiv.swap 5 6 4), denW 7 w (Equiv.swap 5 6 5)] :=
    den_two_one w
  rw [labelKern, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide, Finset.sum_singleton,
    Finset.prod_pair (by decide), denW_photon, denW_photon, denW_photon,
    eval_pad2 (D := fun i => denW 7 w (Equiv.swap 5 6 i)) hd]
  exact mul_right_comm _ _ _

private theorem kern_one (T : LinComb) (G : Fin 9 → ℂ → ℂ) (w : Fin 3 → Fin 4 → ℂ) :
    labelKern {0} 1 (ctPad1 T) G (denW 0 w) =
      oneKern T (G 0) (fun s => w s.castSucc.castSucc) * exp (-dotV (w (Fin.last 1).castSucc)
        (w (Fin.last 1).castSucc)) * exp (-dotV (w (Fin.last 2)) (w (Fin.last 2))) := by
  rw [labelKern, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.prod_singleton, denW_photon, denW_photon, denW_photon,
    eval_pad1 (D := fun i => denW 0 w ((1 : Equiv.Perm (Fin 9)) i)) (den_one w), neg_add, exp_add]
  have key : ∀ x p a b : ℂ, x * (a * b) * p = x * p * a * b := fun x p a b => by ring
  exact key _ _ _ _

private theorem pi_two_ne : (Real.pi : ℂ) ^ 2 ≠ 0 :=
  pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)

/-! ### The labels -/

section Labels

variable {c : ℝ} {w v : ℝ → ℝ} {m : ℤ} {T : LinComb}

/-- **The labels of `f2a`** with the weights `w` and `v` of the two photons. -/
theorem twoA_weight (hm : m ∈ [1, 2, 3])
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m, m, m]) = true)
    (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ} (hβ : LowContour c β)
    (hint : Integrable fun ℓ => twoKern 0 T (poleTwo c) (poleTwo c) (shiftPt I β ℓ)) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctTwoA m T 4 p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ ℓ, twoKern 0 T (photonOf w) (photonOf v) (shiftPt I β ℓ) =
        (Real.pi : ℂ) ^ 4 * twoW w v (ctTwoA m T 4) := by
  obtain ⟨b, hb⟩ := hβ.snoc hw.pos
  let W : Fin 9 → ℝ → ℝ := fun i => if i = 0 then w else v
  have hW : ∀ i, PhotonWeight c (W i) := fun i => by
    by_cases h : i = 0 <;> simp only [W, h, ite_true, ite_false] <;> assumption
  obtain ⟨g1, g2⟩ := caseValue (ctCase_twoA hm) hT hw.pos hW hb (by
    simp only [kern_twoA]
    exact (gaussLoop (twoKern 0 T (poleTwo c) (poleTwo c)) β b).1 hint)
  simp only [kern_twoA] at g2
  rw [(gaussLoop (twoKern 0 T (photonOf (W 0)) (photonOf (W 1))) β b).2] at g2
  have h3 := g1.const_mul (ctFac [m, m, m])
  obtain ⟨g3, g4⟩ := integral_orth_two (g := fun p => ((w p.1 : ℂ) * v p.2) *
    ctTwoA m T 4 p.1 p.2) (fun a => by
      rw [photonRegulator, Fin.prod_univ_two, ctTwoA, ctPadTwo]
      change ctFac [m, m, m] * (((w (a 0) * v (a 1) : ℝ) : ℂ) * _) = _
      push_cast
      ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_left_cancel₀ pi_two_ne ?_
  rw [twoW, ← g4]
  change _ * ((Real.pi : ℂ) ^ 2 * ∫ ℓ, twoKern 0 T (photonOf w) (photonOf v) (shiftPt I β ℓ)) = _
    at g2
  linear_combination ctFac [m, m, m] * g2 - (Real.pi : ℂ) ^ 2 *
    (∫ ℓ, twoKern 0 T (photonOf w) (photonOf v) (shiftPt I β ℓ)) * fac_twoA hm

/-- **The labels of `f2b`** with the weights `w` and `v` of the two photons. -/
theorem twoB_weight (hm : m ∈ [1, 2, 3])
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m + 1, m]) = true)
    (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ} (hβ : LowContour c β)
    (hint : Integrable fun ℓ => twoKern 1 T (poleTwo c) (poleTwo c) (shiftPt I β ℓ)) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctTwoB (m + 1) m T 4 p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ ℓ, twoKern 1 T (photonOf w) (photonOf v) (shiftPt I β ℓ) =
        (Real.pi : ℂ) ^ 4 * twoW w v (ctTwoB (m + 1) m T 4) := by
  obtain ⟨b, hb⟩ := hβ.snoc hw.pos
  let W : Fin 9 → ℝ → ℝ := fun i => if i = 0 then w else v
  have hW : ∀ i, PhotonWeight c (W i) := fun i => by
    by_cases h : i = 0 <;> simp only [W, h, ite_true, ite_false] <;> assumption
  obtain ⟨g1, g2⟩ := caseValue (ctCase_twoB hm) hT hw.pos hW hb (by
    simp only [kern_twoB]
    exact (gaussLoop (twoKern 1 T (poleTwo c) (poleTwo c)) β b).1 hint)
  simp only [kern_twoB] at g2
  rw [(gaussLoop (twoKern 1 T (photonOf (W 0)) (photonOf (W 1))) β b).2] at g2
  have h3 := g1.const_mul (ctFac [m + 1, m])
  obtain ⟨g3, g4⟩ := integral_orth_two (g := fun p => ((w p.1 : ℂ) * v p.2) *
    ctTwoB (m + 1) m T 4 p.1 p.2) (fun a => by
      rw [photonRegulator, Fin.prod_univ_two, ctTwoB, ctPadTwo]
      change ctFac [m + 1, m] * (((w (a 0) * v (a 1) : ℝ) : ℂ) * _) = _
      push_cast
      ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_left_cancel₀ pi_two_ne ?_
  rw [twoW, ← g4]
  change _ * ((Real.pi : ℂ) ^ 2 * ∫ ℓ, twoKern 1 T (photonOf w) (photonOf v) (shiftPt I β ℓ)) = _
    at g2
  linear_combination ctFac [m + 1, m] * g2 - (Real.pi : ℂ) ^ 2 *
    (∫ ℓ, twoKern 1 T (photonOf w) (photonOf v) (shiftPt I β ℓ)) * fac_twoB hm

/-- **The labels of `f1a`** with the weight `w` of the photon. -/
theorem one_weight (hm : m ∈ [1, 2, 3, 4])
    (hT : (ctPad1 T).all (ctOk {0, 1, 2, 3} [1, 0, 0, m]) = true)
    (hw : PhotonWeight c w) {β : Fin 1 → ℝ} (hβ : LowContour c β)
    (hint : Integrable fun ℓ => oneKern T (poleTwo c) (shiftPt I β ℓ)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctOne m T 4 a) (Ioi 0) ∧
      ∫ ℓ, oneKern T (photonOf w) (shiftPt I β ℓ) =
        (Real.pi : ℂ) ^ 2 * oneW w (ctOne m T 4) := by
  obtain ⟨b, hb⟩ := hβ.snoc hw.pos
  obtain ⟨b', hb'⟩ := hb.snoc hw.pos
  let F (g : ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ) : ℂ :=
    oneKern T g (fun s => k s.castSucc) * exp (-dotV (k (Fin.last 1)) (k (Fin.last 1)))
  obtain ⟨g1, g2⟩ := caseValue (ctCase_one hm) hT hw.pos (W := fun _ => w) (fun _ => hw) hb' (by
    simp only [kern_one]
    exact (gaussLoop (F (poleTwo c)) _ b').1 ((gaussLoop (oneKern T (poleTwo c)) β b).1 hint))
  have e : ∫ k, labelKern {0} 1 (ctPad1 T) (fun _ => photonOf w)
      (denW 0 (shiftPt I (Fin.snoc (Fin.snoc β b : Fin 2 → ℝ) b' : Fin 3 → ℝ) k)) =
        (Real.pi : ℂ) ^ 2 * ((Real.pi : ℂ) ^ 2 * ∫ ℓ, oneKern T (photonOf w) (shiftPt I β ℓ)) := by
    simp only [kern_one]
    exact ((gaussLoop (F (photonOf w)) _ b').2).trans
      (congrArg _ (gaussLoop (oneKern T (photonOf w)) β b).2)
  rw [e] at g2
  have h3 := g1.const_mul (ctFac [m])
  obtain ⟨g3, g4⟩ := integral_orth_one (g := fun x => (w x : ℂ) * ctOne m T 4 x) (fun a => by
    rw [photonRegulator, Fin.prod_univ_one, ThreeLoopE.ctOne, ctPadOne]
    ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_left_cancel₀ (mul_ne_zero pi_two_ne pi_two_ne) ?_
  rw [oneW, ← g4]
  linear_combination ctFac [m] * g2 - (Real.pi : ℂ) ^ 2 * ((Real.pi : ℂ) ^ 2 *
    ∫ ℓ, oneKern T (photonOf w) (shiftPt I β ℓ)) * fac_one hm

end Labels

/-! ### The traces -/

private theorem eval_append (J : List ℤ → ℂ) (d : ℂ) (S T : LinComb) :
    LinComb.eval J d (S ++ T) = LinComb.eval J d S + LinComb.eval J d T := by
  induction S with
  | nil => simp
  | cons t S ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

section Traces

variable {c : ℝ} {w v : ℝ → ℝ}

/-- On the shifted contour the denominators of the two-loop families do not vanish, except on a set
of measure zero. -/
theorem ae_den_two (hc : 0 < c) {β : Fin 2 → ℝ} (hβ : LowContour c β) (s : Fin 2) :
    ∀ᵐ ℓ, ∀ i, seCtDen2 s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) i ≠ 0 := by
  obtain ⟨b, hb⟩ := hβ.snoc hc
  have hs := Real.sqrt_pos.2 hc
  refine ae_low (p := fun ℓ => ∀ i, seCtDen2 s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) i ≠ 0) ?_
  have h0 (ℓ : Fin 3 → Fin 4 → ℝ) (a : Fin 2) : shiftPt I β (fun s => ℓ s.castSucc) a =
      shiftPt I (Fin.snoc β b : Fin 3 → ℝ) ℓ a.castSucc := (shiftPt_snoc I β b ℓ a).symm
  fin_cases s
  · filter_upwards [ae_den_ne_zero 0 hs hb] with ℓ hℓ i
    rw [h0, h0]
    change seCtDen2 0 (shiftPt I (Fin.snoc β b : Fin 3 → ℝ) ℓ 0)
      (shiftPt I (Fin.snoc β b : Fin 3 → ℝ) ℓ 1) i ≠ 0
    rw [den_two_zero]
    fin_cases i <;> exact hℓ _
  · filter_upwards [ae_den_ne_zero 7 hs hb] with ℓ hℓ i
    rw [h0, h0]
    change seCtDen2 1 (shiftPt I (Fin.snoc β b : Fin 3 → ℝ) ℓ 0)
      (shiftPt I (Fin.snoc β b : Fin 3 → ℝ) ℓ 1) i ≠ 0
    rw [den_two_one]
    fin_cases i <;> exact hℓ _

/-- On the shifted contour the denominators of the one-loop family do not vanish, except on a set of
measure zero. -/
theorem ae_den_one (hc : 0 < c) {β : Fin 1 → ℝ} (hβ : LowContour c β) :
    ∀ᵐ ℓ, ∀ i, seCtDen1 (shiftPt I β ℓ 0) i ≠ 0 := by
  obtain ⟨b, hb⟩ := hβ.snoc hc
  refine ae_low (p := fun ℓ => ∀ i, seCtDen1 (shiftPt I β ℓ 0) i ≠ 0) ?_
  filter_upwards [ae_den_two hc hb 0] with ℓ hℓ i
  have h0 : shiftPt I β (fun s => ℓ s.castSucc) 0 =
      shiftPt I (Fin.snoc β b : Fin 2 → ℝ) ℓ 0 := (shiftPt_snoc I β b ℓ 0).symm
  rw [h0]
  fin_cases i
  · simpa [seCtDen1, seCtDen2, seCtMom2] using hℓ 0
  · simpa [seCtDen1, seCtDen2, seCtMom2] using hℓ 2

/-- A two-loop trace that is `z` times the labels `T s`, with both skeletons. -/
private theorem two_trace {z : ℂ} (hz : z ≠ 0) {S : Fin 2 → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    {T : Fin 2 → LinComb} (hS : ∀ s k₁ k₂, (∀ i, seCtDen2 s k₁ k₂ i ≠ 0) →
      S s k₁ k₂ = z * LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (T s)) (hc : 0 < c)
    {β : Fin 2 → ℝ} (hβ : LowContour c β) (s : Fin 2)
    (hint : Integrable fun ℓ => S s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
      (lineFun (poleTwo c) (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 1))) :
    (Integrable fun ℓ => twoKern s (T s) (poleTwo c) (poleTwo c) (shiftPt I β ℓ)) ∧
      ∀ g h : ℂ → ℂ, ∫ ℓ, S s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
        (lineFun g (shiftPt I β ℓ 0) * lineFun h (shiftPt I β ℓ 1)) =
          z * ∫ ℓ, twoKern s (T s) g h (shiftPt I β ℓ) := by
  constructor
  · refine (hint.const_mul z⁻¹).congr ?_
    filter_upwards [ae_den_two hc hβ s] with ℓ hℓ
    rw [hS s _ _ hℓ, twoKern, mul_assoc, inv_mul_cancel_left₀ hz]
  · intro g h
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_den_two hc hβ s] with ℓ hℓ
    rw [hS s _ _ hℓ, twoKern, mul_assoc]

/-- A one-loop trace that is `z` times the labels `T`. -/
private theorem one_trace {z : ℂ} (hz : z ≠ 0) {S : (Fin 4 → ℂ) → ℂ} {T : LinComb}
    (hS : ∀ k, (∀ i, seCtDen1 k i ≠ 0) → S k = z * LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 T)
    {m : ℤ} (hm : m ∈ [1, 2, 3, 4])
    (hT : (ctPad1 T).all (ctOk {0, 1, 2, 3} [1, 0, 0, m]) = true) (hw : PhotonWeight c w)
    {β : Fin 1 → ℝ} (hβ : LowContour c β)
    (hint : Integrable fun ℓ => S (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 0)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctOne m T 4 a) (Ioi 0) ∧
      ∫ ℓ, S (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
        z * ((Real.pi : ℂ) ^ 2 * oneW w (ctOne m T 4)) := by
  have h1 : Integrable fun ℓ => oneKern T (poleTwo c) (shiftPt I β ℓ) := by
    refine (hint.const_mul z⁻¹).congr ?_
    filter_upwards [ae_den_one hw.pos hβ] with ℓ hℓ
    rw [hS _ hℓ, oneKern, mul_assoc, inv_mul_cancel_left₀ hz]
  obtain ⟨h2, h3⟩ := one_weight hm hT hw hβ h1
  refine ⟨h2, ?_⟩
  rw [← h3, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_den_one hw.pos hβ] with ℓ hℓ
  rw [hS _ hℓ, oneKern, mul_assoc]

private theorem oneW_smul (z : ℂ) (g : ℝ → ℂ) : oneW w (fun a => z * g a) = z * oneW w g := by
  rw [oneW, oneW, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun a => by ring)

/-- **The two two-loop self-energies on the shell** with the weights `w` and `v` of the photons. -/
theorem selfTwo_weight (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ}
    (hβ : LowContour c β)
    (hint : ∀ s, Integrable fun ℓ => seCtSelf s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
      (lineFun (poleTwo c) (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 1))) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctS₂ 4 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ∑ s, ∫ ℓ, seCtSelf s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
        (lineFun (photonOf w) (shiftPt I β ℓ 0) * lineFun (photonOf v) (shiftPt I β ℓ 1)) =
          -4 * (Real.pi : ℂ) ^ 4 * twoW w v (ctS₂ 4) := by
  have h := two_trace (z := -2) (by norm_num) (S := seCtSelf)
    (T := fun s => seCtS0Target s ++ seCtS0Rem s)
    (fun s k₁ k₂ hk => by rw [seCtSelf_eq s hk, eval_append]) hw.pos hβ
  obtain ⟨iA, gA⟩ := twoA_weight (m := 1) (by simp)
    (ctOk_twoA (1, f2aS0Target ++ ctF2aS0Rem) (by simp)) hw hv hβ (h 0 (hint 0)).1
  obtain ⟨iB, gB⟩ := twoB_weight (m := 1) (by simp)
    (ctOk_twoB (1, f2bS0Target ++ F2bBare.s0Completion) (by simp)) hw hv hβ (h 1 (hint 1)).1
  have e : ∀ p : ℝ × ℝ, ((w p.1 : ℂ) * v p.2) * ctS₂ 4 p.1 p.2 =
      1 / 2 * (((w p.1 : ℂ) * v p.2) * ctTwoA 1 (f2aS0Target ++ ctF2aS0Rem) 4 p.1 p.2 +
        ((w p.1 : ℂ) * v p.2) *
          ctTwoB (1 + 1) 1 (f2bS0Target ++ F2bBare.s0Completion) 4 p.1 p.2) := fun p => by
    rw [ctS₂, show (1 : ℤ) + 1 = 2 from rfl]
    ring
  refine ⟨((iA.add iB).const_mul (1 / 2)).congr (.of_forall fun p => (e p).symm), ?_⟩
  rw [Fin.sum_univ_two, (h 0 (hint 0)).2, (h 1 (hint 1)).2]
  refine (congrArg₂ (fun a b : ℂ => -2 * a + -2 * b) gA gB).trans ?_
  rw [twoW, twoW, twoW, integral_congr_ae (.of_forall e), integral_const_mul, integral_add iA iB]
  ring

/-- **The six two-loop vertices at zero transfer** with the weights `w` and `v` of the photons. -/
theorem chargeTwo_weight (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ}
    (hβ : LowContour c β)
    (hint : ∀ s, Integrable fun ℓ => (∑ j, seCtChg s j (shiftPt I β ℓ 0) (shiftPt I β ℓ 1)) *
      (lineFun (poleTwo c) (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 1))) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctF₂ 4 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ∑ s, ∫ ℓ, (∑ j, seCtChg s j (shiftPt I β ℓ 0) (shiftPt I β ℓ 1)) *
        (lineFun (photonOf w) (shiftPt I β ℓ 0) * lineFun (photonOf v) (shiftPt I β ℓ 1)) =
          4 * (Real.pi : ℂ) ^ 4 * twoW w v (ctF₂ 4) := by
  have h := two_trace (z := 1 / 2) (by norm_num) (S := fun s k₁ k₂ => ∑ j, seCtChg s j k₁ k₂)
    (T := ctChgLab) (fun s k₁ k₂ hk => by rw [← seCtChg_eq s hk]; ring) hw.pos hβ
  obtain ⟨iA, gA⟩ := twoA_weight (m := 2) (by simp)
    (ctOk_twoA (2, f2aV0tTarget ++ ctF2aV0tRem) (by simp)) hw hv hβ (h 0 (hint 0)).1
  obtain ⟨iB, gB⟩ := twoB_weight (m := 2) (by simp)
    (ctOk_twoB (2, f2bV0tTarget ++ F2bBare.v0tCompletion) (by simp)) hw hv hβ (h 1 (hint 1)).1
  have e : ∀ p : ℝ × ℝ, ((w p.1 : ℂ) * v p.2) * ctF₂ 4 p.1 p.2 =
      1 / 8 * (((w p.1 : ℂ) * v p.2) * ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) 4 p.1 p.2 +
        ((w p.1 : ℂ) * v p.2) *
          ctTwoB (2 + 1) 2 (f2bV0tTarget ++ F2bBare.v0tCompletion) 4 p.1 p.2) := fun p => by
    rw [ctF₂, show (2 : ℤ) + 1 = 3 from rfl]
    ring
  refine ⟨((iA.add iB).const_mul (1 / 8)).congr (.of_forall fun p => (e p).symm), ?_⟩
  rw [Fin.sum_univ_two, (h 0 (hint 0)).2, (h 1 (hint 1)).2]
  refine (congrArg₂ (fun a b : ℂ => 1 / 2 * a + 1 / 2 * b) gA gB).trans ?_
  rw [twoW, twoW, twoW, integral_congr_ae (.of_forall e), integral_const_mul, integral_add iA iB]
  ring

section One

variable (hw : PhotonWeight c w) {β : Fin 1 → ℝ} (hβ : LowContour c β)
include hw hβ

/-- **The one-loop self-energy on the shell** with the weight `w` of the photon. -/
theorem selfOne_zero_weight (hint : Integrable fun ℓ => seCtSelfOne 0 (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctS₁ 4 a) (Ioi 0) ∧
      ∫ ℓ, seCtSelfOne 0 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
        -4 * (Real.pi : ℂ) ^ 2 * oneW w (ctS₁ 4) := by
  obtain ⟨h1, h2⟩ := one_trace (z := -2) (by norm_num) (S := seCtSelfOne 0)
    (T := f1aS0Target ++ ctF1aS0Rem) (fun k hk => by rw [seCtSelfOne_zero hk, eval_append]; rfl)
    (m := 1) (by simp) (ctOk_one (1, f1aS0Target ++ ctF1aS0Rem) (by simp)) hw hβ hint
  have e : ThreeLoopE.ctOne 1 (f1aS0Target ++ ctF1aS0Rem) 4 = fun a => 2 * ctS₁ 4 a :=
    funext fun a => by rw [ctS₁]; ring
  rw [e] at h1 h2
  refine ⟨(h1.const_mul (1 / 2)).congr (.of_forall fun a => by simp only; ring), ?_⟩
  rw [h2, oneW_smul]
  ring

/-- **The one-loop self-energy on the shell with a unit insertion.** -/
theorem selfOne_one_weight (hint : Integrable fun ℓ => seCtSelfOne 1 (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctS₁' 4 a) (Ioi 0) ∧
      ∫ ℓ, seCtSelfOne 1 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
        4 * (Real.pi : ℂ) ^ 2 * oneW w (ctS₁' 4) := by
  obtain ⟨h1, h2⟩ := one_trace (z := 2) (by norm_num) (S := seCtSelfOne 1) (T := f1aS1Target)
    (fun k hk => seCtSelfOne_one hk) (m := 2) (by simp) (ctOk_one (2, f1aS1Target) (by simp))
    hw hβ hint
  have e : ThreeLoopE.ctOne 2 f1aS1Target 4 = fun a => 2 * ctS₁' 4 a :=
    funext fun a => by rw [ctS₁']; ring
  rw [e] at h1 h2
  refine ⟨(h1.const_mul (1 / 2)).congr (.of_forall fun a => by simp only; ring), ?_⟩
  rw [h2, oneW_smul]
  ring

/-- **The one-loop vertex at zero transfer** with the weight `w` of the photon. -/
theorem chargeOne_zero_weight (hint : Integrable fun ℓ => seCtChgOne 0 (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctF₁ 4 a) (Ioi 0) ∧
      ∫ ℓ, seCtChgOne 0 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
        4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁ 4) := by
  obtain ⟨h1, h2⟩ := one_trace (z := 1 / 2) (by norm_num) (S := seCtChgOne 0)
    (T := f1aV0tTarget ++ ctF1aV0tRem) (fun k hk => by rw [← seCtChgOne_zero hk]; ring)
    (m := 2) (by simp) (ctOk_one (2, f1aV0tTarget ++ ctF1aV0tRem) (by simp)) hw hβ hint
  have e : ThreeLoopE.ctOne 2 (f1aV0tTarget ++ ctF1aV0tRem) 4 = fun a => 8 * ctF₁ 4 a :=
    funext fun a => by rw [ctF₁]; ring
  rw [e] at h1 h2
  refine ⟨(h1.const_mul (1 / 8)).congr (.of_forall fun a => by simp only; ring), ?_⟩
  rw [h2, oneW_smul]
  ring

/-- **The one-loop vertex at zero transfer with a unit insertion.** -/
theorem chargeOne_one_weight (hint : Integrable fun ℓ => seCtChgOne 1 (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0)) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * ctF₁' 4 a) (Ioi 0) ∧
      ∫ ℓ, seCtChgOne 1 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
        -4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁' 4) := by
  obtain ⟨h1, h2⟩ := one_trace (z := -1 / 2) (by norm_num) (S := seCtChgOne 1) (T := f1aV1tTarget)
    (fun k hk => by linear_combination seCtChgOne_one hk / 2) (m := 3) (by simp)
    (ctOk_one (3, f1aV1tTarget) (by simp)) hw hβ hint
  have e : ThreeLoopE.ctOne 3 f1aV1tTarget 4 = fun a => 8 * ctF₁' 4 a :=
    funext fun a => by rw [ctF₁']; ring
  rw [e] at h1 h2
  refine ⟨(h1.const_mul (1 / 8)).congr (.of_forall fun a => by simp only; ring), ?_⟩
  rw [h2, oneW_smul]
  ring

end One

end Traces

end QED.FourLoop.SetThree

end
