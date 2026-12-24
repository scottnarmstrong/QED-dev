/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMass
public import QED.ThreeLoopE.SetECtLowChk
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterterm integrands as numerators of the massive two-loop block

A label table on the lines of f2a or f2b, lifted to common powers, is a polynomial in the two means
and the three covariances of the photon momenta.

* `gPoly ν N`: the numerator `N` of `LabelNum.nChk` as a `CPoly` in the atoms of `massTwoTab`, with
  the powers `ν` of the electron parameters.
* `ctInt_mass`: an integrand `ctInt` on lines with the Gaussian form of the block, whose numerator
  passes `nChk`, is `gPoly ν N` times the weight of the massive two-loop block.
-/

@[expose] public section

open MeasureTheory QED.Algebra.IBPCert QED.DimReg.DilVal
open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree QED.ChainProof.SetDModel MvPolynomial

namespace QED.ChainProof.SetECrossMaj

/-! ### The numerator -/

/-- The power of the atom `j` in a monomial of `nChk`. -/
def gExp : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: m, j => (if p.1 = j then p.2 else 0) + gExp m j

/-- The monomial of `massTwoTab`: powers `ν` of the electrons, `m` of the atoms `S₀, S₁, R₀₀, -R₀₁,
R₁₁`, and `i` of `d / 2`. -/
def gMono (ν : List ℕ) (m : List (ℕ × ℕ)) (i : ℕ) : Mono :=
  ν ++ [0, 0, gExp m 2, gExp m 4, gExp m 1, gExp m 0, gExp m 3, i]

/-- One term: the coefficient is a polynomial in `d`. -/
def gTerm (ν : List ℕ) (m : List (ℕ × ℕ)) : ℕ → List ℤ → CPoly
  | _, [] => []
  | i, c :: l => (gMono ν m i, c * 2 ^ i * (-1) ^ gExp m 3) :: gTerm ν m (i + 1) l

/-- The numerator `N` in the atoms of `massTwoTab`. -/
def gPoly (ν : List ℕ) (N : List (List ℤ × List (ℕ × ℕ))) : CPoly :=
  N.flatMap fun t => gTerm ν t.2 0 t.1

private theorem eval_app (p r : Mono) (v : ℕ → ℝ) :
    Mono.eval (p ++ r) v = Mono.eval p v * Mono.eval r fun i => v (p.length + i) := by
  induction p generalizing v with
  | nil => simp [Mono.eval_nil]
  | cons e p ih =>
    rw [List.cons_append, Mono.eval_cons, ih, Mono.eval_cons, mul_assoc]
    simp only [List.length_cons, Nat.add_right_comm, Nat.add_assoc]

private theorem prod_exp (f : ℕ → ℂ) (m : List (ℕ × ℕ)) (h : ∀ p ∈ m, p.1 < 5) :
    (m.map fun p => f p.1 ^ p.2).prod =
      f 0 ^ gExp m 0 * f 1 ^ gExp m 1 * f 2 ^ gExp m 2 * f 3 ^ gExp m 3 * f 4 ^ gExp m 4 := by
  induction m with
  | nil => simp [gExp]
  | cons p m ih =>
    rw [List.map_cons, List.prod_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    have hp := h p List.mem_cons_self
    obtain ⟨j, k⟩ := p
    simp only [gExp]
    simp only at hp
    interval_cases j <;> simp [pow_add] <;> ring

section Eval

variable {q : List (ℤ × ℤ)} {a b : ℝ} {ν : List ℕ}

/-- The atoms `S₀, S₁, R₀₀, -R₀₁, R₁₁` of a massive two-loop block. -/
noncomputable def gAtm (q : List (ℤ × ℤ)) (a b : ℝ) (x : Fin q.length → ℝ) : ℕ → ℝ
  | 0 => loopS (vtxU q) (vtxV q) a b x 0
  | 1 => loopS (vtxU q) (vtxV q) a b x 1
  | 2 => loopR (vtxU q) (vtxV q) a b x 0
  | 3 => -loopR (vtxU q) (vtxV q) a b x 1
  | _ => loopR (vtxU q) (vtxV q) a b x 2

private theorem eval_gMono (hν : ν.length = q.length) (m : List (ℕ × ℕ)) (i : ℕ) (s : ℝ)
    (x : Fin q.length → ℝ) : (gMono ν m i).eval (fun j => mtAtom q a b s j x) =
      Mono.eval ν (fun j => mtAtom q a b s j x) * (gAtm q a b x 2 ^ gExp m 2 *
        gAtm q a b x 4 ^ gExp m 4 * gAtm q a b x 1 ^ gExp m 1 * gAtm q a b x 0 ^ gExp m 0 *
          (-gAtm q a b x 3) ^ gExp m 3 * s ^ i) := by
  rw [gMono, eval_app, hν]
  simp only [Mono.eval_cons, Mono.eval_nil, mtAtom_add, gAtm, Nat.zero_add, neg_neg]
  ring

private theorem eval_gTerm (hν : ν.length = q.length) (m : List (ℕ × ℕ)) (hm : ∀ p ∈ m, p.1 < 5)
    (d : ℝ) (x : Fin q.length → ℝ) (l : List ℤ) (i : ℕ) :
    ((gTerm ν m i l).eval (fun j => mtAtom q a b (d / 2) j x) : ℂ) =
      Mono.eval ν (fun j => mtAtom q a b (d / 2) j x) * d ^ i * (ThmR.evC l d *
        (m.map fun p => (gAtm q a b x p.1 : ℂ) ^ p.2).prod) := by
  induction l generalizing i with
  | nil => simp [gTerm, CPoly.eval_nil, ThmR.evC]
  | cons c l ih =>
    rw [gTerm, CPoly.eval_cons, Complex.ofReal_add, ih, eval_gMono hν,
      prod_exp (fun j => (gAtm q a b x j : ℂ)) m hm, ThmR.evC]
    have h1 : ((-gAtm q a b x 3) ^ gExp m 3 : ℝ) = (-1) ^ gExp m 3 * gAtm q a b x 3 ^ gExp m 3 :=
      neg_pow _ _
    have h2 : ((-1 : ℂ) ^ gExp m 3) * (-1) ^ gExp m 3 = 1 := by
      rw [← mul_pow]; norm_num
    rw [h1]
    push_cast
    rw [div_pow]
    field_simp
    linear_combination (c * (Mono.eval ν fun j => mtAtom q a b (d / 2) j x : ℝ) * d ^ i *
      gAtm q a b x 2 ^ gExp m 2 * gAtm q a b x 4 ^ gExp m 4 * gAtm q a b x 1 ^ gExp m 1 *
        gAtm q a b x 0 ^ gExp m 0 * gAtm q a b x 3 ^ gExp m 3 : ℂ) * h2

/-- The value of the numerator. -/
theorem eval_gPoly (hν : ν.length = q.length) {N : List (List ℤ × List (ℕ × ℕ))}
    (hN : (N.all fun t => t.2.all fun p => Nat.blt p.1 5) = true) (d : ℝ)
    (x : Fin q.length → ℝ) : ((gPoly ν N).eval (fun j => mtAtom q a b (d / 2) j x) : ℂ) =
      Mono.eval ν (fun j => mtAtom q a b (d / 2) j x) * (N.map fun t => ThmR.evC t.1 d *
        (t.2.map fun p => (gAtm q a b x p.1 : ℂ) ^ p.2).prod).sum := by
  induction N with
  | nil => simp [gPoly, CPoly.eval_nil]
  | cons t N ih =>
    rw [List.all_cons, Bool.and_eq_true] at hN
    have h1 : gPoly ν (t :: N) = gTerm ν t.2 0 t.1 ++ gPoly ν N := rfl
    have h2 : ∀ p ∈ t.2, p.1 < 5 := fun p hp =>
      Nat.le_of_ble_eq_true (List.all_eq_true.1 hN.1 p hp)
    rw [h1, CPoly.eval_append, Complex.ofReal_add, ih hN.2, eval_gTerm hν t.2 h2, List.map_cons,
      List.sum_cons]
    ring

end Eval

/-! ### The integrand -/

/-- The variables of `F2aBare.blk` at a point of a massive two-loop block. -/
noncomputable def gVar (q : List (ℤ × ℤ)) (a b d : ℝ) (x : Fin q.length → ℝ) : Fin 10 → ℂ :=
  ![gAtm q a b x 0, gAtm q a b x 1, gAtm q a b x 2 / 2, gAtm q a b x 3 / 2, gAtm q a b x 4 / 2,
    1 / 2, 0, 0, 0, d]

private theorem gVar_atm (q : List (ℤ × ℤ)) (a b d : ℝ) (x : Fin q.length → ℝ) (j : ℕ)
    (hj : j < 5) : (((F2aBare.atm.getD j (0, 0)).2 : ℂ) *
      gVar q a b d x (Fin.ofNat 10 (F2aBare.atm.getD j (0, 0)).1)) = gAtm q a b x j := by
  interval_cases j
  · change ((1 : ℤ) : ℂ) * (gAtm q a b x 0 : ℂ) = _; simp
  · change ((1 : ℤ) : ℂ) * (gAtm q a b x 1 : ℂ) = _; simp
  · change ((2 : ℤ) : ℂ) * ((gAtm q a b x 2 : ℂ) / 2) = _; push_cast; ring
  · change ((2 : ℤ) : ℂ) * ((gAtm q a b x 3 : ℂ) / 2) = _; push_cast; ring
  · change ((2 : ℤ) : ℂ) * ((gAtm q a b x 4 : ℂ) / 2) = _; push_cast; ring

private theorem gVar_nine (q : List (ℤ × ℤ)) (a b d : ℝ) (x : Fin q.length → ℝ) :
    gVar q a b d x 9 = d := rfl

private theorem gPt_nine (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (d : ℂ) (β : Fin 9 → ℝ) :
    gPt L e d β 9 = d := rfl

private theorem sum_atm (q : List (ℤ × ℤ)) (a b d : ℝ) (x : Fin q.length → ℝ)
    {N : List (List ℤ × List (ℕ × ℕ))}
    (hN : (N.all fun t => t.2.all fun p => Nat.blt p.1 5) = true) :
    (N.map fun t => ThmR.evC t.1 d * (t.2.map fun p =>
      (((F2aBare.atm.getD p.1 (0, 0)).2 : ℂ) *
        gVar q a b d x (Fin.ofNat 10 (F2aBare.atm.getD p.1 (0, 0)).1)) ^ p.2).prod) =
      N.map fun t => ThmR.evC t.1 d * (t.2.map fun p => (gAtm q a b x p.1 : ℂ) ^ p.2).prod :=
  List.map_congr_left fun t ht => congrArg _ (congrArg _ (List.map_congr_left fun p hp => by
    rw [gVar_atm q a b d x p.1
      (Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hN t ht) p hp))]))

private theorem gauss_mass {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {q : List (ℤ × ℤ)} {d a b : ℝ}
    {β : Fin 9 → ℝ} {x : Fin q.length → ℝ} (hx : 0 < loopU (vtxU q) (vtxV q) a b x)
    (hU : gU L β = loopU (vtxU q) (vtxV q) a b x)
    (hF : gF L e β = loopU (vtxU q) (vtxV q) a b x * loopF (vtxU q) (vtxV q) a b x) :
    gGauss L e d β = massTwoW q a b (d / 2) x := by
  rw [gGauss, hU, hF, mul_div_cancel_left₀ _ hx.ne', massTwoW, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le]
  push_cast
  rw [neg_div]

section Loop

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {q : List (ℤ × ℤ)} {a b d : ℝ} {β : Fin 9 → ℝ}
  {x : Fin q.length → ℝ}

private theorem gU_loop (hM : gMat L β = !![loop00 (vtxU q) a x, loop01 (vtxU q) (vtxV q) x, 0;
    loop01 (vtxU q) (vtxV q) x, loop11 (vtxV q) b x, 0; 0, 0, 1]) :
    gU L β = loopU (vtxU q) (vtxV q) a b x := by
  rw [gU, hM, loopU]
  simp [Matrix.det_fin_three]
  ring

private theorem gF_loop (hx : loopU (vtxU q) (vtxV q) a b x ≠ 0)
    (hM : gMat L β = !![loop00 (vtxU q) a x, loop01 (vtxU q) (vtxV q) x, 0;
      loop01 (vtxU q) (vtxV q) x, loop11 (vtxV q) b x, 0; 0, 0, 1])
    (hV : gVec L e β = ![∑ i, x i * vtxU q i, ∑ i, x i * vtxV q i, 0]) :
    gF L e β = loopU (vtxU q) (vtxV q) a b x * loopF (vtxU q) (vtxV q) a b x := by
  rw [gF, hM, hV]
  simp only [loopF, loopS, loopR]
  field_simp
  simp [Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem gPt_loop (hx : loopU (vtxU q) (vtxV q) a b x ≠ 0)
    (hM : gMat L β = !![loop00 (vtxU q) a x, loop01 (vtxU q) (vtxV q) x, 0;
      loop01 (vtxU q) (vtxV q) x, loop11 (vtxV q) b x, 0; 0, 0, 1])
    (hV : gVec L e β = ![∑ i, x i * vtxU q i, ∑ i, x i * vtxV q i, 0]) (v : Fin 9) :
    gPt L e d β v.castSucc =
      SetEF3h.hVal (gVar q a b d x) (eVal (F2aBare.blk.getD v [])) := by
  have hU := gU_loop hM
  have hC : (loopU (vtxU q) (vtxV q) a b x : ℂ) ≠ 0 := mod_cast hx
  have hD : (loopU (vtxU q) (vtxV q) a b x : ℂ) = loop00 (vtxU q) a x * loop11 (vtxV q) b x -
      loop01 (vtxU q) (vtxV q) x ^ 2 := by rw [loopU]; push_cast; ring
  simp only [SetEF3h.hLit, gPt, gS, gC, hU, hM, hV, gVar, gAtm, loopS, loopR]
  generalize loopU (vtxU q) (vtxV q) a b x = U at *
  generalize loop00 (vtxU q) a x = A at *
  generalize loop01 (vtxU q) (vtxV q) x = B at *
  generalize loop11 (vtxV q) b x = C at *
  generalize ∑ i, x i * vtxU q i = p at *
  generalize ∑ i, x i * vtxV q i = r at *
  fin_cases v <;> simp [F2aBare.blk, Fin.prod_univ_succ, Matrix.adjugate_fin_three, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, ChainProof.SetDModel.domVar] <;> field_simp
  exact hD.symm

end Loop

/-- A counterterm integrand is a numerator of the massive two-loop block, from the value `hc` of its
numerator in the atoms. -/
theorem ctInt_mass_of {n : ℕ} {s : ℤ} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    {μ μ₀ : List ℤ} {T : LinComb}
    {N : List (List ℤ × List (ℕ × ℕ))} {q : List (ℤ × ℤ)} {ν : List ℕ}
    (hc : ∀ {x z : Fin 10 → ℂ}, x 9 = z 9 → (∀ v : Fin 9, x v.castSucc =
      SetEF3h.hVal z (eVal (F2aBare.blk.getD v []))) → s * aeval x (T.map fun t =>
        C (sgT t.1) * gDim t.2 * gOpPow L e (gPow μ₀ t.1)).sum =
          (N.map fun t => ThmR.evC t.1 (z 9) * (t.2.map fun p =>
            (((F2aBare.atm.getD p.1 (0, 0)).2 : ℂ) *
              z (Fin.ofNat 10 (F2aBare.atm.getD p.1 (0, 0)).1)) ^ p.2).prod).sum)
    (hN : (N.all fun t => t.2.all fun p => Nat.blt p.1 5) = true)
    (h0 : ∀ i : Fin 9, μ.getD i 0 = μ₀.getD i 0) (hν : ν.length = q.length) {d a b : ℝ}
    {β : Fin n → ℝ} {x : Fin q.length → ℝ} (hx : 0 < loopU (vtxU q) (vtxV q) a b x)
    (hM : gMat L (extT β) = !![loop00 (vtxU q) a x, loop01 (vtxU q) (vtxV q) x, 0;
      loop01 (vtxU q) (vtxV q) x, loop11 (vtxV q) b x, 0; 0, 0, 1])
    (hV : gVec L e (extT β) = ![∑ i, x i * vtxU q i, ∑ i, x i * vtxV q i, 0])
    (hw : (∏ i, (β i : ℂ) ^ (μ.getD i 0 - 1).toNat) =
      (Mono.eval ν (fun j => mtAtom q a b (d / 2) j x) : ℝ)) :
    s * ctInt L e μ T d β = ((gPoly ν N).eval (fun j => mtAtom q a b (d / 2) j x) *
      massTwoW q a b (d / 2) x : ℝ) := by
  have hU := gU_loop hM
  have hF := gF_loop hx.ne' hM hV
  have hz := gPt_loop (d := d) hx.ne' hM hV
  have h1 := hc (x := gPt L e d (extT β)) (z := gVar q a b d x)
    ((gPt_nine _ _ _ _).trans (gVar_nine q a b d x).symm) hz
  have h2 (t : List ℤ) : gPow μ t = gPow μ₀ t := funext fun i => by rw [gPow, gPow, h0]
  simp only [← h2] at h1
  rw [gVar_nine, sum_atm q a b d x hN] at h1
  rw [ctInt, ctNum, mul_left_comm (s : ℂ), h1, gauss_mass hx hU hF, hw, Complex.ofReal_mul,
    eval_gPoly hν hN]
  ring

/-- **A counterterm integrand is a numerator of the massive two-loop block.** -/
theorem ctInt_mass {n : ℕ} {s : ℤ} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    {μ μ₀ : List ℤ} {T : LinComb}
    {N : List (List ℤ × List (ℕ × ℕ))} {q : List (ℤ × ℤ)} {ν : List ℕ}
    (hc : nChk L e sgT μ₀ T F2aBare.blk F2aBare.atm s N = true)
    (hN : (N.all fun t => t.2.all fun p => Nat.blt p.1 5) = true)
    (h0 : ∀ i : Fin 9, μ.getD i 0 = μ₀.getD i 0) (hν : ν.length = q.length) {d a b : ℝ}
    {β : Fin n → ℝ} {x : Fin q.length → ℝ} (hx : 0 < loopU (vtxU q) (vtxV q) a b x)
    (hM : gMat L (extT β) = !![loop00 (vtxU q) a x, loop01 (vtxU q) (vtxV q) x, 0;
      loop01 (vtxU q) (vtxV q) x, loop11 (vtxV q) b x, 0; 0, 0, 1])
    (hV : gVec L e (extT β) = ![∑ i, x i * vtxU q i, ∑ i, x i * vtxV q i, 0])
    (hw : (∏ i, (β i : ℂ) ^ (μ.getD i 0 - 1).toNat) =
      (Mono.eval ν (fun j => mtAtom q a b (d / 2) j x) : ℝ)) :
    s * ctInt L e μ T d β = ((gPoly ν N).eval (fun j => mtAtom q a b (d / 2) j x) *
      massTwoW q a b (d / 2) x : ℝ) :=
  ctInt_mass_of (fun h9 hz => nChk_sound hc h9 hz) hN h0 hν hx hM hV hw

end QED.ChainProof.SetECrossMaj
