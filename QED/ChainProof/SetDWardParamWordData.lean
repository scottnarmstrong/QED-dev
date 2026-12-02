/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamPilot

/-! # Polynomial factors of the Ward derivative and its remainder -/

public section

open Complex MvPolynomial
open QED.ChainProof.SetDNest
open QED.TwoLoop.Bridge (electronNumerator)

namespace QED.ChainProof.SetDWard

/-- The mask replaces the two lines next to the Ward gap by scalar identities. -/
@[expose] def sdParamMask (masked : Bool) (g : Fin 3) (i : Fin 4) : Bool :=
  masked && decide ((sdSlots g i).1 = g)

/-- A post-gap slot, used to identify one of the two removed numerators. -/
@[expose] def sdParamGapSlot (g : Fin 3) : Fin 4 := (![2, 1, 0] : Fin 3 → Fin 4) g

theorem sd_paramMask_gapSlot (g : Fin 3) : sdParamMask true g (sdParamGapSlot g) = true := by
  fin_cases g <;> rfl

/-- The three modes differentiate the current, a propagator numerator, or a denominator. -/
@[expose] def sdParamSlotDegree (masked : Bool) (g : Fin 3) (mode : Option Bool)
    (j i : Fin 4) : ℕ :=
  let d := if sdParamMask masked g i then 0 else 1
  if i = j then
    match mode with
    | none => d
    | some false => 0
    | some true => d + 1
  else d

/-- The exterior photon and fermion degrees followed by the four inner degrees. -/
@[expose] def sdParamWordDegree (masked : Bool) (g : Fin 3) (mode : Option Bool)
    (j : Fin 4) : Fin 9 → ℕ :=
  Fin.addCases (motive := fun _ => _) ![0, 0, 0, 1, 1] (sdParamSlotDegree masked g mode j)

@[expose] noncomputable def sdDotPoly (v : Fin 4 → ℝ) : MvPolynomial (Fin 4) ℂ :=
  ∑ μ, C (Minkowski.lower v μ : ℂ) * X μ

private theorem sd_dotPoly_eval (v k : Fin 4 → ℝ) :
    eval (fun μ => (k μ : ℂ)) (sdDotPoly v) = (Minkowski.dot k v : ℂ) := by
  rw [Minkowski.dot_comm k, Minkowski.dot_eq_sum_lower]
  simp only [sdDotPoly, map_sum, map_mul, eval_C, eval_X, ofReal_sum, ofReal_mul]

private theorem sd_dotPoly_degree (v : Fin 4 → ℝ) : (sdDotPoly v).totalDegree ≤ 1 := by
  unfold sdDotPoly
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by simp)

@[expose] noncomputable def sdUnchangedSlotPoly (M : ℝ) (masked : Bool) (r s : Fin 4) :
    MvPolynomial (Fin 4) ℂ :=
  if masked then C ((1 : SetDSpinMatrix) r s) else sdElectronPoly M r s

/-- The polynomial numerator of one scalar spin entry in a gap word. -/
@[expose] noncomputable def sdParamSlotPoly (M : ℝ) (v : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j i : Fin 4) (r s : Fin 4) :
    MvPolynomial (Fin 4) ℂ :=
  let b := sdParamMask masked g i
  let P := sdUnchangedSlotPoly M b r s
  if i = j then
    match mode with
    | none => P
    | some false => C (if b then 0 else -Dirac.slash v r s)
    | some true => C (-2 : ℂ) * sdDotPoly v * P
  else P

/-- The corresponding physical scalar numerator before polynomial substitution. -/
@[expose] noncomputable def sdParamSlotNumerator (M : ℝ) (v : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j i : Fin 4) (r s : Fin 4) (k : Fin 4 → ℝ) : ℂ :=
  let b := sdParamMask masked g i
  let N := if b then (1 : SetDSpinMatrix) r s else electronNumerator M k r s
  if i = j then
    match mode with
    | none => N
    | some false => if b then 0 else -Dirac.slash v r s
    | some true => (-((2 * Minkowski.dot k v : ℝ) : ℂ)) * N
  else N

theorem sd_paramSlotPoly_eval (M : ℝ) (v k : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j i : Fin 4) (r s : Fin 4) :
    eval (fun μ => (k μ : ℂ)) (sdParamSlotPoly M v masked g mode j i r s) =
      sdParamSlotNumerator M v masked g mode j i r s k := by
  have hN (b : Bool) : eval (fun μ => (k μ : ℂ)) (sdUnchangedSlotPoly M b r s) =
      if b then (1 : SetDSpinMatrix) r s else electronNumerator M k r s := by
    cases b <;> simp [sdUnchangedSlotPoly, sd_electronPoly_eval]
  by_cases h : i = j
  · subst i
    cases mode with
    | none => simpa only [sdParamSlotPoly, sdParamSlotNumerator, ↓reduceIte] using hN _
    | some b =>
      cases b
      · simp only [sdParamSlotPoly, sdParamSlotNumerator, ↓reduceIte, eval_C]
      · simp only [sdParamSlotPoly, sdParamSlotNumerator, ↓reduceIte, map_mul, eval_C,
          sd_dotPoly_eval, hN, ofReal_mul, ofReal_ofNat, neg_mul]
  · simpa only [sdParamSlotPoly, sdParamSlotNumerator, h, ↓reduceIte] using hN _

private theorem sd_paramSlotPoly_degree (M : ℝ) (v : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j i : Fin 4) (r s : Fin 4) :
    (sdParamSlotPoly M v masked g mode j i r s).totalDegree ≤
      sdParamSlotDegree masked g mode j i := by
  have hd : (sdUnchangedSlotPoly M (sdParamMask masked g i) r s).totalDegree ≤
        if sdParamMask masked g i then 0 else 1 := by
    cases sdParamMask masked g i <;>
      simp [sdUnchangedSlotPoly, sd_electronPoly_degree]
  by_cases h : i = j
  · subst i
    cases mode with
    | none => simpa [sdParamSlotPoly, sdParamSlotDegree] using hd
    | some b =>
      cases b
      · simp [sdParamSlotPoly, sdParamSlotDegree]
      · simp only [sdParamSlotPoly, sdParamSlotDegree, ↓reduceIte]
        have h₀ := (totalDegree_mul (C (-2 : ℂ)) (sdDotPoly v)).trans
          (by simpa only [totalDegree_C, zero_add] using sd_dotPoly_degree v)
        exact (totalDegree_mul _ _).trans (by omega)
  · simpa [sdParamSlotPoly, sdParamSlotDegree, h] using hd

/-- The polynomial factors in the common nine-line order. -/
@[expose] noncomputable def sdParamWordPoly (m M : ℝ) (v : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) :
    Fin 9 → MvPolynomial (Fin 4) ℂ :=
  let E (i : Fin 9) := sdElectronPoly m (rs i).1 (rs i).2
  Fin.addCases (motive := fun _ => _) ![1, 1, 1, E 3, E 4]
    (fun i => sdParamSlotPoly M v masked g mode j i (rs (i.natAdd 5)).1 (rs (i.natAdd 5)).2)

theorem sd_paramWordPoly_degree (m M : ℝ) (v : Fin 4 → ℝ) (masked : Bool)
    (g : Fin 3) (mode : Option Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) :
    (sdParamWordPoly m M v masked g mode j rs i).totalDegree ≤
      sdParamWordDegree masked g mode j i := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro j
    fin_cases j <;>
      first | exact totalDegree_one.le | exact sd_electronPoly_degree _ _ _
  · intro i
    simpa only [sdParamWordPoly, sdParamWordDegree, Fin.addCases_right] using
      sd_paramSlotPoly_degree M v masked g mode j i (rs (i.natAdd 5)).1 (rs (i.natAdd 5)).2

end QED.ChainProof.SetDWard

end
