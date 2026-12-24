/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdStep
public import QED.ThreeLoopE.SetEI1IdUChk
public import QED.ThreeLoopE.SetEI1IdURow
public import QED.ThreeLoopE.SetEI1IdPf
public import QED.ThreeLoopE.SetEI1IdRoot

/-!
# The sum of the rows of the 29 terms as words in `u`

`idU_sum`: the rows `i1IdRow...` of all terms, with their coefficients, are a sum over the 32 basis
elements `i1IdBas b / (u + kernel) ^ order` of words in `u` with constants.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- A product of words in increasing order. -/
noncomputable def idNorm : ℕ → ℕ → ℕ
  | 0, p => p
  | f + 1, p => insDigit 5 (p % 4096) (idNorm f (p / 4096))

/-- All products of words in increasing order. -/
noncomputable def idNormS : Sum → Sum
  | .nil => .nil
  | .cons k a b S => .cons (k % 16777216 + 16777216 * idNorm 5 (k / 16777216)) a b (idNormS S)

theorem idNormS_eval {V : ℕ → ℝ} (h0 : V 0 = 1) (Z : List ℕ → ℝ) (S : Sum) :
    (idNormS S).eval (keyVal Z V) = S.eval (keyVal Z V) := by
  have h1 (f p : ℕ) : digitProd V (idNorm f p) = digitProd V p := by
    induction f generalizing p with
    | zero => rfl
    | succ f ih =>
      rw [idNorm, insDigit_prod h0 5 _ (Nat.mod_lt _ (by norm_num)), ih, ← digitProd_step h0]
  induction S with
  | nil => rfl
  | cons k a b S ih =>
    rw [idNormS, Sum.eval, Sum.eval, ih, keyVal, keyVal, Nat.add_mul_mod_self_left, Nat.mod_mod,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (Nat.mod_lt k (by norm_num)),
      zero_add, h1]

/-- All rows with products in increasing order. -/
noncomputable def idURow' : List (ℕ × Sum) := idURow.map fun r => (r.1, idNormS r.2)

/-- Every basis element: its part of the rows is the sum of products `idUE`. -/
theorem idU_comb : ((List.range 32).all fun b =>
    idZero (idApp (idUE b) (idNeg (idComb i1IdEx b idURow')))) = true := by
  decide +kernel

/-- Indices of the rows and coordinates, and sizes of the keys. -/
theorem idU_range : (idURow.all fun r => Nat.blt r.1 75 && r.2.keysOk &&
    (i1IdEx r.1).all fun e => Nat.blt e.2 32) = true := by
  decide +kernel

/-- All rows in the format of the library. -/
noncomputable def idUAll : List (ℕ × MwordTable.Input) :=
  idURow.map fun r => (r.1, r.2.toInput idUW1)

/-- A basis element with its pole. -/
noncomputable def idP (h D k m u : ℝ) (b : ℕ) : ℝ :=
  i1IdBas h D k b / (u + i1IdKer h D k m (i1IdPole b).1) ^ (i1IdPole b).2

/-- The words in `u`, continued through all roots. -/
noncomputable def idY (h D k m u : ℝ) : List ℕ → ℝ :=
  i1IdY (i1IdL h D k m) h D k m u

theorem Mult.comp_map {Y : List ℕ → ℝ} (hY : Mult Y) (σ : ℕ → ℕ) : Mult fun v => Y (v.map σ) :=
  ⟨by simpa using hY.one, fun u v => by rw [hY.mul, shuffle_map, List.map_map]; rfl⟩

variable {h D k m u : ℝ}

theorem idY_mult (P : I1IdDom h D k m) (hu : 0 < u) (hZ : u ∉ i1IdL h D k m) :
    Mult (idY h D k m u) := by
  have h1 := Mult.comp_map (i1IdY'_mult P hu hZ) fun i => if i < 21 then i else 0
  convert h1 using 1
  funext v
  have h2 : ∀ i ∈ v.map (fun i => if i < 21 then i else 0), i < 21 := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    split_ifs with h
    · exact h
    · norm_num
  rw [← i1IdY_eq h2, idY, i1IdY, i1IdY, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply]
  split_ifs with hi
  · rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hi)
    simp [i1IdKer]

/-- **The step in `u` for the sum of all rows.** `At` has the names of the constants; their letters
`c` are the limits `i1IdLim`. -/
theorem idU_sum (P : I1IdDom h D k m) (hE : I1IdGen h D k) (hu : 0 < u) (hZ : u ∉ i1IdL h D k m)
    {At : Table} (hAt : idUW1.Rows fun w d l => rowOk i1IdT idUG220 idUW1 At w d l = true)
    {c : ℕ → ℝ} (hc : ∀ i < 26, i1IdLim h D k i = c i) (hlow : ((List.range 32).all fun b =>
      (idList (idUM b) (idUF b)).all fun x => idLowS At 26 x.2) = true) :
    i1IdSum (i1IdL h D k m) h D k m u idUAll =
      ∑ b ∈ Finset.range 32, idP h D k m u b * ((idList (idUM b) (idUF b)).map fun x =>
        x.2.eval (digitProd (idVal At c)) * idY h D k m u (x.1.map Nat.pred)).sum := by
  have hr := idU_range
  simp only [List.all_eq_true, Bool.and_eq_true] at hr
  have hY := idY_mult P hu hZ
  set H : List ℕ → ℝ := i1IdH (i1IdL h D k m) h D k m u with hH
  have h0 : H [] = 1 := by
    have h2 : i1IdY (i1IdL h D k m) h D k m u [] = 1 := hY.one
    simp only [hH, i1IdH, List.length_nil, MwordTable.fib]
    simp [MwordSum.value, MwordSum.keyValue, MwordSum.poly, MwordSum.one, h2]
  set φ := keyVal (fun v => idY h D k m u (v.map Nat.pred)) fun id => H (dec 5 (idUW1.code id))
  have h1 : i1IdSum (i1IdL h D k m) h D k m u idUAll =
      (idURow'.map fun r => ((i1IdEx r.1).map fun e => (e.1 : ℝ) * idP h D k m u e.2).sum *
        r.2.eval φ).sum := by
    rw [i1IdSum, idUAll, idURow', List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r hx => ?_)
    obtain ⟨⟨a1, a2⟩, -⟩ := hr r hx
    rw [Function.comp_apply, Function.comp_apply, i1IdCoef_pf P.hh P.hk P.hG P.hH P.hD hE hu
      (fun i hi => i1Id_add_ne hu hZ hi) (Nat.le_of_ble_eq_true a1)]
    have e := Sum.eval_toInput (W := idUW1) (s := 0) (idY h D k m u) H h0 a2
    have e' := idNormS_eval (V := fun id => H (dec 5 (idUW1.code id)))
      (by simpa [Table.code, Table.get_zero, dec] using h0)
      (fun v => idY h D k m u (v.map Nat.pred)) r.2
    simp only [idP, mul_div_assoc]
    exact congrArg _ (e'.trans e).symm
  have hcomb := idU_comb
  rw [List.all_eq_true] at hcomb hlow
  rw [h1, idComb_value (N := 32) (fun b hb => hcomb b (List.mem_range.2 hb))
    (fun r hx e he => by
      obtain ⟨r', hx', rfl⟩ := List.mem_map.1 hx
      exact Nat.le_of_ble_eq_true ((hr r' hx').2 e he))]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  rw [idU_step (Λ := i1IdLim h D k) idU_ok idUG_ok hAt idUW_letters hY (H := H)
    (fun w _ => rfl) (idU_check hb')]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  rw [idLowS_eval hc (List.all_eq_true.1 (hlow b (List.mem_range.2 hb')) x hx)]

end QED.ThreeLoopE

end
