/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitBlocks
public import QED.ThreeLoopE.SetEMassBlock
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitSound
import Mathlib.Data.List.GetD

/-!
# The massive two-loop block in a split

`massTwoFac N i j q ls`: the block of a split with the photons `i`, `j`, the electron lines `ls` on
the mass shell and their momenta `q`. Its atoms are those of `massTwoTab q`, in the same order.
`massTwoFac_isBlock`: it is the block `massTwoBlock q` of the letter engine, so that a certificate
for `massTwoTab q` gives the value of the factor (`massTwoFac_val`).
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

open CPoly

/-- The massive two-loop block with the photons `i`, `j`, the momenta `q` and the lines `ls`. -/
@[expose] def massTwoFac (N i j : ℕ) (q : List (ℤ × ℤ)) (ls : List ℕ) : Fac :=
  let l00 := norm (vtxSum (fun k => k.1 * k.1) q ls (var i))
  let l01 := norm (vtxSum (fun k => k.1 * k.2) q ls [])
  let l11 := norm (vtxSum (fun k => k.2 * k.2) q ls (var j))
  let h0 := norm (vtxSum Prod.fst q ls [])
  let h1 := norm (vtxSum Prod.snd q ls [])
  let s0 := norm (sub (mul l11 h0) (mul l01 h1))
  let s1 := norm (sub (mul l00 h1) (mul l01 h0))
  { lines := ls
    U := norm (sub (mul l00 l11) (mul l01 l01))
    F := norm (add (mul h0 s0) (mul h1 s1))
    syms := [l11, l00, s1, s0, smul (-1) l01]
    atoms := ls.map (fun l => var (l + 1)) ++ [var (i + 1), var (j + 1), var (N + 1), var (N + 2),
      var (N + 3), var (N + 4), var (N + 5), var 0] }

section

variable {p N i j : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ} {a : Fin p → ℝ}
  (hi : i < p) (hj : j < p) (hn : ls.length = q.length) (hd : ls.Nodup)
  (hp : ∀ l ∈ ls, p ≤ l ∧ l < N) (x : Fin q.length → ℝ)

include hd hp

theorem massTwo_h0 : (norm (vtxSum Prod.fst q ls [])).eval
    (place a ls fun m => x (Fin.cast hn m)) = ∑ k, x k * vtxU q k := by
  rw [eval_norm, eval_vtxSum _ _ hn hd (fun l hl => (hp l hl).1), eval_nil, zero_add]
  rfl

theorem massTwo_h1 : (norm (vtxSum Prod.snd q ls [])).eval
    (place a ls fun m => x (Fin.cast hn m)) = ∑ k, x k * vtxV q k := by
  rw [eval_norm, eval_vtxSum _ _ hn hd (fun l hl => (hp l hl).1), eval_nil, zero_add]
  rfl

theorem massTwoFac_U : (massTwoFac N i j q ls).U.eval (place a ls fun m => x (Fin.cast hn m)) =
    loopU (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x :=
  vtxFac_U (N := N) hi hj hn hd hp x

theorem massTwoFac_F : (massTwoFac N i j q ls).F.eval (place a ls fun m => x (Fin.cast hn m)) /
    loopU (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x =
      loopF (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x := by
  simp only [massTwoFac]
  simp only [eval_norm, eval_add, eval_sub, eval_mul]
  simp only [← eval_norm (vtxSum _ q ls _)]
  rw [vtx_l00 hi hn hd hp, vtx_l01 hn hd hp, vtx_l11 hj hn hd hp, massTwo_h0 hn hd hp,
    massTwo_h1 hn hd hp]
  simp only [loopF, loopS, loopR]
  ring

theorem massTwoFac_w (s : ℝ) : (massTwoFac N i j q ls).w s a (fun m => x (Fin.cast hn m)) =
    massTwoW q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s x := by
  rw [Fac.w, massTwoW]
  change CPoly.eval (massTwoFac N i j q ls).U (place a ls fun m => x (Fin.cast hn m)) ^ (-s) *
    Real.exp (-(CPoly.eval (massTwoFac N i j q ls).F (place a ls fun m => x (Fin.cast hn m)) /
      CPoly.eval (massTwoFac N i j q ls).U (place a ls fun m => x (Fin.cast hn m)))) = _
  rw [massTwoFac_U hi hj hn hd hp, massTwoFac_F hi hj hn hd hp]

theorem massTwoFac_pt (hiN : p ≤ N) (s : ℝ) :
    (massTwoFac N i j q ls).pt N s a (fun m => x (Fin.cast hn m)) =
      fun k => mtAtom q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s k x := by
  have hU := massTwoFac_U (N := N) (a := a) hi hj hn hd hp x
  have hs (k : ℕ) (hk : k < 5) := symVal_own N s (place a ls fun m => x (Fin.cast hn m))
    (massTwoFac N i j q ls) (j := k) hk
  simp only [hU] at hs
  funext k
  rw [Fac.pt]
  by_cases hk : k < q.length
  · have hk' : k < ls.length := by omega
    have hl := hp _ (List.getElem_mem hk')
    have := place_line (a := a) hn hd (fun l hl => (hp l hl).1) x ⟨k, hk⟩
    rw [List.getD_eq_getElem _ _ hk'] at this
    change ((ls.map (fun l => var (l + 1)) ++ _).getD k []).eval _ = _
    rw [List.getD_append _ _ _ _ (by simpa using hk'), List.getD_eq_getElem _ _ (by simpa using hk'),
      List.getElem_map, eval_var, symVal_lt _ _ _ _ (by omega)]
    exact this.trans (mtAtom_x (q := q) ⟨k, hk⟩ x).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    change ((ls.map (fun l => var (l + 1)) ++ _).getD (q.length + m) []).eval _ = _
    rw [List.getD_append_right _ _ _ _ (by simp [hn]), List.length_map,
      show q.length + m - ls.length = m by omega, mtAtom_add]
    match m with
    | 0 =>
      change (var (i + 1)).eval _ = _
      rw [eval_var, symVal_lt _ _ _ _ (by omega)]
      exact place_photon (a := a) (ls := ls) hi fun m => x (Fin.cast hn m)
    | 1 =>
      change (var (j + 1)).eval _ = _
      rw [eval_var, symVal_lt _ _ _ _ (by omega)]
      exact place_photon (a := a) (ls := ls) hj fun m => x (Fin.cast hn m)
    | 2 =>
      refine (eval_var (N + 1 + 0) _).trans ((hs 0 (by omega)).trans ?_)
      exact congrArg (· / _) (vtx_l11 hj hn hd hp x)
    | 3 =>
      refine (eval_var (N + 1 + 1) _).trans ((hs 1 (by omega)).trans ?_)
      exact congrArg (· / _) (vtx_l00 hi hn hd hp x)
    | 4 =>
      refine (eval_var (N + 1 + 2) _).trans ((hs 2 (by omega)).trans ((congrArg (· / _)
        ((eval_norm _ _).trans ((eval_sub _ _ _).trans (congrArg₂ (· - ·) (eval_mul _ _ _)
          (eval_mul _ _ _))))).trans ?_))
      rw [vtx_l00 hi hn hd hp, vtx_l01 hn hd hp, massTwo_h0 hn hd hp, massTwo_h1 hn hd hp]
      simp only [loopS, loopR]; ring
    | 5 =>
      refine (eval_var (N + 1 + 3) _).trans ((hs 3 (by omega)).trans ((congrArg (· / _)
        ((eval_norm _ _).trans ((eval_sub _ _ _).trans (congrArg₂ (· - ·) (eval_mul _ _ _)
          (eval_mul _ _ _))))).trans ?_))
      rw [vtx_l11 hj hn hd hp, vtx_l01 hn hd hp, massTwo_h0 hn hd hp, massTwo_h1 hn hd hp]
      simp only [loopS, loopR]; ring
    | 6 =>
      refine (eval_var (N + 1 + 4) _).trans ((hs 4 (by omega)).trans (congrArg (· / _) ?_))
      refine (eval_smul _ _ _).trans ?_
      rw [vtx_l01 hn hd hp x]; simp
    | 7 =>
      change (var 0).eval _ = _
      rw [eval_var, symVal_lt _ _ _ _ (by omega)]; rfl
    | m + 8 => exact eval_nil _

include hn in
/-- **The factor is the block of the letter engine.** -/
theorem massTwoFac_isBlock (hiN : p ≤ N) (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) :
    (massTwoFac N i j q ls).IsBlock N s a
      (massTwoBlock q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s (ha _) (ha _) hs hq) where
  n_eq := hn
  atom_eq x _ k _ := (congrFun (massTwoFac_pt hi hj hn hd hp x hiN s) k).symm
  w_eq x _ := (massTwoFac_w hi hj hn hd hp x s).symm

include hn in
/-- The value of a polynomial in the atoms of the factor. -/
theorem massTwoFac_val (hiN : p ≤ N) (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) (P : CPoly) :
    IntegrableOn (fun x => P.eval ((massTwoFac N i j q ls).pt N s a x) *
      (massTwoFac N i j q ls).w s a x) (orth _) ∧ (massTwoFac N i j q ls).val N s a P =
        (massTwoBlock q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s (ha _) (ha _) hs hq).val P :=
  Fac.val_of_eq (massTwoBlock q _ _ s (ha _) (ha _) hs hq) hn fun x _ =>
    congrArg₂ (· * ·) (congrArg P.eval (massTwoFac_pt hi hj hn hd hp x hiN s))
      (massTwoFac_w hi hj hn hd hp x s)

end

end QED.ThreeLoopE.Engine
