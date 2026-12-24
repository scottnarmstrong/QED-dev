/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitDefs
public import QED.ThreeLoopE.SetELetterConv
public import QED.ThreeLoopE.SetEOneFix
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitSound
import QED.ThreeLoopE.SetEFixFubini
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp

/-!
# The standard blocks of a split

* `vtxFac N i j q ls`: the sharp two-loop block with the line momenta `q` (as in `vtxTable`), the
  photons `i`, `j` and the electron lines `ls`. Atoms: `d/2, R₀₀, R₀₁, R₁₁, x₀, x₁, …`.
  `vtxFac_val`: its value from the value of a letter certificate.
* `oneFac N i l`: the massive one-loop block with the photon `i` and one line `l`. Atoms:
  `d/2, 1/V, x/V, x`. `oneFac_val`.
* `twoFac N i l m`: the same with two lines of the same momentum. Atoms: `d/2, 1/V, s/V, x, y`
  with `s = x + y`. `twoFac_val`: the weight `x y` becomes `s³/6`.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

open CPoly

/-! ### Sharp two-loop blocks -/

/-- `z + Σ c (q k) * x k`, the entries of the loop matrix. -/
@[expose] def vtxSum (c : ℤ × ℤ → ℤ) (q : List (ℤ × ℤ)) (ls : List ℕ) (z : CPoly) : CPoly :=
  z ++ (List.range q.length).flatMap fun k => smul (c (q.getD k (0, 0))) (var (ls.getD k 0))

/-- The sharp two-loop block with the photons `i`, `j`, the momenta `q` and the lines `ls`. -/
@[expose] def vtxFac (N i j : ℕ) (q : List (ℤ × ℤ)) (ls : List ℕ) : Fac :=
  let l00 := norm (vtxSum (fun k => k.1 * k.1) q ls (var i))
  let l01 := norm (vtxSum (fun k => k.1 * k.2) q ls [])
  let l11 := norm (vtxSum (fun k => k.2 * k.2) q ls (var j))
  { lines := ls
    U := norm (sub (mul l00 l11) (mul l01 l01))
    F := []
    syms := [l11, smul (-1) l01, l00]
    atoms := [var 0, var (N + 1), var (N + 2), var (N + 3)] ++ ls.map fun l => var (l + 1) }

/-- The atoms of `vtxFac` as functions of the electron parameters. -/
@[expose] noncomputable def vtxVar (q : List (ℤ × ℤ)) (a b s : ℝ) (x : Fin q.length → ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => loopR (vtxU q) (vtxV q) a b x 0
  | 2 => loopR (vtxU q) (vtxV q) a b x 1
  | 3 => loopR (vtxU q) (vtxV q) a b x 2
  | k + 4 => if h : k < q.length then x ⟨k, h⟩ else 0

/-- `vtxXR` gives the atoms of `vtxTable` in those of `vtxFac`. -/
theorem eval_vtxXR (q : List (ℤ × ℤ)) (a b s : ℝ) (x : Fin q.length → ℝ) (i : ℕ) :
    (vtxXR q i).eval (vtxVar q a b s x) = vtxAtom q a b s i x := by
  match i with
  | 0 => simp [vtxXR, eval_atomP, vtxVar, vtxAtom]
  | 1 => simp [vtxXR, eval_atomP, vtxVar, vtxAtom]
  | 2 => simp [vtxXR, eval_atomP, vtxVar, vtxAtom]
  | 3 => simp [vtxXR, eval_atomP, vtxVar, vtxAtom]
  | i + 4 =>
    have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rw [vtxXR, eval_mul, eval_vtxLin, eval_atomP, Nat.add_comm 4]
    by_cases h : i / 2 < q.length
    · rcases h2 with h2 | h2 <;>
        simp [vtxVar, vtxAtom, h, h2, vtxR, eval_atomP, loopRq, vtxU, vtxV]
    · simp [vtxVar, vtxAtom, h]

/-- A lift in the variables of `vtxFac`. -/
theorem eval_of_liftEq {q : List (ℤ × ℤ)} {V : CPoly} {l : List (ℕ × ℕ)} {c c' G : CPoly}
    (h : liftEq q V l c c' G = true) (a b s : ℝ) (x : Fin q.length → ℝ) :
    c.eval (vtxVar q a b s x) * (liftAll (vtxTable q) V l).eval (fun i => vtxAtom q a b s i x) =
      c'.eval (vtxVar q a b s x) * G.eval (vtxVar q a b s x) := by
  have h := eval_eq_zero_of_allZero h (vtxVar q a b s x)
  rw [eval_sub, eval_mul, eval_mul, eval_subst] at h
  simp only [eval_vtxXR] at h
  linarith

theorem sum_map_range (f : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by simp [List.range_succ, Fin.sum_univ_castSucc, sum_map_range f n]

section Vtx

variable {p N i j : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ} {a : Fin p → ℝ}

theorem place_line {n : ℕ} (hn : ls.length = n) (hd : ls.Nodup) (hp : ∀ l ∈ ls, p ≤ l)
    (x : Fin n → ℝ) (k : Fin n) :
    place a ls (fun m => x (Fin.cast hn m)) (ls.getD k 0) = x k := by
  have hk : (k : ℕ) < ls.length := by omega
  rw [List.getD_eq_getElem _ _ hk]
  have h1 : ¬ ls[(k : ℕ)] < p := not_lt.2 (hp _ (List.getElem_mem hk))
  have h2 : ls.idxOf ls[(k : ℕ)] = k := hd.idxOf_getElem _ hk
  rw [place, dite_eq_right h1, dite_eq_left (by rw [h2]; exact hk)]
  congr 1
  exact Fin.ext h2

theorem place_photon (hi : i < p) (x : Fin ls.length → ℝ) : place a ls x i = a ⟨i, hi⟩ := by
  rw [place, dite_eq_left hi]

theorem eval_vtxSum (c : ℤ × ℤ → ℤ) (z : CPoly) (hn : ls.length = q.length) (hd : ls.Nodup)
    (hp : ∀ l ∈ ls, p ≤ l) (x : Fin q.length → ℝ) :
    (vtxSum c q ls z).eval (place a ls fun m => x (Fin.cast hn m)) =
      z.eval (place a ls fun m => x (Fin.cast hn m)) +
        ∑ k : Fin q.length, x k * (c (q.getD k (0, 0)) : ℝ) := by
  rw [vtxSum, eval_append, eval_flatMap]
  congr 1
  refine (sum_map_range _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [eval_smul, eval_var, place_line hn hd hp x k, mul_comm]

variable (hi : i < p) (hj : j < p) (hn : ls.length = q.length) (hd : ls.Nodup)
  (hp : ∀ l ∈ ls, p ≤ l ∧ l < N) (x : Fin q.length → ℝ)

include hd hp

theorem vtx_l00 : (norm (vtxSum (fun k => k.1 * k.1) q ls (var i))).eval
    (place a ls fun m => x (Fin.cast hn m)) = loop00 (vtxU q) (a ⟨i, hi⟩) x := by
  rw [eval_norm, eval_vtxSum _ _ hn hd (fun l hl => (hp l hl).1), eval_var, place_photon hi, loop00]
  simp [vtxU, sq]

theorem vtx_l01 : (norm (vtxSum (fun k => k.1 * k.2) q ls [])).eval
    (place a ls fun m => x (Fin.cast hn m)) = loop01 (vtxU q) (vtxV q) x := by
  rw [eval_norm, eval_vtxSum _ _ hn hd (fun l hl => (hp l hl).1), eval_nil, loop01]
  simp [vtxU, vtxV]

theorem vtx_l11 : (norm (vtxSum (fun k => k.2 * k.2) q ls (var j))).eval
    (place a ls fun m => x (Fin.cast hn m)) = loop11 (vtxV q) (a ⟨j, hj⟩) x := by
  rw [eval_norm, eval_vtxSum _ _ hn hd (fun l hl => (hp l hl).1), eval_var, place_photon hj, loop11]
  simp [vtxV, sq]

theorem vtxFac_U : (vtxFac N i j q ls).U.eval (place a ls fun m => x (Fin.cast hn m)) =
    loopU (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x := by
  simp only [vtxFac]
  rw [eval_norm, eval_sub, eval_mul, eval_mul, vtx_l00 hi hn hd hp, vtx_l01 hn hd hp,
    vtx_l11 hj hn hd hp, loopU]
  ring

theorem vtxFac_w (s : ℝ) : (vtxFac N i j q ls).w s a (fun m => x (Fin.cast hn m)) =
    loopU (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x ^ (-s) := by
  have h := vtxFac_U (N := N) (a := a) hi hj hn hd hp x
  rw [Fac.w]
  change CPoly.eval (vtxFac N i j q ls).U (place a ls fun m => x (Fin.cast hn m)) ^ (-s) *
    Real.exp (-(CPoly.eval [] (place a ls fun m => x (Fin.cast hn m)) / _)) = _
  rw [h, eval_nil]
  simp

theorem vtxFac_pt (s : ℝ) :
    (vtxFac N i j q ls).pt N s a (fun m => x (Fin.cast hn m)) =
      vtxVar q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s x := by
  have hU := vtxFac_U (N := N) (a := a) hi hj hn hd hp x
  have hs (k : ℕ) (hk : k < 3) := symVal_own N s (place a ls fun m => x (Fin.cast hn m))
    (vtxFac N i j q ls) (j := k) hk
  simp only [hU] at hs
  funext k
  rw [Fac.pt]
  match k with
  | 0 =>
    change (var 0).eval _ = _
    rw [eval_var, symVal_lt _ _ _ _ (by omega)]; rfl
  | 1 =>
    change (var (N + 1 + 0)).eval _ = _
    refine (eval_var _ _).trans ((hs 0 (by omega)).trans ?_)
    exact congrArg (· / _) (vtx_l11 hj hn hd hp x)
  | 2 =>
    change (var (N + 1 + 1)).eval _ = _
    refine (eval_var _ _).trans ((hs 1 (by omega)).trans (congrArg (· / _) ?_))
    refine (eval_smul _ _ _).trans ?_
    rw [vtx_l01 hn hd hp x]; simp
  | 3 =>
    change (var (N + 1 + 2)).eval _ = _
    refine (eval_var _ _).trans ((hs 2 (by omega)).trans ?_)
    exact congrArg (· / _) (vtx_l00 hi hn hd hp x)
  | k + 4 =>
    change ((ls.map fun l => var (l + 1)).getD k []).eval _ = _
    by_cases hk : k < q.length
    · have hk' : k < ls.length := by omega
      have hl := hp _ (List.getElem_mem hk')
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, eval_var,
        symVal_lt _ _ _ _ (by omega)]
      have := place_line (a := a) hn hd (fun l hl => (hp l hl).1) x ⟨k, hk⟩
      rw [List.getD_eq_getElem _ _ hk'] at this
      rw [vtxVar, dite_eq_left hk]
      exact this
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [vtxVar, hk]

include hn in
/-- **The value of a sharp block** from the value of a letter certificate. -/
theorem vtxFac_val (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 2 < s) {C : LetterCert} {k : ℤ}
    (hC : VtxValue q C k) {P : CPoly} {c : ℝ}
    (hP : ∀ x, P.eval (vtxVar q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s x) =
      c * C.data.eval fun m => vtxAtom q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s m x) :
    IntegrableOn (fun x => P.eval ((vtxFac N i j q ls).pt N s a x) * (vtxFac N i j q ls).w s a x)
      (orth _) ∧ (vtxFac N i j q ls).val N s a P =
        c * (k * ∫ x in orth (Fin q.length),
          C.value.eval (fun m => vtxAtom q (a ⟨i, hi⟩) (a ⟨j, hj⟩) s m x) *
            loopU (vtxU q) (vtxV q) (a ⟨i, hi⟩) (a ⟨j, hj⟩) x ^ (-s)) := by
  obtain ⟨h1, h2⟩ := hC _ _ s (ha ⟨i, hi⟩) (ha ⟨j, hj⟩) hs
  obtain ⟨h3, h4⟩ := Fac.integral_cast (F := fun x => P.eval ((vtxFac N i j q ls).pt N s a x) *
    (vtxFac N i j q ls).w s a x) hn (h1.const_mul c) fun x _ =>
      (congrArg₂ (· * ·) ((congrArg P.eval (vtxFac_pt hi hj hn hd hp x s)).trans (hP x))
        (vtxFac_w hi hj hn hd hp x s)).trans (mul_assoc _ _ _)
  refine ⟨h3, h4.trans ?_⟩
  rw [integral_const_mul, h2]

end Vtx

/-! ### Massive one-loop blocks -/

/-- The massive one-loop block with the photon `i` and the line `l`. -/
@[expose] def oneFac (N i l : ℕ) : Fac where
  lines := [l]
  U := norm (var i ++ var l)
  F := mul (var l) (var l)
  syms := [one, var l]
  atoms := [var 0, var (N + 1), var (N + 2), var (l + 1)]

/-- The atoms of `oneFac` as functions of the electron parameter. -/
@[expose] noncomputable def oneVar (s a x : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => (a + x)⁻¹
  | 2 => x / (a + x)
  | 3 => x
  | _ => 0

/-- The massive one-loop block with the photon `i` and the lines `l`, `m` of the same momentum. -/
@[expose] def twoFac (N i l m : ℕ) : Fac where
  lines := [l, m]
  U := norm (var i ++ var l ++ var m)
  F := mul (norm (var l ++ var m)) (norm (var l ++ var m))
  syms := [one, norm (var l ++ var m)]
  atoms := [var 0, var (N + 1), var (N + 2), var (l + 1), var (m + 1)]

theorem tame_mono {g : ℝ → ℕ → ℝ} (hg : ∀ i, OneFix.Tame fun x => g x i) :
    ∀ m : Mono, OneFix.Tame fun x => Mono.eval m (g x)
  | [] => by simpa [Mono.eval_nil] using OneFix.Tame.const 1
  | e :: m => by
    simp only [Mono.eval_cons]
    exact ((hg 0).pow e).mul (tame_mono (g := fun x i => g x (i + 1)) (fun i => hg (i + 1)) m)

theorem tame_eval {g : ℝ → ℕ → ℝ} (hg : ∀ i, OneFix.Tame fun x => g x i) (P : CPoly) :
    OneFix.Tame fun x => P.eval (g x) := by
  induction P with
  | nil => simpa using OneFix.Tame.const 0
  | cons t P ih =>
    simp only [eval_cons]
    exact ((OneFix.Tame.const _).mul (tame_mono hg t.1)).add ih

theorem tame_oneVar (s : ℝ) {a : ℝ} (ha : 0 < a) (i : ℕ) : OneFix.Tame fun x => oneVar s a x i := by
  match i with
  | 0 => exact OneFix.Tame.const s
  | 1 => exact OneFix.Tame.inv ha
  | 2 => exact OneFix.Tame.div ha
  | 3 => exact OneFix.Tame.id
  | _ + 4 => exact OneFix.Tame.const 0

section One

variable {p N i l m : ℕ} {a : Fin p → ℝ}

theorem oneFac_w (hi : i < p) (hl : p ≤ l) (d : ℝ) (x : Fin 1 → ℝ) :
    (oneFac N i l).w (d / 2) a x = OneFix.oneW d (a ⟨i, hi⟩) (x 0) := by
  have h1 : place a [l] x l = x 0 := by simp [place, not_lt.2 hl]
  have h2 : place a [l] x i = a ⟨i, hi⟩ := place_photon (ls := [l]) hi x
  rw [OneFix.oneW]
  change (norm (var i ++ var l)).eval (place a [l] x) ^ _ * Real.exp (-((mul (var l) (var l)).eval
    (place a [l] x) / (norm (var i ++ var l)).eval (place a [l] x))) = _
  rw [eval_norm, eval_append, eval_mul, eval_var, eval_var, h1, h2, sq]

theorem oneFac_pt (hi : i < p) (hl : p ≤ l) (hN : l < N) (s : ℝ) (x : Fin 1 → ℝ) :
    (oneFac N i l).pt N s a x = oneVar s (a ⟨i, hi⟩) (x 0) := by
  have h1 : place a [l] x l = x 0 := by simp [place, not_lt.2 hl]
  have h2 : place a [l] x i = a ⟨i, hi⟩ := place_photon (ls := [l]) hi x
  have hU : (oneFac N i l).U.eval (place a [l] x) = a ⟨i, hi⟩ + x 0 := by
    change (norm (var i ++ var l)).eval _ = _
    rw [eval_norm, eval_append, eval_var, eval_var, h1, h2]
  have hs (k : ℕ) (hk : k < 2) := symVal_own N s (place a [l] x) (oneFac N i l) (j := k) hk
  simp only [hU] at hs
  funext k
  change ((oneFac N i l).atoms.getD k []).eval (symVal N [oneFac N i l] s (place a [l] x)) = _
  match k with
  | 0 =>
    change (var 0).eval _ = _
    rw [eval_var, symVal_lt _ _ _ _ (by omega)]; rfl
  | 1 =>
    refine (eval_var (N + 1 + 0) _).trans ((hs 0 (by omega)).trans ?_)
    change one.eval _ / _ = _
    rw [eval_one, one_div]; rfl
  | 2 =>
    refine (eval_var (N + 1 + 1) _).trans ((hs 1 (by omega)).trans ?_)
    change (var l).eval _ / _ = _
    rw [eval_var, h1]; rfl
  | 3 =>
    change (var (l + 1)).eval _ = _
    rw [eval_var, symVal_lt _ _ _ _ (by omega)]
    exact h1
  | k + 4 => exact eval_nil _

theorem integral_one (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi 0)) :
    IntegrableOn (fun x : Fin 1 → ℝ => F (x 0)) (orth (Fin 1)) ∧
      ∫ x in orth (Fin 1), F (x 0) = ∫ x in Ioi 0, F x := by
  have he := volume_preserving_funUnique (Fin 1) ℝ
  have hp : orth (Fin 1) = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 := by
    ext x; simp [mem_orth]
  rw [hp]
  exact ⟨(he.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hF,
    he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F _⟩

/-- **The value of a massive one-loop block with one line.** -/
theorem oneFac_val (ha : ∀ i, 0 < a i) (hi : i < p) (hl : p ≤ l) (hN : l < N) {d : ℝ} (hd : 0 < d)
    (P : CPoly) :
    IntegrableOn (fun x => P.eval ((oneFac N i l).pt N (d / 2) a x) * (oneFac N i l).w (d / 2) a x)
      (orth _) ∧ (oneFac N i l).val N (d / 2) a P =
        ∫ x in Ioi 0, P.eval (oneVar (d / 2) (a ⟨i, hi⟩) x) * OneFix.oneW d (a ⟨i, hi⟩) x := by
  have h := integral_one _ ((tame_eval (tame_oneVar (d / 2) (ha ⟨i, hi⟩)) P).integrableOn hd
    (ha ⟨i, hi⟩))
  have e : (fun x : Fin 1 → ℝ => P.eval ((oneFac N i l).pt N (d / 2) a x) *
      (oneFac N i l).w (d / 2) a x) = fun x => P.eval (oneVar (d / 2) (a ⟨i, hi⟩) (x 0)) *
        OneFix.oneW d (a ⟨i, hi⟩) (x 0) := by
    funext x; rw [oneFac_pt hi hl hN, oneFac_w hi hl]
  rw [Fac.val]
  change IntegrableOn (fun x : Fin 1 → ℝ => _) (orth (Fin 1)) ∧
    ∫ x in orth (Fin 1), (fun x : Fin 1 → ℝ => _) x = _
  rw [e]
  exact h

theorem integral_two (F : ℝ → ℝ → ℝ)
    (hF : IntegrableOn (fun z : ℝ × ℝ => F z.1 z.2) (Ioi 0 ×ˢ Ioi 0)) :
    IntegrableOn (fun x : Fin 2 → ℝ => F (x 0) (x 1)) (orth (Fin 2)) ∧
      ∫ x in orth (Fin 2), F (x 0) (x 1) =
        ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F z.1 z.2 := by
  have he := volume_preserving_finTwoArrow ℝ
  have hp : orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext x; simp [mem_orth, Fin.forall_fin_two]
  rw [hp]
  exact ⟨(he.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hF,
    he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun z : ℝ × ℝ => F z.1 z.2) _⟩

theorem place_two (hl : p ≤ l) (hm : p ≤ m) (hlm : l ≠ m) (x : Fin 2 → ℝ) :
    place a [l, m] x l = x 0 ∧ place a [l, m] x m = x 1 := by
  constructor
  · simp [place, not_lt.2 hl]
  · have : [l, m].idxOf m = 1 := by simp [hlm]
    simp [place, not_lt.2 hm, this]

theorem twoFac_U (hi : i < p) (hl : p ≤ l) (hm : p ≤ m) (hlm : l ≠ m) (x : Fin 2 → ℝ) :
    (twoFac N i l m).U.eval (place a [l, m] x) = a ⟨i, hi⟩ + (x 0 + x 1) := by
  obtain ⟨h1, h2⟩ := place_two (a := a) hl hm hlm x
  change (norm (var i ++ var l ++ var m)).eval _ = _
  rw [eval_norm, eval_append, eval_append, eval_var, eval_var, eval_var, h1, h2,
    place_photon (ls := [l, m]) hi x]
  ring

theorem twoFac_w (hi : i < p) (hl : p ≤ l) (hm : p ≤ m) (hlm : l ≠ m) (d : ℝ) (x : Fin 2 → ℝ) :
    (twoFac N i l m).w (d / 2) a x = OneFix.oneW d (a ⟨i, hi⟩) (x 0 + x 1) := by
  obtain ⟨h1, h2⟩ := place_two (a := a) hl hm hlm x
  have hU := twoFac_U (N := N) (a := a) hi hl hm hlm x
  rw [OneFix.oneW]
  change (twoFac N i l m).U.eval (place a [l, m] x) ^ _ *
    Real.exp (-((mul (norm (var l ++ var m)) (norm (var l ++ var m))).eval (place a [l, m] x) /
      (twoFac N i l m).U.eval (place a [l, m] x))) = _
  rw [hU, eval_mul, eval_norm, eval_append, eval_var, eval_var, h1, h2, sq]

theorem twoFac_pt (hi : i < p) (hl : p ≤ l) (hm : p ≤ m) (hlm : l ≠ m) (hlN : l < N) (hmN : m < N)
    (s : ℝ) (x : Fin 2 → ℝ) :
    (∀ k ∈ [0, 1, 2], (twoFac N i l m).pt N s a x k = oneVar s (a ⟨i, hi⟩) (x 0 + x 1) k) ∧
      (twoFac N i l m).pt N s a x 3 = x 0 ∧ (twoFac N i l m).pt N s a x 4 = x 1 := by
  obtain ⟨h1, h2⟩ := place_two (a := a) hl hm hlm x
  have hs (k : ℕ) (hk : k < 2) := symVal_own N s (place a [l, m] x) (twoFac N i l m) (j := k) hk
  simp only [twoFac_U (N := N) (a := a) hi hl hm hlm x] at hs
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · change ((twoFac N i l m).atoms.getD k []).eval
      (symVal N [twoFac N i l m] s (place a [l, m] x)) = _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · change (var 0).eval _ = _
      rw [eval_var, symVal_lt _ _ _ _ (by omega)]; rfl
    · refine (eval_var (N + 1 + 0) _).trans ((hs 0 (by omega)).trans ?_)
      change one.eval _ / _ = _
      rw [eval_one, one_div]; rfl
    · refine (eval_var (N + 1 + 1) _).trans ((hs 1 (by omega)).trans ?_)
      change (norm (var l ++ var m)).eval _ / _ = _
      rw [eval_norm, eval_append, eval_var, eval_var, h1, h2]; rfl
  · change (var (l + 1)).eval (symVal N [twoFac N i l m] s (place a [l, m] x)) = _
    rw [eval_var, symVal_lt _ _ _ _ (by omega)]
    exact h1
  · change (var (m + 1)).eval (symVal N [twoFac N i l m] s (place a [l, m] x)) = _
    rw [eval_var, symVal_lt _ _ _ _ (by omega)]
    exact h2

/-- **The value of a massive one-loop block with two lines of the same momentum**, with the
powers `2, 2`: the numerator is `x y Q`, with `Q` a polynomial in `d/2, 1/V, s/V`. -/
theorem twoFac_val (ha : ∀ i, 0 < a i) (hi : i < p) (hl : p ≤ l) (hm : p ≤ m) (hlm : l ≠ m)
    (hlN : l < N) (hmN : m < N) {d : ℝ} (hd : 0 < d) {Q : CPoly}
    (hQ : Q.usesOnly [0, 1, 2] = true) :
    IntegrableOn (fun x => (mulT ([0, 0, 0, 1, 1], 1) Q).eval ((twoFac N i l m).pt N (d / 2) a x) *
      (twoFac N i l m).w (d / 2) a x) (orth _) ∧
        (twoFac N i l m).val N (d / 2) a (mulT ([0, 0, 0, 1, 1], 1) Q) =
          (∫ s in Ioi 0, s ^ 3 * (Q.eval (oneVar (d / 2) (a ⟨i, hi⟩) s) *
            OneFix.oneW d (a ⟨i, hi⟩) s)) / 6 := by
  have hp := ha ⟨i, hi⟩
  have hT := tame_eval (tame_oneVar (d / 2) hp) Q
  have h := FixFubini.integral_split2 (φ := fun s => Q.eval (oneVar (d / 2) (a ⟨i, hi⟩) s) *
      OneFix.oneW d (a ⟨i, hi⟩) s)
    ((hT.1.mul (OneFix.continuousOn_oneW d hp)).mono Ioi_subset_Ici_self)
    (by simpa only [← mul_assoc] using ((OneFix.Tame.id.pow 3).mul hT).integrableOn hd hp)
  have h' := integral_two (fun x y => x * y * (Q.eval (oneVar (d / 2) (a ⟨i, hi⟩) (x + y)) *
      OneFix.oneW d (a ⟨i, hi⟩) (x + y))) h.1
  rw [h.2] at h'
  have e : (fun x : Fin 2 → ℝ => (mulT ([0, 0, 0, 1, 1], 1) Q).eval
      ((twoFac N i l m).pt N (d / 2) a x) * (twoFac N i l m).w (d / 2) a x) =
      fun x => x 0 * x 1 * (Q.eval (oneVar (d / 2) (a ⟨i, hi⟩) (x 0 + x 1)) *
        OneFix.oneW d (a ⟨i, hi⟩) (x 0 + x 1)) := by
    funext x
    obtain ⟨h1, h2, h3⟩ := twoFac_pt (N := N) (a := a) hi hl hm hlm hlN hmN (d / 2) x
    rw [twoFac_w hi hl hm hlm, eval_mulT, eval_of_usesOnly hQ h1]
    simp only [Mono.eval_cons, Mono.eval_nil, zero_add, Nat.reduceAdd, h2, h3]
    push_cast; ring
  rw [Fac.val]
  change IntegrableOn (fun x : Fin 2 → ℝ => _) (orth (Fin 2)) ∧
    ∫ x in orth (Fin 2), (fun x : Fin 2 → ℝ => _) x = _
  rw [e]
  exact h'

end One

end QED.ThreeLoopE.Engine
