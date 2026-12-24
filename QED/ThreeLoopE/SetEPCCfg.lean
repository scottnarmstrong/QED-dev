/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCConf
public import QED.ThreeLoopE.SetEPCFact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One Boolean for one configuration

This file is independent of the family. A configuration is a term (`PLine`), possibly a block to be
decoupled, and three lines `b` which are the chords. The loop momenta are the chords of the
decoupled term. `pCfg1` and `pCfg2` are the complete checks; `pCfg1_le` and `pCfg2_le` give the
bound by the majorant in the region where the lines are ordered as the chart demands.

The known bounds for the numerator are the list `facts`, the number of covariances and the leading
parts `TX : List PBlk` that have already been taken.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

/-! ### Integer matrices -/

/-- The product of two substitutions, written for evaluation. -/
@[expose] def pMu (A C : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ :=
  fun i r => A i 0 * C 0 r + A i 1 * C 1 r + A i 2 * C 2 r

theorem pMul_eq (A C : Fin 3 → Fin 3 → ℤ) : pMul A C = pMu A C := by
  funext i r; simp [pMul, gActV, pMu, Fin.sum_univ_three]

/-- The determinant. -/
@[expose] def pDet (M : Fin 3 → Fin 3 → ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

theorem pB_det {B : Fin 3 → Fin 3 → ℤ} (h : pDet B ^ 2 = 1) : (pB B).det ^ 2 = 1 := by
  have : (pB B).det = (pDet B : ℝ) := by
    simp only [Matrix.det_fin_three, pB, Matrix.of_apply, pDet]; push_cast; ring
  rw [this]; exact_mod_cast h

/-- An integer, evaluated first if it is small. -/
@[expose] def pForce {α : Type*} (z : ℤ) (f : ℤ → α) : α :=
  if z = 0 then f 0 else if z = 1 then f 1 else if z = -1 then f (-1) else f z

theorem pForce_eq {α : Type*} (z : ℤ) (f : ℤ → α) : pForce z f = f z := by
  unfold pForce; split_ifs <;> simp_all

/-- A `3 × 3` matrix, evaluated first. -/
@[expose] def pEval {α : Type*} (M : Fin 3 → Fin 3 → ℤ) (f : (Fin 3 → Fin 3 → ℤ) → α) : α :=
  pForce (M 0 0) fun a => pForce (M 0 1) fun b => pForce (M 0 2) fun c =>
  pForce (M 1 0) fun a' => pForce (M 1 1) fun b' => pForce (M 1 2) fun c' =>
  pForce (M 2 0) fun a'' => pForce (M 2 1) fun b'' => pForce (M 2 2) fun c'' =>
    f ![![a, b, c], ![a', b', c'], ![a'', b'', c'']]

theorem pEval_eq {α : Type*} (M : Fin 3 → Fin 3 → ℤ) (f : (Fin 3 → Fin 3 → ℤ) → α) :
    pEval M f = f M := by
  simp only [pEval, pForce_eq]
  congr 1
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The inverse of a matrix of determinant `± 1`. -/
@[expose] def pInvZ (M : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ :=
  let d := pDet M
  ![![d * (M 1 1 * M 2 2 - M 1 2 * M 2 1), d * (M 0 2 * M 2 1 - M 0 1 * M 2 2),
      d * (M 0 1 * M 1 2 - M 0 2 * M 1 1)],
    ![d * (M 1 2 * M 2 0 - M 1 0 * M 2 2), d * (M 0 0 * M 2 2 - M 0 2 * M 2 0),
      d * (M 0 2 * M 1 0 - M 0 0 * M 1 2)],
    ![d * (M 1 0 * M 2 1 - M 1 1 * M 2 0), d * (M 0 1 * M 2 0 - M 0 0 * M 2 1),
      d * (M 0 0 * M 1 1 - M 0 1 * M 1 0)]]

/-! ### Known bounds for the monomials -/

/-- The nonzero weights in `{0, 1}³`. -/
@[expose] def pV : List (Fin 3 → Bool) :=
  [![false, false, true], ![false, true, false], ![false, true, true], ![true, false, false],
    ![true, false, true], ![true, true, false], ![true, true, true]]

/-- A condition for three indices, written for evaluation. -/
@[expose] def pAll (p : Fin 3 → Bool) : Bool := p 0 && (p 1 && p 2)

theorem pAll_iff {p : Fin 3 → Bool} : pAll p = true ↔ ∀ r, p r = true := by
  simp [pAll, Fin.forall_fin_succ]

/-- The substitution `C = f.A⁻¹ B` is allowed for the fact `f` and the weights `v`. -/
@[expose] def pFits (f : PFact) (C : Fin 3 → Fin 3 → ℤ) (v : Fin 3 → Bool) : Bool :=
  pAll fun r => pAll fun a => if v r = f.up then
    decide (C a r = 0) || (if f.up then Nat.ble 1 (f.w a) else Nat.beq (f.w a) 0) else
      f.up || decide (C a r = 0) || Nat.ble (f.w a) 1

theorem pFits_iff {f : PFact} {C : Fin 3 → Fin 3 → ℤ} {v : Fin 3 → Bool}
    (h : pFits f C v = true) (a r : Fin 3) : C a r = 0 ∨
      if f.up then (if v r then 1 else 0) ≤ f.w a else f.w a ≤ if v r then 1 else 0 := by
  have := pAll_iff.1 (pAll_iff.1 h r) a
  cases hu : f.up <;> cases hv : v r <;> simp_all

/-- The facts in the momenta `B`. -/
@[expose] def pFacts (facts : List PFact) (B : Fin 3 → Fin 3 → ℤ) :
    List (PFact × (Fin 3 → Fin 3 → ℤ)) :=
  facts.filterMap fun f => pEval (pMu (pInvZ f.A) B) fun C =>
    if pAll (fun a => pAll fun r => decide (pMu f.A C a r = B a r)) then some (f, C) else none

/-- The bounds from the first fact that fits, for each weight. -/
@[expose] def pCons (l : List (PFact × (Fin 3 → Fin 3 → ℤ))) (up : Bool) : List PIneq :=
  pV.filterMap fun v => (l.find? fun p => (p.1.up == up) && pFits p.1 p.2 v).map fun p =>
    if up then (pWtV true v, (p.1.N : ℤ)) else ((pWtV true v).map Neg.neg, -(p.1.N : ℤ))

/-- The bound for the number of covariances. -/
@[expose] def pCd (n : ℕ) : PIneq := ([0, 0, 0, 2, 2, 2, 2, 2, 2], 2 * n)

theorem pLin_wt (v : Fin 3 → Bool) (m : Fin 10 →₀ ℕ) : pLin (pWtV true v) (pVec m) =
    Finsupp.weight (gWt fun r => if v r then 1 else 0) m := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, gWt, gTen, pLin, pWtV, pVec]
  split_ifs <;> simp <;> ring

theorem pLin_neg (l : List ℤ) (hl : l.length = 9) (m : Fin 10 →₀ ℕ) :
    pLin (l.map Neg.neg) (pVec m) = -pLin l (pVec m) := by
  match l, hl with
  | [_, _, _, _, _, _, _, _, _], _ => simp [pLin, pVec]; ring

theorem pCons_holds {facts : List PFact} {B : Fin 3 → Fin 3 → ℤ} {N : MvPolynomial (Fin 10) ℤ}
    (hf : ∀ f ∈ facts, f.Holds N) {l : List (PFact × (Fin 3 → Fin 3 → ℤ))}
    (hl : ∀ q ∈ l, q ∈ pFacts facts B) (up : Bool) {m : Fin 10 →₀ ℕ}
    (hm : m ∈ (gPhi B N).support) : ∀ p ∈ pCons l up, p.Holds (pVec m) := fun p hp => by
  simp only [pCons, List.mem_filterMap, Option.map_eq_some_iff] at hp
  obtain ⟨v, -, ⟨f, C⟩, hq, rfl⟩ := hp
  have h1 := List.find?_some hq
  have h2 := hl _ (List.mem_of_find?_eq_some hq)
  simp only [pFacts, List.mem_filterMap, pEval_eq] at h2
  obtain ⟨f', hf', h2⟩ := h2
  split_ifs at h2 with h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hB : pMul f'.A (pMu (pInvZ f'.A) B) = B := by
    rw [pMul_eq]; funext a r; exact of_decide_eq_true (pAll_iff.1 (pAll_iff.1 h3 a) r)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨hu, h1⟩ := h1
  have h1 := pFits_iff h1
  rw [← hB] at hm
  have l9 : (pWtV true v).length = 9 := rfl
  cases up
  · simp only [Bool.false_eq_true, ite_false, hu] at h1 ⊢
    refine ⟨by simp [l9], ?_⟩
    rw [pLin_neg _ l9, pLin_wt]
    exact neg_le_neg (by exact_mod_cast PFact.ge_of_holds (hf f' hf') hu h1 m hm)
  · simp only [ite_true, hu] at h1 ⊢
    refine ⟨l9, ?_⟩
    rw [pLin_wt]
    refine Int.ofNat_le.2 ?_
    exact PFact.le_of_holds (hf f' hf') hu h1 m hm

theorem pCd_holds {B : Fin 3 → Fin 3 → ℤ} {N : MvPolynomial (Fin 10) ℤ} {n : ℕ}
    (hN : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ n) {m : Fin 10 →₀ ℕ}
    (hm : m ∈ (gPhi B N).support) : (pCd n).Holds (pVec m) := by
  have h := cDeg_gPhi hN m hm
  rw [weight_pCW] at h
  refine ⟨rfl, ?_⟩
  simp [pCd, pLin, pVec]
  linarith [(by exact_mod_cast h : (m 3 + m 4 + m 5 + m 6 + m 7 + m 8 : ℤ) ≤ n)]

/-! ### Blocks and leading parts -/

/-- A block: its loop momenta and its degree. -/
structure PBlk where
  /-- The loop momenta of the block. -/
  J : Fin 3 → Bool
  /-- The largest number of covariances of the block. -/
  n : ℕ

/-- The leading part along several blocks; the last block of the list is taken first. -/
@[expose] noncomputable def pTop (TX : List PBlk) (N : MvPolynomial (Fin 10) ℤ) :
    MvPolynomial (Fin 10) ℤ :=
  TX.foldr (fun Y P => weightedHomogeneousComponent (pBW Y.J) Y.n P) N

/-- The momenta `B` that are inside the block. -/
@[expose] def pInn (J : Fin 3 → Bool) (B : Fin 3 → Fin 3 → ℤ) (r : Fin 3) : Bool :=
  (J 0 || decide (B 0 r = 0)) && (J 1 || decide (B 1 r = 0)) && (J 2 || decide (B 2 r = 0))

/-- The momenta `B` respect the block. -/
@[expose] def pBlkOk (Y : PBlk) (B : Fin 3 → Fin 3 → ℤ) : Bool :=
  decide (∀ a r, B a r = 0 ∨ Y.J a = pInn Y.J B r)

theorem gPhi_pTop {B : Fin 3 → Fin 3 → ℤ} (N : MvPolynomial (Fin 10) ℤ) {m : Fin 10 →₀ ℕ} :
    ∀ TX : List PBlk, (∀ Y ∈ TX, pBlkOk Y B = true) → m ∈ (gPhi B (pTop TX N)).support →
      m ∈ (gPhi B N).support ∧ ∀ Y ∈ TX, Finsupp.weight (pBW (pInn Y.J B)) m = Y.n
  | [], _, hm => ⟨hm, by simp⟩
  | Y :: TX, h, hm => by
    have hY := h Y List.mem_cons_self
    rw [pBlkOk, decide_eq_true_eq] at hY
    rw [pTop, List.foldr_cons, ← component_gPhi hY, mem_support_iff,
      coeff_weightedHomogeneousComponent] at hm
    have hw : Finsupp.weight (pBW (pInn Y.J B)) m = Y.n := by
      by_contra hne; exact hm (ite_eq_right hne)
    rw [ite_eq_left hw, ← mem_support_iff] at hm
    obtain ⟨h1, h2⟩ := gPhi_pTop N TX (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)) hm
    exact ⟨h1, List.forall_mem_cons.2 ⟨hw, h2⟩⟩

/-- Twice the number of covariances inside `I`. -/
@[expose] def pInW (I : Fin 3 → Bool) : List ℤ :=
  let z := fun r q => if I r && I q then (2 : ℤ) else 0
  [0, 0, 0, z 0 0, z 0 1, z 0 2, z 1 1, z 1 2, z 2 2]

/-- The means inside `I` and the covariances between `I` and the other momenta. -/
@[expose] def pCrW (I : Fin 3 → Bool) : List ℤ :=
  let z := fun r => if I r then (1 : ℤ) else 0
  let u := fun r q => if I r = I q then (0 : ℤ) else 1
  [z 0, z 1, z 2, 0, u 0 1, u 0 2, 0, u 1 2, 0]

/-- The means inside `I`. -/
@[expose] def pMnW (I : Fin 3 → Bool) : List ℤ :=
  let z := fun r => if I r then (1 : ℤ) else 0
  [z 0, z 1, z 2, 0, 0, 0, 0, 0, 0]

theorem pLin_in (I : Fin 3 → Bool) (m : Fin 10 →₀ ℕ) :
    pLin (pInW I) (pVec m) = 2 * Finsupp.weight (pBW I) m := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, pBW, gTen, pLin, pInW, pVec]
  cases I 0 <;> cases I 1 <;> cases I 2 <;> simp <;> ring

theorem pLin_split (I : Fin 3 → Bool) (m : Fin 10 →₀ ℕ) : pLin (pWtV true I) (pVec m) =
    pLin (pInW I) (pVec m) + pLin (pCrW I) (pVec m) := by
  simp [pLin, pWtV, pInW, pCrW, pVec]
  cases I 0 <;> cases I 1 <;> cases I 2 <;> simp <;> ring

/-- The bounds for a leading part. -/
@[expose] def pTops (I : Fin 3 → Bool) (n : ℕ) : List PIneq :=
  [((pInW I).map Neg.neg, -(2 * n)), (pInW I, 2 * n), (pCrW I, 0)]

/-- The bounds for the monomials below the leading part without mixed covariances. -/
@[expose] def pLows (I : Fin 3 → Bool) (n : ℕ) : List PIneq := [(pInW I, 2 * n - 2), (pCrW I, 0)]

/-- The block has at most degree `n`, from one known bound. -/
@[expose] def pCap (K : List PIneq) (I : Fin 3 → Bool) (n : ℕ) : Bool :=
  K.any fun p => pImp [p] (pWtV true I) (2 * n)

theorem pCap_sound {K : List PIneq} {I : Fin 3 → Bool} {n : ℕ} (h : pCap K I n = true)
    {m : Fin 10 →₀ ℕ} (hm : ∀ p ∈ K, p.Holds (pVec m)) : pLin (pWtV true I) (pVec m) ≤ 2 * n := by
  simp only [pCap, List.any_eq_true] at h
  obtain ⟨p, hp, h⟩ := h
  exact pImp_sound h (by simpa using hm p hp)

theorem pTops_holds {K : List PIneq} {I : Fin 3 → Bool} {n : ℕ} (h : pCap K I n = true)
    {m : Fin 10 →₀ ℕ} (hm : ∀ p ∈ K, p.Holds (pVec m)) (hw : Finsupp.weight (pBW I) m = n) :
    ∀ p ∈ pTops I n, p.Holds (pVec m) := by
  have h1 := pCap_sound h hm
  have h2 := pLin_in I m
  have h3 := pLin_split I m
  have h4 := pLin_neg (pInW I) rfl m
  rw [hw] at h2
  intro p hp
  simp only [pTops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨rfl, by simp only; omega⟩
  · exact ⟨rfl, by simp only; omega⟩
  · exact ⟨rfl, by simp only; omega⟩

/-- The sums of known bounds that are tried: `K` are the upper, `O` the lower bounds of the
numerator, `U` those of the leading parts. -/
@[expose] def pCand (c : PIneq) (K O U : List PIneq) : List (List PIneq) :=
  [] :: [c] :: K.map (fun k => [k]) ++ O.map (fun k => [k]) ++ U.map (fun u => [u]) ++
  U.map (fun u => [c, u]) ++ K.flatMap (fun k => U.map fun u => [k, u]) ++
  U.flatMap (fun u => U.map fun v => [u, v]) ++ K.flatMap (fun k => U.map fun u => [k, c, u]) ++
  O.flatMap (fun k => U.map fun u => [k, u]) ++
  U.flatMap (fun u => U.flatMap fun v => U.map fun w => [u, v, w]) ++
  K.flatMap fun k => U.flatMap fun u => U.map fun v => [k, u, v]

theorem pCand_holds {c : PIneq} {K O U : List PIneq} {m : List ℕ} (hc : c.Holds m)
    (hK : ∀ p ∈ K, p.Holds m) (hO : ∀ p ∈ O, p.Holds m) (hU : ∀ p ∈ U, p.Holds m) :
    ∀ l ∈ pCand c K O U, ∀ p ∈ l, p.Holds m := by
  intro l hl p hp
  simp only [pCand, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hl
  aesop

/-! ### The check of a configuration -/

/-- The integer data of a term: lines, external momentum, damped lines. -/
structure PLine where
  /-- The momenta of the lines. -/
  L : Fin 9 → Fin 3 → ℤ
  /-- The external momentum of the lines. -/
  e : Fin 9 → ℤ
  /-- The damped lines. -/
  dm : Fin 9 → Bool

/-- Nine rows, evaluated first. -/
@[expose] def pEval9 {α : Type*} (L : Fin 9 → Fin 3 → ℤ) (f : (Fin 9 → Fin 3 → ℤ) → α) : α :=
  pEval ![L 0, L 1, L 2] fun A => pEval ![L 3, L 4, L 5] fun B => pEval ![L 6, L 7, L 8] fun C =>
    f ![A 0, A 1, A 2, B 0, B 1, B 2, C 0, C 1, C 2]

theorem pEval9_eq {α : Type*} (L : Fin 9 → Fin 3 → ℤ) (f : (Fin 9 → Fin 3 → ℤ) → α) :
    pEval9 L f = f L := by
  simp only [pEval9, pEval_eq]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The momenta of the chords `b` of the lines `L`. -/
@[expose] def pBas (L : Fin 9 → Fin 3 → ℤ) (b : Fin 3 → Fin 9) : Fin 3 → Fin 3 → ℤ :=
  pInvZ fun r => L (b r)

/-- An index, evaluated first. -/
@[expose] def pIdx {α : Type*} (x : Fin 3) (g : Fin 3 → α) : α :=
  if x = 0 then g 0 else if x = 1 then g 1 else g 2

theorem pIdx_eq {α : Type*} (x : Fin 3) (g : Fin 3 → α) : pIdx x g = g x := by
  fin_cases x <;> rfl

/-- A kind, evaluated first. -/
@[expose] def pKd {α : Type*} (x : PKind) (g : PKind → α) : α :=
  match x with
  | .free => g .free
  | .electron => g .electron
  | .damped => g .damped
  | .kill => g .kill

theorem pKd_eq {α : Type*} (x : PKind) (g : PKind → α) : pKd x g = g x := by cases x <;> rfl

/-- The smallest chords of the lines, evaluated first. -/
@[expose] def pEvalL {α : Type*} (l : Fin 8 → Fin 3) (f : (Fin 8 → Fin 3) → α) : α :=
  pIdx (l 0) fun a => pIdx (l 1) fun b => pIdx (l 2) fun c => pIdx (l 3) fun d =>
  pIdx (l 4) fun a' => pIdx (l 5) fun b' => pIdx (l 6) fun c' => pIdx (l 7) fun d' =>
    f ![a, b, c, d, a', b', c', d']

theorem pEvalL_eq {α : Type*} (l : Fin 8 → Fin 3) (f : (Fin 8 → Fin 3) → α) : pEvalL l f = f l := by
  simp only [pEvalL, pIdx_eq]
  congr 1
  funext e; fin_cases e <;> rfl

/-- The kinds of the lines, evaluated first. -/
@[expose] def pEvalK {α : Type*} (l : Fin 8 → PKind) (f : (Fin 8 → PKind) → α) : α :=
  pKd (l 0) fun a => pKd (l 1) fun b => pKd (l 2) fun c => pKd (l 3) fun d =>
  pKd (l 4) fun a' => pKd (l 5) fun b' => pKd (l 6) fun c' => pKd (l 7) fun d' =>
    f ![a, b, c, d, a', b', c', d']

theorem pEvalK_eq {α : Type*} (l : Fin 8 → PKind) (f : (Fin 8 → PKind) → α) : pEvalK l f = f l := by
  simp only [pEvalK, pKd_eq]
  congr 1
  funext e; fin_cases e <;> rfl

/-- The conditions for one term in the momenta `B`. -/
@[expose] def pChk (M : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (b : Fin 3 → Fin 9)
    (R : Fin 3 → Fin 3 → ℤ) : Bool :=
  pChartOk M b R && decide (∀ i, -1 ≤ e i ∧ e i ≤ 1) && decide (∀ r, b r ≠ 8) &&
    decide (∀ i : Fin 8, M i.castSucc (pLev M i) ≠ 0)

/-- **The check of a single term.** -/
@[expose] def pCfg1 (ν : Fin 8 → ℕ) (facts : List PFact) (n : ℕ) (X : PLine) (TX : List PBlk)
    (b : Fin 3 → Fin 9) : Bool :=
  pEval (pBas X.L b) fun B => pEval9 (pAct X.L B) fun M =>
  pEvalL (pLev M) fun lv => pEvalK (pKind M X.e X.dm b) fun k =>
  let l := pFacts facts B
  let K := pCons l true
  decide (pDet B ^ 2 = 1) && pEval (pBas M b) (fun R => pChk M X.e b R) &&
  (TX.all fun Y => pBlkOk Y B && pCap K (pInn Y.J B) Y.n) &&
  pRays (pCand (pCd n) K (pCons l.reverse false) (TX.flatMap fun Y => pTops (pInn Y.J B) Y.n))
    ν k lv (fun _ => false) false 0 0

/-- The chords `r` with `p r`, the largest index. -/
@[expose] def pLast (p : Fin 3 → Bool) : Fin 3 := if p 2 then 2 else if p 1 then 1 else 0

/-- The chords `r` with `p r`, the smallest index. -/
@[expose] def pFst (p : Fin 3 → Bool) : Fin 3 := if p 0 then 0 else if p 1 then 1 else 2

/-- The outer chords on changed lines. -/
@[expose] def pOut (M M' : Fin 9 → Fin 3 → ℤ) (I : Fin 3 → Bool) (r : Fin 3) : Bool :=
  !I r && decide (∃ j, M j r ≠ M' j r)

/-- The inner chords on changed lines. -/
@[expose] def pIns (M M' : Fin 9 → Fin 3 → ℤ) (I : Fin 3 → Bool) (r : Fin 3) : Bool :=
  I r && decide (∃ j, M' j r ≠ 0 ∧ ∃ q, M j q ≠ M' j q)

/-- **The check of a difference**: `X` is the term, `X'` the term with the block `Y` decoupled. -/
@[expose] def pCfg2 (ν : Fin 8 → ℕ) (facts : List PFact) (n : ℕ) (X X' : PLine) (TX : List PBlk)
    (Y : PBlk) (cr : Fin 3 → Bool) (b : Fin 3 → Fin 9) : Bool :=
  pEval (pBas X'.L b) fun B => pEval9 (pAct X.L B) fun M =>
  pEval9 (pAct X'.L B) fun M' =>
  pEvalL (pLev M) fun lv => pEvalK (pKind M X.e X.dm b) fun k =>
  pEvalL (pLev M') fun lv' => pEvalK (pKind M' X'.e X'.dm b) fun k' =>
  let l := pFacts facts B
  let K := pCons l true
  let Lo := pCons l.reverse false
  let I := pInn Y.J B
  let U := TX.flatMap fun Y => pTops (pInn Y.J B) Y.n
  let o := pLast (pOut M M' I)
  let i := pFst (pIns M M' I)
  decide (pDet B ^ 2 = 1) && pEval (pBas M b) (fun R => pChk M X.e b R) &&
  pEval (pBas M' b) (fun R => pChk M' X'.e b R) &&
  (TX.all fun Y => pBlkOk Y B && pCap K (pInn Y.J B) Y.n) && pBlkOk Y B && pCap K I Y.n &&
  pDiffOk M M' X.e X'.e X.dm X'.dm I (pOut M M' I) o i &&
  pRays (pCand (pCd n) K Lo U) ν k lv cr true o i &&
  pRays (pCand (pCd n) K Lo (pTops I Y.n ++ U)) ν k' lv' cr true o i &&
  pRays (pCand (pCd n) K Lo (pLows I Y.n ++ U)) ν k lv cr false o i &&
  pRays (pCand (pCd n) K Lo (((pMnW I).map Neg.neg, -1) :: U)) ν k lv cr false o i

end QED.ThreeLoopE.SetEPC
