/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopModel
public import QED.FourLoop.LoopC.LoopStartP
public import QED.FourLoop.SetFour.TraceJoin
public import QED.FourLoop.SetFour.TraceStart

/-!
# Group IV(c): the numbers of a run represent the data of the trace

* `vecOkP`, `argsOkP`: the checks of the vectors of a run; `shareRel_place`: **the vectors represent
  the data of the trace**;
* `startTerms`, `byCode`, `startOkP`: the check of the start of a run; `quadRel_place`: **the start
  represents the words with their coefficients**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceKernel (Vec Dot Col)

namespace QED.FourLoop.LoopC

section Columns

variable (M : ℕ) (κ w : Fin 15 → ℕ)

/-! ### The vectors -/

/-- The generator number `j` of the trace `k`. -/
def genQ (k : Fin 8) (j : ℕ) : Mom := if h : j < 5 then genP k ⟨j, h⟩ else 0

/-- The check of the vector of a momentum. -/
noncomputable def vecOkP (k : Fin 8) (v : Vec) (q : Mom) : Bool :=
  Vec.rec (fun W d => (List.range 5).all fun j =>
    signOk (TraceKernel.wt W j) ((compP k q).getD j 0) &&
      dotOk M κ w (d j) (dotG (gramI (placeFam k)) q (genQ k j))) v

variable {M κ w} in
theorem vecRel_place {k : Fin 8} {v : Vec} {q : Mom} (h : vecOkP M κ w k v q = true) :
    VecRel (TermMod M) v (vectP k (packG M κ w (gramI (placeFam k))) q) := by
  cases v with
  | mk W d =>
    refine ⟨W, d, rfl, fun j hj => ?_⟩
    have h1 : (signOk (TraceKernel.wt W j) ((compP k q).getD j 0) &&
        dotOk M κ w (d j) (dotG (gramI (placeFam k)) q (genQ k j))) = true :=
      List.all_eq_true.1 h j (List.mem_range.2 hj)
    rw [Bool.and_eq_true] at h1
    refine ⟨?_, of_decide_eq_true h1.1⟩
    have e : (vectP k (packG M κ w (gramI (placeFam k))) q).d j =
        colForm M κ w (dotG (gramI (placeFam k)) q (genQ k j)) := by
      rw [← dotMom_col]
      simp only [vectP, genQ, hj, dite_true]
      rfl
    rw [e]
    exact dotRel_of_check h1.2

/-- **The check of the vectors of a run**: the generators, the three momenta of the closed loop and
the six momenta of the open line. -/
noncomputable def argsOkP (k : Fin 8) (basis : ℕ → Vec) (k1 k3 pv : Vec) (lineV : ℕ → Vec) : Bool :=
  ((List.range 5).all fun i => vecOkP M κ w k (basis i) (genQ k i)) &&
  (vecOkP M κ w k k1 (loopVec lF 1) && (vecOkP M κ w k k3 (loopVec lF 3) &&
  (vecOkP M κ w k pv (loopVec lF 5) &&
  (List.range 6).all fun i => vecOkP M κ w k (lineV i) (mom9 (Fin.ofNat 9 i)))))

variable {M κ w} in
/-- **The vectors of a run represent the data of the trace.** The program does not use the factors
of the lines and the scalar products of the lines with the letters. -/
theorem shareRel_place {k : Fin 8} {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec}
    (h : argsOkP M κ w k basis k1 k3 pv lineV = true) {dim : ZMod M} :
    ShareRel (TermMod M) dim basis k1 k3 pv 0 0 lineV (fun _ _ => .nil) (fun _ => 0) (fun _ => 0)
      ({ placeData k (.single 0 dim) (packG M κ w (gramI (placeFam k))) with
        x := fun _ => .single 0 2 } : Data (AddMonoidAlgebra (ZMod M) ℕ)) (fun _ _ => 0) := by
  simp only [argsOkP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have ht : TermMod M 0 1 0 (1 : ZMod M) := ⟨two_pos, by simp⟩
  refine
    { dim := rfl
      mass := ⟨1, ht, AddMonoidAlgebra.one_def⟩
      basis := fun i hi => ?_
      k1 := vecRel_place h2
      k3 := vecRel_place h3
      pv := vecRel_place h4
      line := fun i hi => vecRel_place (h5 i hi)
      dots := fun _ _ _ _ => .nil
      x := fun i _ => ⟨1, ht, by rw [mul_one]⟩ }
  have h6 := vecRel_place (h1 i hi)
  simp only [genQ, hi, dite_true] at h6
  simp only [placeData, hi, dite_true]
  exact h6

/-! ### The start -/

/-- The coefficient of a word at the start, times `4`, as a list of terms. -/
def startTerms (v : List ℕ) : List (ℕ × ℤ) := (startOf v).map fun a =>
  ((a.2.map fun i => κ (Fin.ofNat 15 i)).sum,
    4 * a.1 * ((2 ^ (a.2.map fun i => w (Fin.ofNat 15 i)).sum : ℕ) : ℤ))

/-- An entry in its place of a list that is sorted by the first component. -/
def insCode {α : Type*} (v : ℕ × α) : List (ℕ × α) → List (ℕ × α)
  | [] => [v]
  | a :: s => if v.1 ≤ a.1 then v :: a :: s else a :: insCode v s

/-- A list sorted by the first component. -/
def byCode {α : Type*} (s : List (ℕ × α)) : List (ℕ × α) := s.foldr insCode []

/-- **The check of the start of a run.** The program has the words in the order of their codes. -/
noncomputable def startOkP (start : Col) : Bool :=
  colOk M (byCode (loopWords.map fun v => (codeP v.1, startTerms κ w v.1))) start

end Columns

theorem insCode_perm {α : Type*} (v : ℕ × α) (s : List (ℕ × α)) : (insCode v s).Perm (v :: s) := by
  induction s with
  | nil => exact .refl _
  | cons a s ih =>
    rw [insCode]
    split_ifs
    · exact .refl _
    · exact (ih.cons a).trans (.swap v a s)

theorem byCode_perm {α : Type*} (s : List (ℕ × α)) : (byCode s).Perm s := by
  induction s with
  | nil => exact .refl _
  | cons a s ih =>
    rw [byCode, List.foldr_cons, ← byCode]
    exact (insCode_perm a _).trans (ih.cons a)

theorem start_vars : ∀ v ∈ loopWords, ∀ a ∈ startOf v.1, ∀ i ∈ a.2, i < 14 := by decide +kernel

/-- The terms at the start have the packed values of the coefficients. -/
theorem termVal_start (M : ℕ) (κ w : Option (Fin 14) → ℕ)
    {v : List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))} (hv : v ∈ loopWords) :
    TraceModel.termVal M (startTerms (colOf κ) (colOf w) v.1) = 4 * packHom M κ w (startP v.1) := by
  have hx (i : ℕ) (hi : i < 14) : packHom M κ w (xz i) =
      .single (colOf κ (Fin.ofNat 15 i)) (2 ^ colOf w (Fin.ofNat 15 i)) := by
    have e : Fin.ofNat 15 i = ⟨i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [xz, dite_eq_left hi, packHom_X, e, colOf, colOf, dite_eq_left hi, dite_eq_left hi]
  have hp (s : List ℕ) (hs : ∀ i ∈ s, i < 14) : packHom M κ w (s.map xz).prod =
      .single (s.map fun i => colOf κ (Fin.ofNat 15 i)).sum
        (2 ^ (s.map fun i => colOf w (Fin.ofNat 15 i)).sum) := by
    induction s with
    | nil => rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.sum_nil, List.map_nil,
        List.sum_nil, pow_zero, AddMonoidAlgebra.one_def]
    | cons i s ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hx i (hs i (by simp)),
        ih fun j hj => hs j (by simp [hj]), AddMonoidAlgebra.single_mul_single, List.map_cons,
        List.sum_cons, List.map_cons, List.sum_cons, pow_add]
  rw [TraceModel.termVal, startTerms, List.map_map, startP, Mon.val, map_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  have h4 : (4 : AddMonoidAlgebra (ZMod M) ℕ) = .single 0 4 := by
    rw [← Int.cast_ofNat, intCast_eq_single, Int.cast_ofNat]
  rw [Function.comp_apply, Function.comp_apply, map_mul, map_intCast, hp a.2 (start_vars v hv a ha),
    intCast_eq_single, h4, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    zero_add, zero_add]
  push_cast
  rw [mul_assoc]

/-- **The start of a run represents the words with their coefficients**, times the number `u`. -/
theorem quadRel_place {M : ℕ} (hM : 0 < M) (u : ℕ) {κ w : Option (Fin 14) → ℕ} {start : Col}
    (h : startOkP M (colOf κ) (colOf w) start = true) :
    QuadRel (RepMod M) (.mk .nil .nil .nil (scaleCol M u start))
      (startL fun v => .single 0 (u : ZMod M) * packHom M κ w (startP v.1)) := by
  refine ⟨_, _, _, _, rfl, .nil, .nil, .nil, ?_⟩
  refine (congrArg (ColRel (RepMod M) _) ?_).mpr (colRel_scale hM u (colRel_of_check h))
  change (loopWords.map fun v => (Finsupp.single (codeP v.1) (Finsupp.single 0
    (4 * (AddMonoidAlgebra.single 0 (u : ZMod M) * packHom M κ w (startP v.1)))) :
      Cols (AddMonoidAlgebra (ZMod M) ℕ))).sum = _
  rw [colVal, ((byCode_perm _).map _).sum_eq, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun v hv => ?_)
  simp only [Function.comp_apply, termVal_start M κ w hv]
  rw [mul_left_comm, all, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, Finsupp.lsingle_apply]

end QED.FourLoop.LoopC

end
