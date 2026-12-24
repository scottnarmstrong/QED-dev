/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEOneWard
public import QED.ThreeLoopE.SetESplitEval
public import QED.ThreeLoopE.SetESplitSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Letters whose blocks are all one-loop blocks

`Blk` names a one-loop block of a term with `ThmR.Data`: its photon, its electron lines, and whether
it is massive or sharp. `Blk.fac` is the block of a split, `oneVal` the value of a numerator.
`letter_one`: if the kernel check of the split passes, the integral of the letter over the electron
parameters converges and is the sum of the products of the values of the blocks. The electron
lines are at most two for each block, and `d > 4`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.OneLetter

open Engine OneBlock

/-- A one-loop block: the photon `k`, the electron lines `ls`, massive or sharp. -/
structure Blk where
  k : ℕ
  ls : List ℕ
  m : Bool

/-- The block as a factor of a split with `N` parameters. The atoms are those of `massBlock` or
`sharpBlock`; the only symbol is `1 / U`. -/
def Blk.fac (N : ℕ) (B : Blk) : Fac where
  lines := B.ls
  U := (B.k :: B.ls).map fun i => (OneBlock.var i, 1)
  F := bif B.m then B.ls.flatMap fun i => B.ls.map fun j =>
    (madd (OneBlock.var i) (OneBlock.var j), 1) else []
  syms := [CPoly.one]
  atoms := CPoly.var 0 :: CPoly.var (B.k + 1) :: CPoly.var (N + 1) :: B.ls.map fun l =>
    bif B.m then CPoly.var (l + 1) else [(madd (OneBlock.var (l + 1)) (OneBlock.var (N + 1)), 1)]

/-- The photon and the lines are in range, and there are one or two lines. -/
def Blk.ok (p N : ℕ) (B : Blk) : Bool :=
  decide (B.k < p) && (B.ls.all (fun l => decide (p ≤ l) && decide (l < N)) && (decide B.ls.Nodup &&
    (decide (0 < B.ls.length) && decide (B.ls.length ≤ 2))))

/-- The value of a numerator on a massive or sharp one-loop block with `n` lines. -/
noncomputable def oneVal (m : Bool) (n : ℕ) (d b : ℝ) (P : CPoly) : ℝ :=
  match m with
  | true => ∫ x in orth (Fin n), (P.eval fun j => massAt d b j x) * massW d b x
  | false => ∫ x in orth (Fin n), (P.eval fun j => sharpAt d b j x) * vol b x ^ (-(d / 2))

/-- The photon parameter with a given number. -/
noncomputable def ph {p : ℕ} (a : Fin p → ℝ) (k : ℕ) : ℝ := if h : k < p then a ⟨k, h⟩ else 1

/-- The constant pieces of the exponent are the photon parameters `ks`. -/
def cstOK (C : Split) (D : ThmR.Data) (X : ThmR.Term) (ks : List ℕ) : Bool :=
  let l := (X.ex.zip C.ex).filter fun q => q.2.isEmpty
  l.length == ks.length && (l.zip ks).all fun r => decide (r.2 < C.p) &&
    (CPoly.eqv (D.p r.1.1.1) (CPoly.var r.2) && CPoly.eqv (D.p r.1.1.2) CPoly.one)

/-! ### The blocks -/

section Block

variable {p N : ℕ} {ls : List ℕ} {a : Fin p → ℝ} {k : ℕ}

theorem place_photon (hk : k < p) (x : Fin ls.length → ℝ) : place a ls x k = ph a k := by
  simp [place, ph, hk]

theorem place_line (hn : ls.Nodup) (hp : ∀ l ∈ ls, p ≤ l) (x : Fin ls.length → ℝ)
    (i : Fin ls.length) : place a ls x ls[i] = x i := by
  have h1 : ¬ ls[i] < p := not_lt.2 (hp _ (List.getElem_mem i.2))
  have h2 : ls.idxOf ls[i] = i := hn.idxOf_getElem i i.2
  simp only [place, h1, dite_false, h2, i.2, dite_true]

theorem eval_map_one {α : Type*} (l : List α) (f : α → Mono) (v : ℕ → ℝ) :
    CPoly.eval (l.map fun i => (f i, 1)) v = (l.map fun i => (f i).eval v).sum := by
  simp [CPoly.eval, Function.comp_def]

theorem sum_place (hn : ls.Nodup) (hp : ∀ l ∈ ls, p ≤ l) (x : Fin ls.length → ℝ) :
    (ls.map fun l => place a ls x l).sum = ∑ i, x i := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => place_line hn hp x i

theorem eval_U (m : Bool) (hk : k < p) (hn : ls.Nodup) (hp : ∀ l ∈ ls, p ≤ l)
    (x : Fin ls.length → ℝ) :
    (Blk.fac N ⟨k, ls, m⟩).U.eval (place a ls x) = vol (ph a k) x := by
  refine (eval_map_one (k :: ls) OneBlock.var _).trans ?_
  simp only [List.map_cons, List.sum_cons, OneBlock.eval_var, sum_place hn hp, place_photon hk, vol]

theorem eval_F (hn : ls.Nodup) (hp : ∀ l ∈ ls, p ≤ l) (x : Fin ls.length → ℝ) :
    (Blk.fac N ⟨k, ls, true⟩).F.eval (place a ls x) = (∑ i, x i) ^ 2 := by
  simp only [Blk.fac, Bool.cond_true, CPoly.eval_flatMap,
    fun i => eval_map_one ls (fun j => madd (OneBlock.var i) (OneBlock.var j)), Mono.eval_madd,
    OneBlock.eval_var, List.sum_map_mul_left, List.sum_map_mul_right, sum_place hn hp, sq]

theorem symVal_inv {f : Fac} (hf : f.syms = [CPoly.one]) (h : ℝ) (α : ℕ → ℝ) :
    symVal N [f] h α (N + 1) = (f.U.eval α)⁻¹ := by
  have := symVal_own (N := N) (h := h) (α := α) f (j := 0) (by simp [hf])
  simpa [hf, CPoly.eval_one] using this

theorem atom_eq (m : Bool) (hN : ∀ l ∈ ls, l < N) (hkN : k < N) (hk : k < p) (hn : ls.Nodup)
    (hp : ∀ l ∈ ls, p ≤ l) (d : ℝ) (x : Fin ls.length → ℝ) (i : ℕ) (hi : i < ls.length + 3) :
    (Blk.fac N ⟨k, ls, m⟩).pt N (d / 2) a x i =
      match m with
      | true => massAt d (ph a k) i x
      | false => sharpAt d (ph a k) i x := by
  have h0 (j : ℕ) (hj : j < N) : symVal N [Blk.fac N ⟨k, ls, m⟩] (d / 2) (place a ls x) (j + 1) =
      place a ls x j :=
    symVal_lt N _ _ _ (i := j + 1) (by omega)
  have h1 := symVal_inv (N := N) (f := Blk.fac N ⟨k, ls, m⟩) rfl (d / 2) (place a ls x)
  rw [eval_U m hk hn hp] at h1
  have h2 : symVal N [Blk.fac N ⟨k, ls, m⟩] (d / 2) (place a ls x) 0 = d / 2 :=
    symVal_lt N _ _ _ (i := 0) (by omega)
  unfold Fac.pt
  rcases i with _ | _ | _ | j
  · cases m <;> simpa [Blk.fac, CPoly.eval_var, massAt, sharpAt] using h2
  · have := (h0 k hkN).trans (place_photon hk x)
    cases m <;> simpa [Blk.fac, CPoly.eval_var, massAt, sharpAt] using this
  · cases m <;> simpa [Blk.fac, CPoly.eval_var, massAt, sharpAt] using h1
  · have hj : j < ls.length := by omega
    have h3 := (h0 ls[j] (hN _ (List.getElem_mem hj))).trans (place_line hn hp x ⟨j, hj⟩)
    cases m
    · have : ((Blk.fac N ⟨k, ls, false⟩).atoms.getD (j + 3) []) =
          [(madd (OneBlock.var (ls[j] + 1)) (OneBlock.var (N + 1)), 1)] := by
        simp [Blk.fac, List.getD_eq_getElem?_getD, hj]
      change CPoly.eval ((Blk.fac N ⟨k, ls, false⟩).atoms.getD (j + 3) [])
        (symVal N [Blk.fac N ⟨k, ls, false⟩] (d / 2) (place a ls x)) = _
      rw [this]
      simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_madd, OneBlock.eval_var, h3, h1,
        sharpAt, line, hj, dite_true]
      simp [div_eq_mul_inv]
    · have : ((Blk.fac N ⟨k, ls, true⟩).atoms.getD (j + 3) []) = CPoly.var (ls[j] + 1) := by
        simp [Blk.fac, List.getD_eq_getElem?_getD, hj]
      change CPoly.eval ((Blk.fac N ⟨k, ls, true⟩).atoms.getD (j + 3) [])
        (symVal N [Blk.fac N ⟨k, ls, true⟩] (d / 2) (place a ls x)) = _
      rw [this, CPoly.eval_var, h3]
      simp [massAt, line, hj]

/-- The table of a block. -/
def Blk.tab (B : Blk) : Table :=
  match B.m with
  | true => massTab B.ls.length
  | false => sharpTab B.ls.length

/-- The block of the letter engine and its values. -/
theorem exists_block {B : Blk} (hB : B.ok p N = true) (hpN : p ≤ N) {d : ℝ} (hd : 4 < d)
    (ha : ∀ i, 0 < a i) : ∃ S : Engine.Block B.tab, (B.fac N).IsBlock N (d / 2) a S ∧
      ∀ P, S.val P = oneVal B.m B.ls.length d (ph a B.k) P := by
  obtain ⟨k, ls, m⟩ := B
  simp only [Blk.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
  obtain ⟨hk, hl, hn, h1, h2⟩ := hB
  have hb : 0 < ph a k := by simp only [ph, hk, dite_true]; exact ha _
  have hp := fun l h => (hl l h).1
  have hat := atom_eq (a := a) m (fun l h => (hl l h).2) (hk.trans_le hpN) hk hn hp d
  cases m
  · have h3 : (ls.length : ℝ) ≤ 2 := by exact_mod_cast h2
    refine ⟨sharpBlock ls.length h1 (by linarith) hb, ⟨rfl, fun x _ i hi => ?_, fun x _ => ?_⟩,
      fun P => rfl⟩
    · exact (hat x i (by simp [Blk.fac] at hi; omega)).symm
    · have e := eval_U (N := N) false hk hn hp (a := a) x
      change vol (ph a k) x ^ (-(d / 2)) =
        CPoly.eval (Blk.fac N ⟨k, ls, false⟩).U (place a ls x) ^ (-(d / 2)) *
          Real.exp (-(0 / CPoly.eval (Blk.fac N ⟨k, ls, false⟩).U (place a ls x)))
      rw [e, zero_div, neg_zero, Real.exp_zero, mul_one]
      rfl
  · refine ⟨massBlock ls.length (by linarith) hb, ⟨rfl, fun x _ i hi => ?_, fun x _ => ?_⟩,
      fun P => rfl⟩
    · exact (hat x i (by simp [Blk.fac] at hi; omega)).symm
    · have e := eval_U (N := N) true hk hn hp (a := a) x
      have e' := eval_F (N := N) (k := k) hn hp (a := a) x
      change massW d (ph a k) x =
        CPoly.eval (Blk.fac N ⟨k, ls, true⟩).U (place a ls x) ^ (-(d / 2)) *
          Real.exp (-(CPoly.eval (Blk.fac N ⟨k, ls, true⟩).F (place a ls x) /
            CPoly.eval (Blk.fac N ⟨k, ls, true⟩).U (place a ls x)))
      rw [e, e']
      rfl

end Block

/-! ### The letter -/

theorem cst_eq {C : Split} {D : ThmR.Data} {X : ThmR.Term} {ks : List ℕ}
    (h : cstOK C D X ks = true) (a : Fin C.p → ℝ) : C.cst D X a = (ks.map (ph a)).sum := by
  simp only [cstOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have e : ∀ l : List ((ℕ × ℕ) × List ℕ), (l.map fun q => if q.2 = [] then
      (CPoly.eval (D.p q.1.1) (place a [] Fin.elim0)) /
        (CPoly.eval (D.p q.1.2) (place a [] Fin.elim0)) else 0).sum =
      ((l.filter fun q => q.2.isEmpty).map fun q => CPoly.eval (D.p q.1.1) (place a [] Fin.elim0) /
        CPoly.eval (D.p q.1.2) (place a [] Fin.elim0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih => rcases hq : q.2 with _ | ⟨u, v⟩ <;> simp [hq, ih]
  rw [Split.cst, e]
  refine congrArg _ (List.ext_getElem (by simpa using h.1) fun i h1 h2 => ?_)
  simp only [List.length_map] at h1 h2
  obtain ⟨h3, h4, h5⟩ := h.2 _ (List.getElem_mem (n := i) (by simp only [List.length_zip]; omega))
  simp only [List.getElem_zip] at h3 h4 h5
  simp only [List.getElem_map, CPoly.eval_of_eqv h4, CPoly.eval_of_eqv h5, CPoly.eval_var,
    CPoly.eval_one, div_one, place_photon (ls := []) h3]

/-- The split with the one-loop blocks `Bs`. -/
def split (p n : ℕ) (Bs : List Blk) (ex : List (List ℕ)) (reps : List (ℕ × CPoly))
    (num : List (List CPoly)) : Split := ⟨p, n, Bs.map (Blk.fac (p + n)), ex, reps, num⟩

/-- All kernel checks of a letter with one-loop blocks. -/
def check (D : ThmR.Data) (X : ThmR.Term) (p n : ℕ) (Bs : List Blk) (ex : List (List ℕ))
    (reps : List (ℕ × CPoly)) (num : List (List CPoly)) (ks : List ℕ) : Bool :=
  (split p n Bs ex reps num).check D X && (cstOK (split p n Bs ex reps num) D X ks &&
    (Bs.all (Blk.ok p (p + n)) && num.all fun Ns => Ns.length == Bs.length))

/-- **A letter with one-loop blocks**: its electron integral converges and is the sum of the
products of the one-loop values, times the exponential of the photon parameters `ks`. -/
theorem letter_one {D : ThmR.Data} {X : ThmR.Term} {p n : ℕ} {Bs : List Blk} {ex : List (List ℕ)}
    {reps : List (ℕ × CPoly)} {num : List (List CPoly)} {ks : List ℕ}
    (h : check D X p n Bs ex reps num ks = true) {d : ℝ} (hd : 4 < d) {a : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) =
        (Real.exp (-(ks.map (ph a)).sum) * (num.map fun Ns => (List.zipWith (fun B P =>
          oneVal B.m B.ls.length d (ph a B.k) P) Bs Ns).prod).sum : ℝ) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : (split p n Bs ex reps num).fs.length = Bs.length := by simp [split]
  have hf (b : Fin (split p n Bs ex reps num).fs.length) :
      (split p n Bs ex reps num).fac b = (Bs[(b : ℕ)]'(hl ▸ b.2)).fac (p + n) := by
    have hb : (b : ℕ) < Bs.length := hl ▸ b.2
    simp [Split.fac, split, List.getD_eq_getElem?_getD, hb]
  choose S hS hv using fun b : Fin (split p n Bs ex reps num).fs.length =>
    exists_block (a := a) (h3 (Bs[(b : ℕ)]'(hl ▸ b.2)) (List.getElem_mem _))
      (Nat.le_add_right p n) hd ha
  obtain ⟨i, e⟩ := Split.sound_block h1 d ha (S := S) fun b => by rw [hf]; exact hS b
  refine ⟨i, e.trans ?_⟩
  have hc : (split p n Bs ex reps num).cst D X a = (ks.map (ph a)).sum := cst_eq h2 a
  rw [hc]
  refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun Ns hN => ?_)))
  have hN' := h4 Ns hN
  rw [← List.ofFn_getElem (xs := List.zipWith _ Bs Ns), List.prod_ofFn]
  refine Fintype.prod_equiv (finCongr (by simp [hl, hN'])) _ _ fun b => ?_
  have hb : (b : ℕ) < Ns.length := hN' ▸ hl ▸ b.2
  rw [hv]
  simp [List.getD_eq_getElem?_getD, hb]

/-! ### Values -/

section Values

variable {d b : ℝ} {coef : List CPoly} {data kDen : CPoly} {prim : List (ℕ × CPoly)}
  {mult : List CPoly}

theorem mass_one (hd : 4 < d) (hb : 0 < b)
    (h : combOk (massTab 1) massBasis₁ coef data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) : oneVal true 1 d b data =
      (List.zipWith (fun q v => q.eval (cst d b) * v) coef (massVals d b)).sum /
        kDen.eval (cst d b) :=
  (mass_reduce₁ (by linarith) hb h hD).2

theorem mass_two (hd : 4 < d) (hb : 0 < b)
    (h : combOk (massTab 2) massBasis₂ coef data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) : oneVal true 2 d b data =
      (List.zipWith (fun q v => q.eval (cst d b) * v) coef (massVals d b)).sum /
        kDen.eval (cst d b) :=
  (mass_reduce₂ (by linarith) hb h hD).2

theorem sharp_one (hd : 4 < d) (hb : 0 < b) {c : CPoly}
    (h : combOk (sharpTab 1) [shP₁] [c] data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) : oneVal false 1 d b data =
      c.eval (cst d b) * shFix d b / kDen.eval (cst d b) :=
  (sharp_reduce₁ (by push_cast; linarith) hb h hD).2

theorem sharp_two (hd : 4 < d) (hb : 0 < b) {c : CPoly}
    (h : combOk (sharpTab 2) [shP₂] [c] data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) : oneVal false 2 d b data =
      c.eval (cst d b) * shFix d b / kDen.eval (cst d b) :=
  (sharp_reduce₂ (by push_cast; linarith) hb h hD).2

end Values

end QED.ThreeLoopE.OneLetter
