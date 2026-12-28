/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopRun
public import QED.FourLoop.LoopD.LineBound
public import QED.FourLoop.SetFour.TraceJoin

/-!
# Group IV(d): the start of a run and the arguments of the program

The program computes the start from the table of the open line. So the files of the runs contain no
start.

* `widthD`: the layout of the numbers; `linePack`: the packed values;
* `symD`, `coefPol`: the coefficient of a word in the program; `startCol`: the start for a list of
  words; `quadRel_start`: **it represents the words with their coefficients**;
* `vecOkD`, `argsOkD`: the check of the vectors of a run; `shareRel_line`: **the vectors represent
  the data of the family**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.TraceModel
open QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceKernel (Vec Dot Col Pol El)
open QED.FourLoop.LoopC (Mom dotOf placeKey)

namespace QED.FourLoop.LoopD

/-! ### The layout -/

/-- The widths of the variables: fields of `46` bits, five powers of the dimension, and `boxL + 1`
powers of the lines `8` and `10`. -/
def widthD (F : Fin 3) : Option (Fin 14) → ℕ :=
  readWidth (fun h : Fin 14 => h.val) 46 8 230 10 (230 * (boxL F + 1))

/-- The ring map to the packed values. -/
noncomputable def linePack (M : ℕ) (F : Fin 3) : PolyZ →+* AddMonoidAlgebra (ZMod M) ℕ :=
  packHom M placeKey (widthD F)

/-- The packed scalar products. -/
noncomputable def lineGram (M : ℕ) (F : Fin 3) : Fin 5 → Fin 5 → AddMonoidAlgebra (ZMod M) ℕ :=
  packG M (colOf placeKey) (colOf (widthD F)) (gramI F)

theorem linePack_none (M : ℕ) (F : Fin 3) : linePack M F (X none) = .single 0 (2 ^ 46) := by
  rw [linePack, packHom_X]
  rfl

theorem linePack_gramP (M : ℕ) (F : Fin 3) (a b : Fin 5) :
    linePack M F (gramP F a b) = lineGram M F a b := packHom_form15 _ _ _ _

/-! ### The coefficients in the program -/

/-- The factors of the coefficients in the program. -/
def symD (i : ℕ) : Dot :=
  let one : Dot := .cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil
  let p (k : ℕ) (d : Dot) : Dot := .cons (nat_lit 0) k (nat_lit 1) (nat_lit 0) d
  let m (k : ℕ) (d : Dot) : Dot := .cons (nat_lit 1) k (nat_lit 1) (nat_lit 0) d
  let x0 := nat_lit 1
  let x1 := nat_lit 16
  let x2 := nat_lit 256
  let x3 := nat_lit 4096
  let x4 := nat_lit 65536
  let x5 := nat_lit 1048576
  let x6 := nat_lit 16777216
  let x11 := nat_lit 17592186044416
  let x13 := nat_lit 4503599627370496
  Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 0) x4 (nat_lit 1) (nat_lit 1) .nil) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 0) x5 (nat_lit 1) (nat_lit 1) .nil) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 0) x6 (nat_lit 1) (nat_lit 1) .nil) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x4 (p x5 (m x1 one))) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x4 (p x6 (p x13 (m x0 (m x3 one))))) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x5 (p x6 (m x2 one))) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x4 (m x0 one)) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x11 one) (fun i _ =>
  Nat.rec (motive := fun _ => Dot) (p x6 (m x3 one)) (fun _ _ => .nil) i) i) i) i) i) i) i) i) i

theorem symD_ok : ∀ F, ∀ i < 9, ∀ M ∈ [0], dotSigns (symD i) = true ∧
    sameTerms M (dotTerms (symD i)) (colTerms (colOf placeKey) (colOf (widthD F)) (symI i)) =
      true := by decide +kernel

theorem sameTerms_zero {M : ℕ} {l l' : List (ℕ × ℤ)} (h : sameTerms 0 l l' = true) :
    sameTerms M l l' = true := by
  rw [sameTerms, List.all_eq_true] at h ⊢
  intro t ht
  have h1 := of_decide_eq_true (h t ht)
  rw [Nat.cast_zero, Int.emod_zero] at h1
  exact decide_eq_true (by rw [h1, Int.zero_emod])

theorem symD_rel (M : ℕ) (F : Fin 3) (i : ℕ) :
    DotRel (TermMod M) (symD i) (linePack M F (form15 (symI i))) := by
  rw [linePack, packHom_form15]
  rcases Nat.lt_or_ge i 9 with hi | hi
  · obtain ⟨h1, h2⟩ := symD_ok F i hi 0 (by simp)
    rw [← termVal_col, ← termVal_eq (sameTerms_zero h2)]
    exact dotRel_terms h1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 : symD (9 + n) = .nil := by rw [Nat.add_comm]; rfl
    have h2 : symI (9 + n) = 0 := by rw [symI, List.getD_eq_default _ _ (by simp)]
    rw [h1, h2, map_zero]
    exact .nil

/-- The product of a polynomial with the factors of the monomial `n`, at most `m`. -/
noncomputable def symProd (M m : ℕ) : ℕ → Pol → Pol :=
  Nat.rec (motive := fun _ => ℕ → Pol → Pol) (fun _ p => p) (fun _ ih n p =>
    Bool.rec (motive := fun _ => Pol)
      (TraceKernel.forceP (TraceKernel.out (TraceKernel.adM M) (TraceKernel.scM M)
        (symD (Nat.pred (Nat.mod n (nat_lit 16)))) p) (ih (Nat.div n (nat_lit 16)))) p
      (Nat.beq n (nat_lit 0))) m

/-- The number at the start for a monomial, times `4` and `u`. -/
def headD (M u : ℕ) (t : ℕ × ℤ × ℤ × ℤ) : ℕ :=
  Nat.mod (Nat.mul u (Int.toNat ((4 * (t.2.1 + t.2.2.1 * 2 ^ 46 + t.2.2.2 * 2 ^ 92)) % (M : ℤ)))) M

/-- **The coefficient of a word in the program**, times `4` and `u`. -/
noncomputable def coefPol (M u : ℕ) : List (ℕ × ℤ × ℤ × ℤ) → Pol
  | [] => .nil
  | t :: s => TraceKernel.forceP (coefPol M u s) fun q =>
    TraceKernel.force (headD M u t) fun c =>
      TraceKernel.merge (TraceKernel.adM M) (symProd M 8 t.1 (.cons (nat_lit 0) c .nil)) q

/-- **The start for the words `W`.** -/
noncomputable def startCol (M u : ℕ) (F : Fin 3) : List LineWord → Col
  | [] => .nil
  | w :: W => .cons (codeD F w.1) (.cons (128 * openTag 4 (codeD F w.1)) (coefPol M u w.2) .nil)
    (startCol M u F W)

section Relation

variable {M : ℕ} (hM : 0 < M) (u : ℕ) (F : Fin 3)

include hM in
theorem symProd_rel (m n : ℕ) {p : Pol} {P : AddMonoidAlgebra (ZMod M) ℕ}
    (hp : PolRel (RepMod M) p P) : PolRel (RepMod M) (symProd M m n p)
      (linePack M F ((digits m n).map (symbol (dotOf (gramP F)))).prod * P) := by
  induction m generalizing n p P with
  | zero =>
    rw [digits, List.map_nil, List.prod_nil, map_one, one_mul]
    exact hp
  | succ m ih =>
    have e : symProd M (m + 1) n p = Bool.rec (motive := fun _ => Pol)
        (TraceKernel.forceP (TraceKernel.out (TraceKernel.adM M) (TraceKernel.scM M)
          (symD (n % 16 - 1)) p) (symProd M m (n / 16))) p (Nat.beq n 0) := rfl
    rw [e, digits]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, List.map_nil, List.prod_nil, map_one, one_mul]
      exact hp
    · rw [show Nat.beq n 0 = false from beq_false hn, ite_eq_right hn, forceP_eq,
        List.map_cons, List.prod_cons, map_mul, symbol_eq, mul_comm (linePack M F (form15 _)),
        mul_assoc]
      exact ih _ (out_rel (arith_mod hM 0) (symD_rel M F _) hp)

include hM in
theorem headD_rel (t : ℕ × ℤ × ℤ × ℤ) : RepMod M (headD M u t) ((u : ZMod M) * (4 *
    ((t.2.1 : ZMod M) + t.2.2.1 * 2 ^ 46 + t.2.2.2 * 2 ^ 92))) := by
  refine repMod_mod hM ?_
  rw [Nat.mul_eq, Nat.cast_mul]
  congr 1
  have h1 : (0 : ℤ) < M := by exact_mod_cast hM
  have h2 := Int.toNat_of_nonneg (Int.emod_nonneg
    (4 * (t.2.1 + t.2.2.1 * 2 ^ 46 + t.2.2.2 * 2 ^ 92)) h1.ne')
  rw [← Int.cast_natCast (R := ZMod M), h2, ZMod.intCast_mod]
  push_cast
  ring

/-- The packed value of the factor of a monomial. -/
theorem linePack_head (c0 c1 c2 : ℤ) :
    linePack M F ((c0 : PolyZ) + (c1 : PolyZ) * X none + (c2 : PolyZ) * X none ^ 2) =
      .single 0 ((c0 : ZMod M) + c1 * 2 ^ 46 + c2 * 2 ^ 92) := by
  simp only [map_add, map_mul, map_pow, map_intCast, linePack_none, intCast_eq_single,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_add,
    smul_zero, add_zero, ← pow_mul]

include hM in
theorem coefPol_rel (w : List ℕ) (s : List (ℕ × ℤ × ℤ × ℤ)) :
    PolRel (RepMod M) (coefPol M u s) (4 * (.single 0 (u : ZMod M) *
      linePack M F (coefP F (w, s)))) := by
  induction s with
  | nil =>
    have h : coefP F (w, []) = 0 := rfl
    rw [h, map_zero, mul_zero, mul_zero]
    exact .nil
  | cons t s ih =>
    have h : coefP F (w, t :: s) =
        ((t.2.1 : PolyZ) + (t.2.2.1 : PolyZ) * X none + (t.2.2.2 : PolyZ) * X none ^ 2) *
        ((digits 8 t.1).map (symbol (dotOf (gramP F)))).prod + coefP F (w, s) := rfl
    have h4 : (4 : AddMonoidAlgebra (ZMod M) ℕ) = .single 0 4 := by
      rw [← Int.cast_ofNat, intCast_eq_single, Int.cast_ofNat]
    rw [coefPol, forceP_eq, TraceModel.force_eq, h, map_add, map_mul, mul_add, mul_add]
    refine merge_rel (arith_mod hM 0) ?_ ih
    refine (congrArg (PolRel (RepMod M) _) ?_).mpr (symProd_rel hM F 8 t.1
      (.cons (k := 0) (headD_rel hM u t) .nil))
    rw [add_zero, linePack_head, h4, mul_comm (linePack M F _), ← mul_assoc, ← mul_assoc,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, add_zero]
    congr 2
    ring

include hM in
/-- **The start represents the words with their coefficients**, times the number `u`. -/
theorem quadRel_start {W : List LineWord} (hW : ∀ w ∈ W, w ∈ lineWords) :
    QuadRel (RepMod M) (.mk .nil .nil .nil (startCol M u F W))
      (startD F W fun w => .single 0 (u : ZMod M) * linePack M F (coefP F w)) := by
  refine ⟨_, _, _, _, rfl, .nil, .nil, .nil, ?_⟩
  rw [startD]
  induction W with
  | nil => exact .nil
  | cons w W ih =>
    rw [startCol, List.map_cons, List.sum_cons]
    refine .cons (openAtD F (hW w (by simp))).fine ?_ (ih fun v hv => hW v (by simp [hv]))
    rw [← add_zero (Finsupp.single (128 * openTag 4 (codeD F w.1)) _)]
    exact .cons (coefPol_rel hM u F w.1 w.2) .nil

end Relation

/-! ### The vectors -/

section Vectors

variable (M : ℕ) (F : Fin 3)

/-- The generator number `j`. -/
def genQ (j : ℕ) : Mom := if h : j < 5 then genD ⟨j, h⟩ else 0

/-- The check of the vector of a momentum. -/
noncomputable def vecOkD (v : Vec) (q : Mom) : Bool :=
  Vec.rec (fun W d => (List.range 5).all fun j =>
    signOk (TraceKernel.wt W j) ((coordD q).getD j 0) &&
      dotOk M (colOf placeKey) (colOf (widthD F)) (d j) (dotG (gramI F) q (genQ j))) v

variable {M F} in
theorem vecRel_line {v : Vec} {q : Mom} (h : vecOkD M F v q = true) :
    VecRel (TermMod M) v (vectD (lineGram M F) q) := by
  cases v with
  | mk W d =>
    refine ⟨W, d, rfl, fun j hj => ?_⟩
    have h1 : (signOk (TraceKernel.wt W j) ((coordD q).getD j 0) &&
        dotOk M (colOf placeKey) (colOf (widthD F)) (d j) (dotG (gramI F) q (genQ j))) = true :=
      List.all_eq_true.1 h j (List.mem_range.2 hj)
    rw [Bool.and_eq_true] at h1
    refine ⟨?_, of_decide_eq_true h1.1⟩
    have e : (vectD (lineGram M F) q).d j =
        colForm M (colOf placeKey) (colOf (widthD F)) (dotG (gramI F) q (genQ j)) := by
      rw [← dotMom_col]
      simp only [vectD, genQ, hj, dite_true]
      rfl
    rw [e]
    exact dotRel_of_check h1.2

/-- **The check of the vectors of a run**: the generators, the vectors of the letters and the four
momenta of the loop. -/
noncomputable def argsOkD (b : Bool) (basis : ℕ → Vec) (k1 k3 pv : Vec) (lineV : ℕ → Vec) : Bool :=
  ((List.range 5).all fun i => vecOkD M F (basis i) (genQ i)) &&
  (vecOkD M F k1 (letterV b 1) && (vecOkD M F k3 (letterV b 3) && (vecOkD M F pv (letterV b 5) &&
  (List.range 6).all fun i => vecOkD M F (lineV i) (ring F (Fin.ofNat 4 i)))))

variable {M F} in
/-- **The vectors of a run represent the data of the family.** The program does not use the factors
of the lines and the scalar products of the lines with the letters. -/
theorem shareRel_line {b : Bool} {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec}
    (h : argsOkD M F b basis k1 k3 pv lineV = true) {dim : ZMod M} :
    ShareRel (TermMod M) dim basis k1 k3 pv 0 0 lineV (fun _ _ => .nil) (fun _ => 0) (fun _ => 0)
      ({ dataD F b (.single 0 dim) (lineGram M F) with
        x := fun _ => .single 0 2 } : Data (AddMonoidAlgebra (ZMod M) ℕ)) (fun _ _ => 0) := by
  simp only [argsOkD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have ht : TermMod M 0 1 0 (1 : ZMod M) := ⟨two_pos, by simp⟩
  refine
    { dim := rfl
      mass := ⟨1, ht, AddMonoidAlgebra.one_def⟩
      basis := fun i hi => ?_
      k1 := vecRel_line h2
      k3 := vecRel_line h3
      pv := vecRel_line h4
      line := fun i hi => vecRel_line (h5 i hi)
      dots := fun _ _ _ _ => .nil
      x := fun i _ => ⟨1, ht, by rw [mul_one]⟩ }
  have h6 := vecRel_line (h1 i hi)
  simp only [genQ, hi, dite_true] at h6
  simp only [dataD, hi, dite_true]
  exact h6

end Vectors

end QED.FourLoop.LoopD

end
