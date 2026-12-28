/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgsRel
public import QED.FourLoop.SetFour.TraceColsRel

/-!
# The start of a run

A run starts with a list of words: the letters of a word as a number, and the coefficient of the
word as a list of terms. A finite check compares the coefficients with products of scalar products.

* `mulTerms`, `powTerms`: products and powers of lists of terms;
* `colOk`: the check of a list of words; `colRel_of_check`, `colRel_scale`: **the list represents
  the family of coefficients**, also after the multiplication with a number;
* `coefTerms`: the coefficient of a word of the group IV(b), times `4`, as a list of terms;
* `startOk`, `quadRel_start`: **the start of a run represents `startC`**.
-/

@[expose] public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Col)
open QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-! ### Products of lists of terms -/

/-- The terms with a coefficient that is not zero. -/
def nzTerms (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.filter fun t => decide (t.2 ≠ 0)

/-- The product of two lists of terms. -/
def mulTerms (l l' : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.flatMap fun a => l'.map fun b => (a.1 + b.1, a.2 * b.2)

/-- The powers of a list of terms. -/
def powTerms (l : List (ℕ × ℤ)) : ℕ → List (ℕ × ℤ)
  | 0 => [(0, 1)]
  | n + 1 => mulTerms (powTerms l n) l

theorem termVal_cons (M : ℕ) (t : ℕ × ℤ) (l : List (ℕ × ℤ)) :
    termVal M (t :: l) = .single t.1 (t.2 : ZMod M) + termVal M l := by
  rw [termVal, List.map_cons, List.sum_cons, termVal]

theorem termVal_append (M : ℕ) (l l' : List (ℕ × ℤ)) :
    termVal M (l ++ l') = termVal M l + termVal M l' := by
  rw [termVal, List.map_append, List.sum_append, termVal, termVal]

theorem termVal_nz (M : ℕ) (l : List (ℕ × ℤ)) : termVal M (nzTerms l) = termVal M l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [termVal_cons, ← ih, nzTerms, List.filter_cons]
    split_ifs with h
    · rw [termVal_cons]; rfl
    · have h0 : t.2 = 0 := by simpa using h
      rw [h0, Int.cast_zero, AddMonoidAlgebra.single_zero, zero_add]; rfl

theorem termVal_mul (M : ℕ) (l l' : List (ℕ × ℤ)) :
    termVal M (mulTerms l l') = termVal M l * termVal M l' := by
  have h (a : ℕ × ℤ) (l' : List (ℕ × ℤ)) :
      termVal M (l'.map fun b => (a.1 + b.1, a.2 * b.2)) =
        .single a.1 (a.2 : ZMod M) * termVal M l' := by
    induction l' with
    | nil => rw [List.map_nil, termVal, List.map_nil, List.sum_nil, mul_zero]
    | cons b l' ih =>
      rw [List.map_cons, termVal_cons, termVal_cons, ih, mul_add,
        AddMonoidAlgebra.single_mul_single, Int.cast_mul]
  induction l with
  | nil => rw [mulTerms, List.flatMap_nil, termVal, List.map_nil, List.sum_nil, zero_mul]
  | cons a l ih =>
    rw [mulTerms, List.flatMap_cons, termVal_append, h, ← mulTerms, ih, termVal_cons, add_mul]

theorem termVal_one (M : ℕ) : termVal M [(0, 1)] = 1 := by
  rw [termVal_cons, Int.cast_one, termVal, List.map_nil, List.sum_nil, add_zero,
    AddMonoidAlgebra.one_def]

theorem termVal_pow (M : ℕ) (l : List (ℕ × ℤ)) (n : ℕ) :
    termVal M (powTerms l n) = termVal M l ^ n := by
  induction n with
  | zero => rw [powTerms, termVal_one, pow_zero]
  | succ n ih => rw [powTerms, termVal_mul, ih, pow_succ]

theorem termVal_const (M : ℕ) (c : ℤ) : termVal M [(0, c)] = c := by
  rw [termVal_cons, termVal, List.map_nil, List.sum_nil, add_zero, intCast_eq_single]

/-! ### The check of a list of words -/

/-- The terms of a polynomial of the program. -/
noncomputable def polTerms (p : Pol) : List (ℕ × ℤ) :=
  Pol.rec [] (fun k c _ ih => (k, (c : ℤ)) :: ih) p

/-- All numbers of a polynomial are at most `M`. -/
noncomputable def polLe (M : ℕ) (p : Pol) : Bool :=
  Pol.rec true (fun _ c _ ih => decide (c ≤ M) && ih) p

theorem polRel_terms {M : ℕ} {p : Pol} (h : polLe M p = true) :
    PolRel (RepMod M) p (termVal M (polTerms p)) := by
  induction p with
  | nil => exact .nil
  | cons k c p ih =>
    have h0 : (decide (c ≤ M) && polLe M p) = true := h
    rw [Bool.and_eq_true] at h0
    have e : termVal M (polTerms (.cons k c p)) =
        .single k (c : ZMod M) + termVal M (polTerms p) := by
      refine (termVal_cons M (k, (c : ℤ)) (polTerms p)).trans ?_
      rw [Int.cast_natCast]
    rw [e]
    exact .cons ⟨rfl, of_decide_eq_true h0.1⟩ (ih h0.2)

/-- The check of the letters of a word. -/
def fineOk (r : ℕ) : Bool := decide (r < 16 ^ 5 ∧ (∀ s < 5, dg r s ≤ 9) ∧
  (∀ s < 5, dg r s ≠ 2 ∧ dg r s ≠ 4) ∧ ∀ i < 2, Paired (kinds r i) = true)

theorem fine_of_check {r : ℕ} (h : fineOk r = true) : Fine r := by
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
  exact ⟨h1, h2, h3, h4⟩

/-- **The check of a list of words**: the letters are those of `L`, and each coefficient has the
terms that belong to it. -/
noncomputable def colOk (M : ℕ) : List (ℕ × List (ℕ × ℤ)) → Col → Bool
  | [], .nil => true
  | e :: L, .cons r (.cons 0 p .nil) t =>
    decide (r = e.1) && (fineOk r && (polLe M p && (sameTerms M (polTerms p) e.2 && colOk M L t)))
  | _, _ => false

/-- The family of coefficients of a list of words. -/
noncomputable def colVal (M : ℕ) (L : List (ℕ × List (ℕ × ℤ))) :
    Cols (AddMonoidAlgebra (ZMod M) ℕ) :=
  (L.map fun e => .single e.1 (.single 0 (termVal M e.2))).sum

theorem colRel_of_check {M : ℕ} : ∀ {L : List (ℕ × List (ℕ × ℤ))} {a : Col},
    colOk M L a = true → ColRel (RepMod M) a (colVal M L)
  | [], .nil, _ => .nil
  | e :: L, .cons r (.cons 0 p .nil) t, h => by
    rw [colOk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h1, h2, h3, h4⟩ := h
    have e1 : colVal M (e :: L) = .single e.1 (.single 0 (termVal M (polTerms p)) + 0) +
        colVal M L := by
      rw [colVal, List.map_cons, List.sum_cons, termVal_eq h3, add_zero, colVal]
    rw [e1]
    exact .cons (fine_of_check h1) (.cons (polRel_terms h2) .nil) (colRel_of_check h4)

/-- The product of all coefficients with the number `u`, as the program computes it. -/
noncomputable def scaleCol (M u : ℕ) (a : Col) : Col :=
  TraceKernel.mapC (fun x => El.rec (motive := fun _ => El) .nil (fun b p _ ih =>
    .cons b (TraceKernel.smul (TraceKernel.scM M) (nat_lit 0) (nat_lit 0) u (nat_lit 0) p) ih) x) a

theorem colRel_scale {M : ℕ} (hM : 0 < M) (u : ℕ) {a : Col}
    {X : Cols (AddMonoidAlgebra (ZMod M) ℕ)} (h : ColRel (RepMod M) a X) :
    ColRel (RepMod M) (scaleCol M u a)
      (all (AddMonoidAlgebra.single 0 (u : ZMod M) • LinearMap.id) X) := by
  refine mapC_rel (fun a S ha => ?_) h
  induction ha with
  | nil => rw [map_zero]; exact .nil
  | @cons s p P t S hp _ ih =>
    rw [map_add]
    have e : (AddMonoidAlgebra.single 0 (u : ZMod M) • LinearMap.id :
        State (AddMonoidAlgebra (ZMod M) ℕ) →ₗ[AddMonoidAlgebra (ZMod M) ℕ] _) (.single s P) =
          .single s (.single 0 (u : ZMod M) * P) := by
      rw [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul]
    rw [e]
    exact .cons (smul_rel (arith_mod hM 0) ⟨two_pos, by simp⟩ hp) ih

/-! ### The words of the group IV(b) -/

section Words

variable {n : ℕ} (κ w : Fin n → ℕ) (g : Fin 5 → Fin 5 → Fin n → ℤ)

/-- The terms of a scalar product. -/
def dotList (v v' : Mom) : List (ℕ × ℤ) := nzTerms (colTerms κ w (dotG g v v'))

theorem termVal_dotList (M : ℕ) (v v' : Mom) :
    termVal M (dotList κ w g v v') = dotMom (packG M κ w g) v v' := by
  rw [dotList, termVal_nz, termVal_col, dotMom_col]

/-- **The coefficient of a word**, times `4`, as a list of terms. -/
def coefTerms (E : Fin 3) (v : Fin 27) : List (ℕ × ℤ) :=
  let k := photonMom E
  let d := dotList κ w g
  ((electronWords.getD v ([], [])).2).flatMap fun c => mulTerms [(0, 4 * c.1)]
    (mulTerms (mulTerms (mulTerms (mulTerms (powTerms (d k.1 k.1) (c.2.getD 0 0))
      (powTerms (d k.1 k.2) (c.2.getD 1 0))) (powTerms (d k.2 k.2) (c.2.getD 2 0)))
        (powTerms (d k.1 ext) (c.2.getD 3 0))) (powTerms (d k.2 ext) (c.2.getD 4 0)))

theorem termVal_coefTerms (M : ℕ) (E : Fin 3) (v : Fin 27) :
    termVal M (coefTerms κ w g E v) = 4 * wordCoef E v (packG M κ w g) := by
  rw [coefTerms, wordCoef]
  induction (electronWords.getD v ([], [])).2 with
  | nil => rw [List.flatMap_nil, List.map_nil, List.sum_nil, mul_zero]; rfl
  | cons c l ih =>
    rw [List.flatMap_cons, termVal_append, ih, List.map_cons, List.sum_cons, mul_add]
    congr 1
    simp only [termVal_mul, termVal_pow, termVal_dotList, termVal_const, Int.cast_mul]
    rw [mul_assoc, Int.cast_ofNat]
    rfl

/-- **The check of the start of a run** for the words `ws` in the order of the list. -/
noncomputable def startOk (M : ℕ) (E : Fin 3) (r : Fin 27 → ℕ) (ws : List (Fin 27))
    (start : Col) : Bool :=
  decide ws.Nodup && colOk M (ws.map fun v => (r v, coefTerms κ w g E v)) start

variable {κ w g} in
/-- **The start of a run represents the words with their coefficients.** -/
theorem quadRel_start {M : ℕ} (hM : 0 < M) (u : ℕ) {E : Fin 3} {r : Fin 27 → ℕ}
    {ws : List (Fin 27)} {start : Col} (h : startOk κ w g M E r ws start = true) :
    QuadRel (RepMod M) (.mk (TraceKernel.mapC (fun x => El.rec (motive := fun _ => El) .nil
        (fun b p _ ih => .cons b (TraceKernel.smul (TraceKernel.scM M) (nat_lit 0) (nat_lit 0) u
          (nat_lit 0) p) ih) x) start) .nil .nil .nil)
      (startC ws.toFinset r fun v => .single 0 (u : ZMod M) * wordCoef E v (packG M κ w g)) := by
  rw [startOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨_, _, _, _, rfl, ?_, .nil, .nil, .nil⟩
  refine (congrArg (ColRel (RepMod M) _) ?_).mpr (colRel_scale hM u (colRel_of_check h.2))
  change ∑ v ∈ ws.toFinset, (Finsupp.single (r v) (Finsupp.single 0
    (4 * (AddMonoidAlgebra.single 0 (u : ZMod M) * wordCoef E v (packG M κ w g)))) :
      Cols (AddMonoidAlgebra (ZMod M) ℕ)) = _
  rw [colVal, map_list_sum, List.map_map, List.map_map, List.sum_toFinset _ h.1]
  refine congrArg _ (List.map_congr_left fun v _ => ?_)
  simp only [Function.comp_apply, termVal_coefTerms]
  rw [mul_left_comm, all, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, Finsupp.lsingle_apply]

end Words

end QED.FourLoop.TraceModel

end
