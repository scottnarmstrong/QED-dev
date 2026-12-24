/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily
public import QED.ThreeLoopE.SetEI1TabWB1Def

/-!
# A chain of checks: words in `u`, then in `s`, then in `g`, then numbers

The check of `MwordPacked` turns a sum of products of moving words into words in one variable, with
constants in the next one. Here three such steps are put together. The numbers of the constants of
one step are the numbers of the moving words of the next one.

* `IdStep`: the meaning of an accepted check, for given values of the words;
* `idFlat`: the words of a target with their constants;
* `idFin`, `idFin_value`: the results of the steps in `s` and `g` for all words in `u`;
* `idTerms`: products of words in the letters `0` and `1` as multiples of `1`, `ζ(2)`, `ζ(3)`;
* `idSame_value`: two lists of terms with equal coefficients have equal values.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

/-! ### Sums -/

/-- Both sums. -/
def idApp : Sum → Sum → Sum
  | .nil, T => T
  | .cons k a b S, T => .cons k a b (idApp S T)

/-- The negative of a sum. -/
def idNeg : Sum → Sum
  | .nil => .nil
  | .cons k a b S => .cons k b a (idNeg S)

/-- All coefficients cancel. -/
noncomputable def idZero (E : Sum) : Bool := E.sub .nil fun t => (t.toSum .nil).isNil

/-- Constants of one step as moving words of the next. -/
def idShift : Sum → Sum
  | .nil => .nil
  | .cons k a b S => .cons (16777216 * k) a b (idShift S)

section Eval

variable (φ : ℕ → ℝ)

theorem idApp_eval (S T : Sum) : (idApp S T).eval φ = S.eval φ + T.eval φ := by
  induction S with
  | nil => simp [idApp, Sum.eval]
  | cons k a b S ih => rw [idApp, Sum.eval, Sum.eval, ih]; ring

theorem idNeg_eval (S : Sum) : (idNeg S).eval φ = -S.eval φ := by
  induction S with
  | nil => simp [idNeg, Sum.eval]
  | cons k a b S ih => rw [idNeg, Sum.eval, Sum.eval, ih]; ring

theorem idZero_eval {E : Sum} (h : idZero E = true) : E.eval φ = 0 := by
  obtain ⟨t, h1, h2⟩ := E.sub_eval φ .nil _ h
  rw [Tree.eval_of_isNil φ h1, Tree.eval, zero_sub] at h2
  exact neg_eq_zero.1 h2.symm

end Eval

theorem idShift_eval {Z : List ℕ → ℝ} (hZ : Z [] = 1) (A : ℕ → ℝ) (S : Sum) :
    (idShift S).eval (keyVal Z A) = S.eval (digitProd A) := by
  induction S with
  | nil => rfl
  | cons k a b S ih =>
    rw [idShift, Sum.eval, Sum.eval, ih, keyVal, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num)]
    simp [keyWord, hZ]

/-! ### One step -/

/-- An accepted check is an identity of values: `A` moving words, `A'` constants, `Z` words in the
current variable (raw letters). Only sums accepted by `ag` are used. -/
def IdStep (W : Table) (ag : Sum → Bool) (A A' : ℕ → ℝ) (Z : List ℕ → ℝ) : Prop :=
  ∀ E m F, ag E = true → check W 4 E m F = true →
    E.eval (keyVal Z A) = m.eval (digitProd A') + F.value A' Z

/-- The words of a target with their constants. -/
def idFlat : List ℕ → Target → List (List ℕ × Sum)
  | _, .nil => []
  | p, .node k m s n => (p ++ [k], m) :: (idFlat (p ++ [k]) s ++ idFlat p n)

theorem idFlat_value (A : ℕ → ℝ) (Z : List ℕ → ℝ) (p : List ℕ) (F : Target) :
    ((idFlat p F).map fun x => x.2.eval (digitProd A) * Z x.1).sum =
      F.value A fun v => Z (p ++ v) := by
  induction F generalizing p with
  | nil => rfl
  | node k m s n is ih =>
    rw [idFlat, List.map_cons, List.sum_cons, List.map_append, List.sum_append, is, ih,
      Target.value]
    simp only [List.append_assoc, List.singleton_append]
    ring

/-- The result of one step for all words of the step before. -/
noncomputable def idAllOk (W : Table) (ag : Sum → Bool) :
    List (List ℕ × Sum) → List (Sum × Target) → Bool
  | [], [] => true
  | x :: l, c :: r => cond (ag (idShift x.2)) (cond (check W 4 (idShift x.2) c.1 c.2)
      (idAllOk W ag l r) false) false
  | _, _ => false

/-- The words of the last two variables with their constants. -/
def idAll : List (List ℕ × Sum) → List (Sum × Target) → List (List ℕ × List ℕ × Sum)
  | x :: l, c :: r => (x.1, [], c.1) :: ((idFlat [] c.2).map fun y => (x.1, y.1, y.2)) ++ idAll l r
  | _, _ => []

variable {W W' : Table} {ag ag' : Sum → Bool} {A A' A'' : ℕ → ℝ} {U S G : List ℕ → ℝ}

theorem idAll_value (h : IdStep W ag A A' G) (hG : G [] = 1) (Y : List ℕ → ℝ) :
    ∀ (l : List (List ℕ × Sum)) (r : List (Sum × Target)), idAllOk W ag l r = true →
      (l.map fun x => x.2.eval (digitProd A) * Y x.1).sum =
        ((idAll l r).map fun y => y.2.2.eval (digitProd A') * (Y y.1 * G y.2.1)).sum
  | [], [], _ => rfl
  | [], _ :: _, h1 => absurd h1 (by simp [idAllOk])
  | _ :: _, [], h1 => absurd h1 (by simp [idAllOk])
  | x :: l, c :: r, h1 => by
    rw [idAllOk] at h1
    cases h2 : ag (idShift x.2) with
    | false => rw [h2] at h1; exact absurd h1 (by simp)
    | true =>
      cases h3 : check W 4 (idShift x.2) c.1 c.2 with
      | false => rw [h2, h3] at h1; exact absurd h1 (by simp)
      | true =>
        rw [h2, h3] at h1
        have h4 := h _ _ _ h2 h3
        have h5 : _ = c.2.value A' G := idFlat_value A' G [] c.2
        rw [idShift_eval hG] at h4
        rw [idAll, List.map_cons, List.sum_cons, idAll_value h hG Y l r h1, List.map_append,
          List.sum_append, List.map_cons, List.sum_cons, List.map_map, h4, hG, mul_one, add_mul,
          ← h5, ← List.sum_map_mul_right]
        congr 3
        refine List.map_congr_left fun y _ => ?_
        simp only [Function.comp_apply]; ring

/-! ### The steps in `s` and `g` for all words in `u` -/

/-- The data for one word in `u`: result of the step in `s`, results of the step in `g`. In `swap`
the sum of the words is first replaced by `E`, which differs by `R` or `-R`. -/
inductive IdCert
  | plain (m : Sum) (F : Target) (g : List (Sum × Target))
  | swap (neg : Bool) (E m : Sum) (F : Target) (g : List (Sum × Target))

/-- The certificates are correct. -/
noncomputable def idOk (W W' : Table) (ag ag' : Sum → Bool) (R : Sum) :
    List (List ℕ × Sum) → List IdCert → Bool
  | [], [] => true
  | x :: l, .plain m F g :: r => cond (ag (idShift x.2)) (cond (check W 4 (idShift x.2) m F)
      (cond (idAllOk W' ag' (([], m) :: idFlat [] F) g) (idOk W W' ag ag' R l r) false) false) false
  | x :: l, .swap neg E m F g :: r => cond (ag E) (cond (check W 4 E m F)
      (cond (idAllOk W' ag' (([], m) :: idFlat [] F) g)
        (cond (idZero (idApp E (idApp (idNeg (idShift x.2)) (bif neg then R else idNeg R))))
          (idOk W W' ag ag' R l r) false) false) false) false
  | _, _ => false

/-- All words in `u`, `s`, `g` with their constants. -/
def idFin : List (List ℕ × Sum) → List IdCert → List (List ℕ × List ℕ × List ℕ × Sum)
  | x :: l, .plain m F g :: r =>
    ((idAll (([], m) :: idFlat [] F) g).map fun y => (x.1, y.1, y.2.1, y.2.2)) ++ idFin l r
  | x :: l, .swap _ _ m F g :: r =>
    ((idAll (([], m) :: idFlat [] F) g).map fun y => (x.1, y.1, y.2.1, y.2.2)) ++ idFin l r
  | _, _ => []

theorem idTwo_value (h : IdStep W ag A A' S) (h' : IdStep W' ag' A' A'' G) (hS : S [] = 1)
    (hG : G [] = 1) {E m : Sum} {F : Target} {g : List (Sum × Target)} (h1 : ag E = true)
    (h2 : check W 4 E m F = true) (h3 : idAllOk W' ag' (([], m) :: idFlat [] F) g = true)
    (w : List ℕ) :
    E.eval (keyVal S A) * U w =
      (((idAll (([], m) :: idFlat [] F) g).map fun y => (w, y.1, y.2.1, y.2.2)).map fun y =>
        y.2.2.2.eval (digitProd A'') * (U y.1 * S y.2.1 * G y.2.2.1)).sum := by
  have h4 := idAll_value h' hG S _ _ h3
  rw [List.map_cons, List.sum_cons, idFlat_value A' S [] F, hS, mul_one] at h4
  rw [h _ _ _ h1 h2, show (F.value A' S) = F.value A' fun v => S ([] ++ v) from rfl, h4,
    ← List.sum_map_mul_right, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp only [Function.comp_apply]; ring

/-- **The steps in `s` and `g`.** -/
theorem idFin_value (h : IdStep W ag A A' S) (h' : IdStep W' ag' A' A'' G) (hS : S [] = 1)
    (hG : G [] = 1) {R : Sum} (hR : R.eval (keyVal S A) = 0) :
    ∀ (l : List (List ℕ × Sum)) (r : List IdCert), idOk W W' ag ag' R l r = true →
      (l.map fun x => x.2.eval (digitProd A) * U x.1).sum =
        ((idFin l r).map fun y => y.2.2.2.eval (digitProd A'') *
          (U y.1 * S y.2.1 * G y.2.2.1)).sum
  | [], [], _ => rfl
  | [], _ :: _, h1 => absurd h1 (by simp [idOk])
  | _ :: _, [], h1 => absurd h1 (by simp [idOk])
  | x :: l, .plain m F g :: r, h1 => by
    rw [idOk] at h1
    simp only [Bool.cond_false_right, Bool.and_eq_true] at h1
    obtain ⟨h2, h3, h4, h5⟩ := h1
    rw [idFin, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      idFin_value h h' hS hG hR l r h5, ← idTwo_value h h' hS hG h2 h3 h4, idShift_eval hS]
  | x :: l, .swap neg E m F g :: r, h1 => by
    rw [idOk] at h1
    simp only [Bool.cond_false_right, Bool.and_eq_true] at h1
    obtain ⟨h2, h3, h4, h6, h5⟩ := h1
    have h7 := idZero_eval (keyVal S A) h6
    have h8 : (bif neg then R else idNeg R).eval (keyVal S A) = 0 := by
      cases neg
      · simp [idNeg_eval, hR]
      · simpa using hR
    rw [idApp_eval, idApp_eval, h8, idNeg_eval, idShift_eval hS] at h7
    rw [idFin, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      idFin_value h h' hS hG hR l r h5, ← idTwo_value h h' hS hG h2 h3 h4]
    congr 2
    linarith

/-! ### Numbers -/

/-- A product of constants as a multiple of one of the constants `i1WB2Const`; `T` has the values of
the single ones. The number `7` stands for a product that is not in the list. -/
def idRed (T : List (ℤ × ℕ)) : ℕ → ℕ → ℤ × ℕ
  | 0, p => bif Nat.beq p 0 then (1, 0) else (1, 7)
  | f + 1, p => bif Nat.beq p 0 then (1, 0) else
    let a := T.getD (p % 4096) (1, 7)
    let b := idRed T f (p / 4096)
    if a.1 = 0 ∨ b.1 = 0 then (0, 0) else if a.2 = 0 then (a.1 * b.1, b.2)
      else if b.2 = 0 then (a.1 * b.1, a.2) else (1, 7)

theorem idRed_value {T : List (ℤ × ℕ)} (h0 : A 0 = 1)
    (hT : ∀ i, i < T.length → A i = ((T.getD i (1, 7)).1 : ℝ) * i1WB2Const (T.getD i (1, 7)).2)
    (f p : ℕ) (h : (idRed T f p).1 = 0 ∨ (idRed T f p).2 < 4) :
    digitProd A p = ((idRed T f p).1 : ℝ) * i1WB2Const (idRed T f p).2 := by
  have h00 : i1WB2Const 0 = 1 := rfl
  induction f generalizing p with
  | zero =>
    rw [idRed] at h ⊢
    cases h1 : Nat.beq p 0 with
    | true => obtain rfl := Nat.eq_of_beq_eq_true h1; simp [h00]
    | false => rw [h1] at h; simp at h
  | succ f ih =>
    rw [idRed] at h ⊢
    cases h1 : Nat.beq p 0 with
    | true => obtain rfl := Nat.eq_of_beq_eq_true h1; simp [h00]
    | false =>
      rw [h1] at h
      simp only [Bool.cond_false] at h ⊢
      rw [digitProd_step h0]
      set a := T.getD (p % 4096) (1, 7) with ha
      set b := idRed T f (p / 4096) with hb
      have ea (h2 : a.1 = 0 ∨ a.2 < 4) : A (p % 4096) = (a.1 : ℝ) * i1WB2Const a.2 := by
        refine hT _ (not_le.1 fun h3 => ?_)
        simp [ha, List.getD, List.getElem?_eq_none h3] at h2
      have eb := ih (p / 4096)
      by_cases h3 : a.1 = 0 ∨ b.1 = 0
      · rw [ite_eq_left h3]
        rcases h3 with h3 | h3
        · rw [ea (.inl h3), h3]; simp
        · rw [eb (.inl h3), h3]; simp
      · rw [ite_eq_right h3] at h ⊢
        obtain ⟨a0, b0⟩ := not_or.1 h3
        have ab : a.1 * b.1 ≠ 0 := mul_ne_zero a0 b0
        by_cases h4 : a.2 = 0
        · rw [ite_eq_left h4] at h ⊢
          rw [ea (.inr (by omega)), eb (.inr (h.resolve_left ab)), h4, h00]
          push_cast; ring
        · rw [ite_eq_right h4] at h ⊢
          by_cases h5 : b.2 = 0
          · rw [ite_eq_left h5] at h ⊢
            rw [ea (.inr (h.resolve_left ab)), eb (.inr (show b.2 < 4 by omega)), h5, h00]
            push_cast; ring
          · rw [ite_eq_right h5] at h
            simp at h

/-- Value of a term, with raw letters. -/
noncomputable def idTerm (U S G : List ℕ → ℝ) (t : I1B1Term) : ℝ :=
  (t.1 : ℝ) * i1WB2Const t.2.1 * (U t.2.2.1 * S t.2.2.2.1 * G t.2.2.2.2)

/-- The constants of one word as terms. -/
def idSplit (T : List (ℤ × ℕ)) (u s g : List ℕ) : Sum → List I1B1Term
  | .nil => []
  | .cons k a b m => ((idRed T 5 k).1 * Int.subNatNat a b, (idRed T 5 k).2, u, s, g) ::
      idSplit T u s g m

/-- All results as terms. -/
def idTerms (T : List (ℤ × ℕ)) (l : List (List ℕ × List ℕ × List ℕ × Sum)) : List I1B1Term :=
  l.flatMap fun y => idSplit T y.1 y.2.1 y.2.2.1 y.2.2.2

theorem idSplit_value {T : List (ℤ × ℕ)} (h0 : A 0 = 1)
    (hT : ∀ i, i < T.length → A i = ((T.getD i (1, 7)).1 : ℝ) * i1WB2Const (T.getD i (1, 7)).2)
    (u s g : List ℕ) (m : Sum) (h : ∀ t ∈ idSplit T u s g m, t.2.1 < 4) :
    m.eval (digitProd A) * (U u * S s * G g) = ((idSplit T u s g m).map (idTerm U S G)).sum := by
  induction m with
  | nil => simp [idSplit, Sum.eval]
  | cons k a b m ih =>
    rw [idSplit] at h ⊢
    have h1 := h _ List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← ih fun t ht => h t (List.mem_cons_of_mem _ ht), Sum.eval,
      idRed_value h0 hT 5 k (.inr h1), idTerm, Int.subNatNat_eq_coe]
    push_cast; ring

theorem idTerms_value {T : List (ℤ × ℕ)} (h0 : A 0 = 1)
    (hT : ∀ i, i < T.length → A i = ((T.getD i (1, 7)).1 : ℝ) * i1WB2Const (T.getD i (1, 7)).2)
    (l : List (List ℕ × List ℕ × List ℕ × Sum)) (h : ∀ t ∈ idTerms T l, t.2.1 < 4) :
    (l.map fun y => y.2.2.2.eval (digitProd A) * (U y.1 * S y.2.1 * G y.2.2.1)).sum =
      ((idTerms T l).map (idTerm U S G)).sum := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [idTerms, List.flatMap_cons] at h ⊢
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      ih fun t ht => h t (List.mem_append_right _ ht),
      idSplit_value h0 hT _ _ _ _ fun t ht => h t (List.mem_append_left _ ht)]
    rfl

/-! ### Comparison of two lists of terms -/

/-- A word as a number in base `64`. -/
def idEnc : List ℕ → ℕ
  | [] => 0
  | a :: w => a + 64 * idEnc w

/-- The word of a number. -/
def idDec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif Nat.beq n 0 then [] else (n % 64) :: idDec f (n / 64)

/-- Key of a term. -/
def idKey (t : I1B1Term) : ℕ :=
  t.2.1 + 4 * (idEnc t.2.2.1 + 262144 * (idEnc t.2.2.2.1 + 262144 * idEnc t.2.2.2.2))

/-- Value of a key. -/
noncomputable def idKeyVal (U S G : List ℕ → ℝ) (n : ℕ) : ℝ :=
  i1WB2Const (n % 4) * (U (idDec 3 (n / 4 % 262144)) * S (idDec 3 (n / 1048576 % 262144)) *
    G (idDec 3 (n / 274877906944)))

/-- Equal words. -/
def idEqW : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: v, b :: w => cond (Nat.beq a b) (idEqW v w) false
  | _, _ => false

theorem idEqW_eq : ∀ {v w : List ℕ}, idEqW v w = true → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp [idEqW])
  | _ :: _, [], h => absurd h (by simp [idEqW])
  | a :: v, b :: w, h => by
    rw [idEqW, Bool.cond_false_right, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, idEqW_eq h.2]

/-- The key of the term can be read again. -/
def idKeyOk (t : I1B1Term) : Bool :=
  Nat.blt t.2.1 4 && Nat.beq (idKey t % 4) t.2.1 &&
    idEqW (idDec 3 (idKey t / 4 % 262144)) t.2.2.1 &&
    idEqW (idDec 3 (idKey t / 1048576 % 262144)) t.2.2.2.1 &&
    idEqW (idDec 3 (idKey t / 274877906944)) t.2.2.2.2

theorem idKeyOk_value {t : I1B1Term} (h : idKeyOk t = true) :
    t.2.1 < 4 ∧ idTerm U S G t = t.1 * idKeyVal U S G (idKey t) := by
  simp only [idKeyOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  rw [idKeyVal, Nat.eq_of_beq_eq_true h2, idEqW_eq h3, idEqW_eq h4, idEqW_eq h5, idTerm]
  ring

/-- Terms as a packed sum. -/
def idPack : List I1B1Term → Sum
  | [] => .nil
  | t :: l => .cons (idKey t) t.1.toNat (-t.1).toNat (idPack l)

theorem idPack_value (l : List I1B1Term) (h : ∀ t ∈ l, idKeyOk t = true) :
    (idPack l).eval (idKeyVal U S G) = (l.map (idTerm U S G)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have e : ((t.1.toNat : ℕ) : ℝ) - ((-t.1).toNat : ℕ) = t.1 := by
      have h1 : ((t.1.toNat : ℕ) : ℤ) - ((-t.1).toNat : ℕ) = t.1 := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
    rw [idPack, Sum.eval, List.map_cons, List.sum_cons, e,
      (idKeyOk_value (h t List.mem_cons_self)).2, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The same terms in another order. -/
noncomputable def idSame (l l' : List I1B1Term) : Bool :=
  l.all idKeyOk && l'.all idKeyOk && idZero (idApp (idPack l) (idNeg (idPack l')))

theorem idSame_value {l l' : List I1B1Term} (h : idSame l l' = true) :
    (l.map (idTerm U S G)).sum = (l'.map (idTerm U S G)).sum := by
  simp only [idSame, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := idZero_eval (idKeyVal U S G) h.2
  rw [idApp_eval, idNeg_eval, idPack_value l h.1.1, idPack_value l' h.1.2] at h1
  linarith

/-- The words of a target with the empty word. -/
def idList (m : Sum) (F : Target) : List (List ℕ × Sum) := ([], m) :: idFlat [] F

/-- The words of a product have the same letters in both tables. -/
noncomputable def idCodes (W At : Table) : ℕ → ℕ → Bool
  | 0, p => Nat.beq p 0
  | f + 1, p => cond (Nat.beq p 0) true (cond (Nat.beq (W.code (p % 4096)) (At.code (p % 4096)))
      (idCodes W At f (p / 4096)) false)

/-- All words of all products have the same letters in both tables. -/
noncomputable def idAgree (W At : Table) : Sum → Bool
  | .nil => true
  | .cons k _ _ S => cond (idCodes W At 5 (k / 16777216)) (idAgree W At S) false

theorem idAgree_eval {V V' : ℕ → ℝ} (h0 : V 0 = 1) (h0' : V' 0 = 1)
    (h : ∀ i, W.code i = W'.code i → V i = V' i) (Z : List ℕ → ℝ) {E : Sum}
    (hE : idAgree W W' E = true) : E.eval (keyVal Z V) = E.eval (keyVal Z V') := by
  have h1 (f p : ℕ) (hp : idCodes W W' f p = true) : digitProd V p = digitProd V' p := by
    induction f generalizing p with
    | zero => obtain rfl := Nat.eq_of_beq_eq_true hp; simp
    | succ f ih =>
      rw [idCodes] at hp
      cases h2 : Nat.beq p 0 with
      | true => obtain rfl := Nat.eq_of_beq_eq_true h2; simp
      | false =>
        rw [h2, Bool.cond_false, Bool.cond_false_right, Bool.and_eq_true] at hp
        rw [digitProd_step h0, digitProd_step h0', ih _ hp.2, h _ (Nat.eq_of_beq_eq_true hp.1)]
  induction E with
  | nil => rfl
  | cons k a b S ih =>
    rw [idAgree, Bool.cond_false_right, Bool.and_eq_true] at hE
    rw [Sum.eval, Sum.eval, ih hE.2, keyVal, keyVal, h1 _ _ hE.1]

/-- The terms of the rows of the table for one basis element: `ex` are the coordinates of the rows,
`a`, `b`, `c` the kernels of the letters, plus one. -/
def idTab (row : ℕ → List I1B1Term) (ex : ℕ → List (ℤ × ℕ)) (a b c : List ℕ) (i : ℕ) :
    List I1B1Term :=
  (List.range 21).flatMap fun n => (ex (n + 1)).flatMap fun e => bif Nat.beq e.2 i then
    (row (n + 1)).map fun t => (e.1 * t.1, t.2.1, t.2.2.1.map (a.getD · 0),
      t.2.2.2.1.map (b.getD · 0), t.2.2.2.2.map (c.getD · 0)) else []

/-- **The chain.** `l`: the words in `u` with their constants; `r`: the certificates; `t`: the terms
of the table. -/
theorem idChain (h : IdStep W ag A A' S) (h' : IdStep W' ag' A' A'' G) (hS : S [] = 1)
    (hG : G [] = 1) {R : Sum} (hR : R.eval (keyVal S A) = 0) {T : List (ℤ × ℕ)} (h0 : A'' 0 = 1)
    (hT : ∀ i, i < T.length → A'' i = ((T.getD i (1, 7)).1 : ℝ) * i1WB2Const (T.getD i (1, 7)).2)
    {l : List (List ℕ × Sum)} {r : List IdCert} {t : List I1B1Term}
    (h1 : idOk W W' ag ag' R l r = true) (h2 : idSame (idTerms T (idFin l r)) t = true) :
    (l.map fun x => x.2.eval (digitProd A) * U x.1).sum = (t.map (idTerm U S G)).sum := by
  rw [idFin_value h h' hS hG hR l r h1, idTerms_value h0 hT, idSame_value h2]
  simp only [idSame, Bool.and_eq_true, List.all_eq_true] at h2
  exact fun x hx => (idKeyOk_value (U := U) (S := S) (G := G) (h2.1.1 x hx)).1

end QED.ThreeLoopE

end
