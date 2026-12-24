/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedSound
public import QED.Polylog.MovingWordValue

/-!
# The tables of the check by derivatives

`MwordPacked.Table` stores the derivative and the limit of every moving word. Here every row is
compared with the definitions `MwordTable.deletions` and `MwordTable.limit`. The result is
`Table.Ok` for the series of the words `MwordTable.fib`.
-/

@[expose] public section

namespace QED.Polylog.MwordPacked

open WordSeries MwordSum MwordTable

/-! ### Computation -/

/-- Word of a code in base `1024`, whose digits are the letters plus one. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else (c % 1024 - 1) :: dec f (c / 1024)

/-- Code of a word. -/
def enc : List ℕ → ℕ
  | [] => 0
  | a :: w => a + 1 + 1024 * enc w

/-- Search tree of the logarithmic derivatives of differences of letters. -/
inductive Gaps
  | nil
  | node (l : Gaps) (key : ℕ) (S : Sum) (r : Gaps)

/-- Look up a difference; a missing one is a failure. -/
noncomputable def Gaps.get (key : ℕ) (G : Gaps) : (Sum → Bool) → Bool :=
  Gaps.rec (motive := fun _ => (Sum → Bool) → Bool) (fun _ => false)
    (fun _ q S _ il ir K => cond (Nat.beq key q) (K S) (cond (Nat.ble key q) (il K) (ir K))) G

/-- Insert the kernels of a difference, for the word with code `v`. -/
noncomputable def Sum.insAll (v : ℕ) (neg : Bool) (S : Sum) : Tree → (Tree → Bool) → Bool :=
  Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun k a b _ ih t K => mwpForce (Nat.add k (Nat.mul 64 v)) fun key =>
      t.ins key (cond neg b a) (cond neg a b) fun t => ih t K) S

/-- The word has only letters `0`. -/
def zeroCode (v : ℕ) : Bool :=
  cond (Nat.beq v 1) true (cond (Nat.beq v 1025) true (Nat.beq v 1049601))

/-- The terms of one gap. -/
noncomputable def Gaps.term (G : Gaps) (i j v : ℕ) (neg : Bool) (t : Tree) (K : Tree → Bool) :
    Bool :=
  cond (cond (Nat.beq i 0) true (Nat.beq i j)) (K t)
    (G.get (Nat.add (Nat.mul i 1024) j) fun S => S.insAll v neg t K)

/-- All deletions of the word with code `c`. -/
noncomputable def delLoop (G : Gaps) (c fuel : ℕ) :
    ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Tree → (Tree → Bool) → Bool)
    (fun q _ t K => cond (Nat.beq (Nat.div c q) 0) (K t) false)
    (fun _ ih q prev t K => mwpForce (Nat.div c q) fun h => cond (Nat.beq h 0) (K t)
      (mwpForce (Nat.mod h 1024) fun a => mwpForce (Nat.div h 1024) fun h' =>
        mwpForce (cond (Nat.beq h' 0) 1 (Nat.mod h' 1024)) fun nx =>
        mwpForce (Nat.add (Nat.mod c q) (Nat.mul q h')) fun v =>
        mwpForce (Nat.mul q 1024) fun q' =>
        cond (zeroCode v) (ih q' a t K)
          (G.term prev a v false t fun t => G.term a nx v true t fun t => ih q' a t K))) fuel

/-- Subtract the stored derivative. -/
noncomputable def Diff.sub (W : Table) (d : Diff) : Tree → (Tree → Bool) → Bool :=
  Diff.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun k id a b _ ih t K => cond (Nat.ble (Nat.succ k) 64) (cond (Nat.ble (Nat.succ id) 4096)
      (W.get id fun w _ _ => mwpForce (Nat.add k (Nat.mul 64 w)) fun key =>
        t.ins key b a fun t => ih t K) false) false) d

/-- Word of an atom. -/
noncomputable def atomWord (At : Table) (id : ℕ) : List ℕ := dec 5 (At.get id fun w _ _ => w)

/-- Words of a product of atoms, sorted. -/
noncomputable def atomWords (At : Table) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else
      insAtom (atomWord At (c % 4096)) (atomWords At f (c / 4096))

/-- A sum of atoms in the format of the library. -/
noncomputable def Sum.toMw (At : Table) : Sum → MwordSum
  | .nil => []
  | .cons c a b t => ([] :: atomWords At 5 c, [Int.subNatNat a b]) :: Sum.toMw At t

/-- At most five atoms. -/
def Sum.small : Sum → Bool
  | .nil => true
  | .cons c _ _ t => bif Nat.ble (Nat.succ c) (4096 ^ 5) then Sum.small t else false

/-- One row of the table is correct. -/
noncomputable def rowOk (T : MwordTable) (G : Gaps) (W At : Table) (w : ℕ) (d : Diff) (m : Sum) :
    Bool :=
  cond (Nat.beq w 0) false (cond (Nat.beq (enc (dec 5 w)) w) (cond m.small
    (cond (MwordSum.equal (T.limit T.scales (dec 5 w)) (m.toMw At))
      (delLoop G w 6 1 0 .nil fun t => d.sub W t fun t => (t.toSum .nil).isNil) false) false)
        false)

/-- The rows of a subtree, up to a depth. -/
noncomputable def Table.rowsOk (T : MwordTable) (G : Gaps) (W At : Table) : Table → Bool
  | .leaf => true
  | .node w d m l r => cond (rowOk T G W At w d m)
      (cond (Table.rowsOk T G W At l) (Table.rowsOk T G W At r) false) false

/-- A difference agrees with the table of the library. -/
def Sum.isGap : Sum → List (ℕ × ℤ) → Bool
  | .nil, [] => true
  | .cons k a b t, p :: l => cond (Nat.beq k (p.1 + 1)) (cond (Nat.ble (Nat.succ k) 64)
      (bif decide (Int.subNatNat a b = p.2) then Sum.isGap t l else false) false) false
  | _, _ => false

/-- All differences agree with the table of the library. -/
def Gaps.ok (T : MwordTable) : Gaps → Bool
  | .nil => true
  | .node l q S r => cond (S.isGap (T.gap (q / 1024 - 1) (q % 1024 - 1)))
      (cond (Gaps.ok T l) (Gaps.ok T r) false) false

/-! ### Codes -/

theorem enc_lt (w : List ℕ) (h : ∀ a ∈ w, a < 1023) : enc w < 1024 ^ w.length := by
  induction w with
  | nil => simp [enc]
  | cons a w ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    rw [enc, List.length_cons, pow_succ]
    omega

theorem enc_append (u w : List ℕ) : enc (u ++ w) = enc u + 1024 ^ u.length * enc w := by
  induction u with
  | nil => simp [enc]
  | cons a u ih => rw [List.cons_append, enc, enc, ih, List.length_cons, pow_succ]; ring

theorem enc_cons_mod (a : ℕ) (w : List ℕ) (h : a < 1023) : enc (a :: w) % 1024 = a + 1 := by
  rw [enc]; omega

theorem enc_cons_div (a : ℕ) (w : List ℕ) (h : a < 1023) : enc (a :: w) / 1024 = enc w := by
  rw [enc]; omega

theorem enc_eq_zero {w : List ℕ} (h : enc w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w => rw [enc] at h; omega

theorem dec_enc (f : ℕ) (w : List ℕ) (h : ∀ a ∈ w, a < 1023) (hl : w.length ≤ f) :
    dec f (enc w) = w := by
  induction f generalizing w with
  | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; rfl
  | succ f ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      have h1 : Nat.beq (enc (a :: w)) 0 = false := beq_ne (by rw [enc]; omega)
      have ha := h a List.mem_cons_self
      rw [dec, h1, Bool.cond_false, enc_cons_mod a w ha, enc_cons_div a w ha,
        ih w (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simpa using hl)]
      rfl

theorem dec_lt (f c : ℕ) : ∀ a ∈ dec f c, a < 1023 := by
  induction f generalizing c with
  | zero => simp [dec]
  | succ f ih =>
    intro a ha
    rw [dec] at ha
    cases h : Nat.beq c 0 with
    | true => rw [h] at ha; simp at ha
    | false =>
      rw [h, Bool.cond_false, List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact ih _ a ha

theorem dec_length (f c : ℕ) : (dec f c).length ≤ f := by
  induction f generalizing c with
  | zero => simp [dec]
  | succ f ih => rw [dec]; cases Nat.beq c 0 <;> simp [ih]

/-! ### Series of formal sums -/

theorem const_intCast (m : ℤ) : const (m : ℝ) = (m : WordSeries) := by
  let F : ℝ →+* WordSeries :=
    { toFun := const, map_one' := const_one, map_mul' := const_mul, map_zero' := const_zero,
      map_add' := const_add }
  exact map_intCast F m

theorem shuffle_map (f : ℕ → ℕ) (u v : List ℕ) :
    HPL.shuffle (u.map f) (v.map f) = (HPL.shuffle u v).map (List.map f) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [List.map_cons, List.map_cons, HPL.shuffle_cons_cons, HPL.shuffle_cons_cons,
        ← List.map_cons, ihu, ← List.map_cons (f := f) (a := a), ihv]
      simp [Function.comp_def]

section Series

variable (s : ℝ) (Λ : ℕ → ℝ)

/-- Product of the atoms of a term. -/
noncomputable def atomsProd (l : List (List ℕ)) : ℝ :=
  (l.map fun w => mwordInf (w.map Λ)).prod

/-- Series of a term; the letters are raised by one. -/
noncomputable def serTerm (p : MwordKey × List ℤ) : WordSeries :=
  const (poly s p.2 * atomsProd Λ p.1.tail) * word ((p.1.headD []).map Nat.succ)

/-- Series of a formal sum. -/
noncomputable def ser (S : MwordSum) : WordSeries := (S.map (serTerm s Λ)).sum

/-- A word as a function of words. -/
noncomputable def delta (v u : List ℕ) : ℝ := if v = u.map Nat.succ then 1 else 0

variable {s Λ}

theorem ser_cons (p : MwordKey × List ℤ) (S : MwordSum) :
    ser s Λ (p :: S) = serTerm s Λ p + ser s Λ S := by simp [ser]

theorem ser_nil : ser s Λ [] = 0 := rfl

theorem ser_append (S T : MwordSum) : ser s Λ (S ++ T) = ser s Λ S + ser s Λ T := by
  simp [ser]

theorem ser_apply (S : MwordSum) (v : List ℕ) : ser s Λ S v = value s Λ (delta v) S := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rw [ser_cons, WordSeries.add_apply, ih, value_cons, serTerm, const_mul_apply, keyValue]
    simp only [word, delta, atomsProd]
    ring

theorem ser_collect (S : MwordSum) : ser s Λ (collect S) = ser s Λ S := by
  ext v; rw [ser_apply, ser_apply, collect_value]

theorem ser_eq_of_equal {S T : MwordSum} (h : MwordSum.equal S T = true) :
    ser s Λ S = ser s Λ T := by
  ext v; rw [ser_apply, ser_apply, value_eq_of_equal h]

theorem ser_mulTerm (p q : MwordKey × List ℤ) :
    ser s Λ (mulTerm p q) = serTerm s Λ p * serTerm s Λ q := by
  have h1 (l : List (List ℕ)) : atomsProd Λ (p.1.tail.foldr insAtom l) =
      atomsProd Λ p.1.tail * atomsProd Λ l := by
    induction p.1.tail with
    | nil => simp [atomsProd]
    | cons a L ih =>
      rw [List.foldr_cons, atomsProd, insAtom_prod, ← atomsProd, ih]
      simp only [atomsProd, List.map_cons, List.prod_cons]; ring
  have h2 (L : List (List ℕ)) (l : List (List ℕ)) (c : List ℤ) :
      ser s Λ (L.map fun w => (w :: l, c)) = const (poly s c * atomsProd Λ l) *
        ((L.map (List.map Nat.succ)).map word).sum := by
    induction L with
    | nil => simp [ser_nil]
    | cons w L ih =>
      rw [List.map_cons, ser_cons, ih, serTerm]
      simp only [List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons]; ring
  rw [mulTerm, h2, ← shuffle_map, ← word_mul, h1, poly_mul, serTerm, serTerm,
    show poly s p.2 * poly s q.2 * (atomsProd Λ p.1.tail * atomsProd Λ q.1.tail) =
      (poly s p.2 * atomsProd Λ p.1.tail) * (poly s q.2 * atomsProd Λ q.1.tail) by ring,
    const_mul]
  ring

theorem ser_mul (S T : MwordSum) : ser s Λ (MwordSum.mul S T) = ser s Λ S * ser s Λ T := by
  have h1 (p : MwordKey × List ℤ) : ser s Λ (T.flatMap (mulTerm p)) =
      serTerm s Λ p * ser s Λ T := by
    induction T with
    | nil => simp [ser_nil]
    | cons q T ih => rw [List.flatMap_cons, ser_append, ser_mulTerm, ih, ser_cons]; ring
  rw [MwordSum.mul, ser_collect, mulAll]
  induction S with
  | nil => simp [ser_nil]
  | cons p S ih => rw [List.flatMap_cons, ser_append, h1, ih, ser_cons]; ring

theorem ser_one : ser s Λ MwordSum.one = 1 := by
  simp [MwordSum.one, ser, serTerm, atomsProd, word_nil, const_one]

/-- Values of series. -/
theorem ser_evals {Y : List ℕ → ℝ} (S : MwordSum) :
    Evals (fun v => Y (v.map Nat.pred)) (ser s Λ S) (value s Λ Y S) := by
  induction S with
  | nil => exact .zero
  | cons p S ih =>
    rw [ser_cons, value_cons]
    refine .add ?_ ih
    have := Evals.const_mul (poly s p.2 * atomsProd Λ p.1.tail)
      (Evals.word (Y := fun v => Y (v.map Nat.pred)) ((p.1.headD []).map Nat.succ))
    rw [serTerm]
    convert this using 1
    simp only [keyValue, atomsProd, List.map_map]
    rw [show Nat.pred ∘ Nat.succ = id from rfl, List.map_id]
    ring

theorem mult_pred {Y : List ℕ → ℝ} (hY : Mult Y) : Mult fun v => Y (v.map Nat.pred) :=
  ⟨by simpa using hY.one, fun u v => by
    rw [hY.mul, shuffle_map, List.map_map]; rfl⟩

/-! ### Limits and deletions -/

variable {T : MwordTable}

theorem der_ser_atom (hT : T.ok = true) (w : List ℕ) (j : ℕ) :
    der j (ser s Λ (T.atom w)) = 0 := by
  cases w with
  | nil => rw [MwordTable.atom, ser_one, der_one]
  | cons a w =>
    rw [MwordTable.atom]
    cases (a :: w).all (Nat.beq 0) with
    | true => exact der_zero j
    | false =>
      simp only [MwordTable.ok, Bool.and_eq_true] at hT
      have h := hT.2
      rw [Bool.cond_false]
      generalize T.atoms = L at h
      induction L with
      | nil =>
        simp [findAtom, ser, serTerm, word_nil]
      | cons p L ih =>
        rw [List.all_cons, Bool.and_eq_true] at h
        rw [findAtom]
        cases Nat.beq (cmpWord p.1 (a :: w)) 0 with
        | false => exact ih h.2
        | true =>
          rw [Bool.cond_true]
          have h1 := h.1
          generalize p.2 = S at h1
          induction S with
          | nil => exact der_zero j
          | cons q S ihS =>
            rw [List.all_cons, Bool.and_eq_true] at h1
            rw [ser_cons, der_add, ihS h1.2, add_zero, serTerm]
            obtain ⟨(_ | ⟨(_ | ⟨x, y⟩), l⟩), c⟩ := q
            · exact absurd h1.1 (by simp)
            · simp [word_nil]
            · exact absurd h1.1 (by simp)

theorem der_ser_limit (hT : T.ok = true) (ps : List ℤ) (w : List ℕ) (j : ℕ) :
    der j (ser s Λ (T.limit ps w)) = 0 := by
  induction ps generalizing w with
  | nil =>
    cases w with
    | nil => rw [MwordTable.limit, ser_one, der_one]
    | cons a w => exact der_zero j
  | cons p ps ih =>
    rw [MwordTable.limit]
    generalize ([] : List ℕ) = u
    have h0 (u w : List ℕ) :
        der j (ser s Λ (MwordSum.mul (T.atom u) (T.limit ps w))) = 0 := by
      rw [ser_mul, der_mul, der_ser_atom hT, ih]; ring
    induction w generalizing u with
    | nil => rw [limit.go]; exact h0 _ _
    | cons i w ihw =>
      rw [limit.go, ser_append, der_add, h0, zero_add]
      cases Nat.beq i 0 with
      | true => exact ihw _
      | false =>
        rw [Bool.cond_false]
        cases decide ((T.leadOf i).1 = p) with
        | true => exact ihw _
        | false =>
          rw [Bool.cond_false]
          cases decide (p < (T.leadOf i).1) with
          | true => exact ihw _
          | false => exact der_zero j

/-- Coefficient of a kernel in the difference of two letters. -/
noncomputable def gapC (T : MwordTable) (j i i' : ℕ) : WordSeries :=
  ((T.gap i i').map fun k => if k.1 + 1 = j then (k.2 : WordSeries) else 0).sum

theorem ser_push (k : ℕ) (m : ℤ) (S : MwordSum) :
    ser s Λ (S.push k m) = pre (k + 1) ((m : WordSeries) * ser s Λ S) := by
  induction S with
  | nil => refine ext_der (by simp [push, ser_nil]) fun j => ?_
           simp [push, ser_nil, der_pre]
  | cons p S ih =>
    rw [push, List.map_cons, ← push, ser_cons, ih, ser_cons, mul_add, pre_add, serTerm, serTerm,
      ← const_intCast, ← mul_assoc, ← const_mul, pre_word, poly_map_mul, mul_assoc]
    rfl

theorem der_ser_gapTerms (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) (j : ℕ) :
    der j (ser s Λ (gapTerms m S L)) = (m : WordSeries) *
      (L.map fun k => if k.1 + 1 = j then (k.2 : WordSeries) else 0).sum * ser s Λ S := by
  induction L with
  | nil => simp [gapTerms, ser_nil]
  | cons k L ih =>
    rw [gapTerms, ser_append, der_add, ih, ser_push, der_pre, List.map_cons, List.sum_cons]
    by_cases h : j = k.1 + 1
    · rw [ite_eq_left h, ite_eq_left h.symm]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

theorem ser_gapTerms_nil (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) :
    ser s Λ (gapTerms m S L) [] = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [gapTerms, ser_append, WordSeries.add_apply, ih, ser_push, pre_nil, add_zero]

variable (s Λ T) in
/-- Series of a moving word. -/
noncomputable def serW (w : List ℕ) : WordSeries := ser s Λ (T.fib w.length w)

variable (T) in
/-- Fibration with the exact bound. -/
def fibF (w : List ℕ) : MwordSum := T.fib w.length w

theorem deletions_congr {F F' : List ℕ → MwordSum} (n : ℕ) (h : ∀ v, v.length = n → F v = F' v)
    (p : Option ℕ) (u w : List ℕ) (hl : u.length + w.length = n + 1) :
    T.deletions F p u w = T.deletions F' p u w := by
  induction w generalizing p u with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at hl
    rw [deletions, deletions, ih _ (a :: u) (by rw [List.length_cons]; omega),
      h (u.reverse ++ w) (by rw [List.length_append, List.length_reverse]; omega)]

theorem ser_deletions_nil (F : List ℕ → MwordSum) (p : Option ℕ) (u w : List ℕ) :
    ser s Λ (T.deletions F p u w) [] = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons a w ih =>
    cases p <;> simp [deletions, ser_append, forceSum_eq, ser_gapTerms_nil, ih]

theorem serW_cons (a : ℕ) (w : List ℕ) : serW s Λ T (a :: w) =
    ser s Λ (T.limit T.scales (a :: w)) + ser s Λ (T.deletions (fibF T) none [] (a :: w)) := by
  rw [serW, List.length_cons, fib, ser_collect, ser_append,
    deletions_congr w.length (F' := fibF T) (fun v hv => by rw [fibF, hv]) none [] (a :: w)
      (by simp)]

theorem serW_nil : serW s Λ T [] = 1 := ser_one

/-- A word of zeros has value `0`. -/
theorem serW_zero (n : ℕ) : serW s Λ T (List.replicate (n + 1) 0) = 0 := by
  have hr (n : ℕ) : (List.replicate n 0).all (Nat.beq 0) = true := by
    rw [List.all_eq_true]; intro x hx; rw [List.eq_of_mem_replicate hx]; rfl
  have hA (n : ℕ) : ser s Λ (T.atom (List.replicate (n + 1) 0)) = 0 := by
    rw [List.replicate_succ, MwordTable.atom, ← List.replicate_succ, hr]; rfl
  have hL (ps : List ℤ) (n : ℕ) : ser s Λ (T.limit ps (List.replicate (n + 1) 0)) = 0 := by
    induction ps generalizing n with
    | nil => rfl
    | cons p ps ih =>
      rw [MwordTable.limit]
      have key (n m : ℕ) (h : 0 < n + m) : ser s Λ (limit.go T p (T.limit ps)
          (List.replicate m 0) (List.replicate n 0)) = 0 := by
        induction n generalizing m with
        | zero =>
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
          rw [List.replicate_zero, limit.go, ser_mul, List.reverse_replicate, hA, zero_mul]
        | succ n ihn =>
          have e := ihn (m + 1) (by omega)
          rw [List.replicate_succ] at e
          rw [List.replicate_succ, limit.go, ser_append, ser_mul, ← List.replicate_succ, ih,
            mul_zero, zero_add]
          exact e
      exact key (n + 1) 0 (by omega)
  have g0 : T.gap 0 0 = [] := rfl
  have hD (n : ℕ) (p : Option ℕ) (hp : p = none ∨ p = some 0) (u : List ℕ) :
      ser s Λ (T.deletions (fibF T) p u (List.replicate n 0)) = 0 := by
    induction n generalizing p u with
    | zero => rfl
    | succ n ih =>
      have h1 : (List.replicate n 0).headD 0 = 0 := by cases n <;> rfl
      rcases hp with rfl | rfl <;>
      · rw [List.replicate_succ, deletions, ser_append, ih _ (.inr rfl), h1, g0]
        simp [forceSum_eq, gapTerms, ser_nil, g0]
  rw [List.replicate_succ, serW_cons, ← List.replicate_succ, hL, hD _ _ (.inl rfl), add_zero]

/-! ### Soundness of the rows -/

variable {G : Gaps} {W At : Table}

/-- Every difference that is found is correct. -/
def Gaps.Good (T : MwordTable) (G : Gaps) : Prop :=
  ∀ i i' K, i < 1023 → i' < 1023 → G.get ((i + 1) * 1024 + (i' + 1)) K = true →
    ∃ S, K S = true ∧ S.isGap (T.gap i i') = true

theorem Gaps.good_of_ok (h : G.ok T = true) : G.Good T := by
  intro i i' K hi hi' hK
  induction G with
  | nil => exact absurd hK (by simp [Gaps.get])
  | node l q S r il ir =>
    rw [Gaps.ok] at h
    cases h1 : S.isGap (T.gap (q / 1024 - 1) (q % 1024 - 1)) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : l.ok T with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        change cond (Nat.beq _ q) (K S) (cond (Nat.ble _ q) (l.get _ K) (r.get _ K)) = true at hK
        cases h3 : Nat.beq ((i + 1) * 1024 + (i' + 1)) q with
        | true =>
          rw [h3] at hK
          obtain rfl := Nat.eq_of_beq_eq_true h3
          rw [show ((i + 1) * 1024 + (i' + 1)) / 1024 - 1 = i by omega,
            show ((i + 1) * 1024 + (i' + 1)) % 1024 - 1 = i' by omega] at h1
          exact ⟨S, hK, h1⟩
        | false =>
          rw [h3, Bool.cond_false] at hK
          cases h4 : Nat.ble ((i + 1) * 1024 + (i' + 1)) q with
          | true => rw [h4] at hK; exact il h2 hK
          | false => rw [h4] at hK; exact ir h hK

variable (s Λ T) in
/-- Value of a key of a derivative along `j`. -/
noncomputable def phi (j key : ℕ) : WordSeries :=
  if key % 64 = j then serW s Λ T (dec 5 (key / 64)) else 0

theorem phi_mk (j v : ℕ) {k : ℕ} (hk : k < 64) :
    phi s Λ T j (k + 64 * v) = if k = j then serW s Λ T (dec 5 v) else 0 := by
  rw [phi, show (k + 64 * v) % 64 = k by omega, show (k + 64 * v) / 64 = v by omega]

/-- Sign of an insertion. -/
noncomputable def sgn (neg : Bool) : WordSeries := if neg = true then -1 else 1

theorem insAll_cons (v : ℕ) (neg : Bool) (k a b : ℕ) (S : Sum) (t : Tree) (K : Tree → Bool) :
    (Sum.cons k a b S).insAll v neg t K = t.ins (k + 64 * v) (cond neg b a) (cond neg a b)
      fun t => S.insAll v neg t K := by
  rw [show (Sum.cons k a b S).insAll v neg t K = mwpForce (Nat.add k (Nat.mul 64 v)) fun key =>
    t.ins key (cond neg b a) (cond neg a b) fun t => S.insAll v neg t K from rfl]
  simp only [mwpForce_eq, natAdd_eq, natMul_eq]

theorem insAll_eval (j v : ℕ) (neg : Bool) (S : Sum) (L : List (ℕ × ℤ)) (hS : S.isGap L = true)
    (t : Tree) (K : Tree → Bool) (h : S.insAll v neg t K = true) : ∃ t', K t' = true ∧
      t'.eval (phi s Λ T j) = t.eval (phi s Λ T j) + sgn neg *
        (L.map fun k => if k.1 + 1 = j then (k.2 : WordSeries) else 0).sum *
          serW s Λ T (dec 5 v) := by
  induction S generalizing L t with
  | nil =>
    cases L with
    | nil => exact ⟨t, h, by simp⟩
    | cons p l => exact absurd hS (by simp [Sum.isGap])
  | cons k a b S ih =>
    cases L with
    | nil => exact absurd hS (by simp [Sum.isGap])
    | cons p l =>
      rw [Sum.isGap] at hS
      cases h1 : Nat.beq k (p.1 + 1) with
      | false => rw [h1] at hS; exact absurd hS (by simp)
      | true =>
        cases h2 : Nat.ble (Nat.succ k) 64 with
        | false => rw [h1, h2] at hS; exact absurd hS (by simp)
        | true =>
          cases h3 : decide (Int.subNatNat a b = p.2) with
          | false => rw [h1, h2, h3] at hS; exact absurd hS (by simp)
          | true =>
            rw [h1, h2, h3] at hS
            rw [insAll_cons] at h
            obtain ⟨t1, h4, e1⟩ := t.ins_eval (phi s Λ T j) _ _ _ _ h
            obtain ⟨t', h5, e2⟩ := ih l hS t1 h4
            refine ⟨t', h5, ?_⟩
            have hp : (p.2 : WordSeries) = (a : WordSeries) - b := by
              rw [← of_decide_eq_true h3, Int.subNatNat_eq_coe]; push_cast; rfl
            rw [e2, e1, phi_mk j v (Nat.le_of_ble_eq_true h2), List.map_cons, List.sum_cons, hp,
              ← Nat.eq_of_beq_eq_true h1]
            cases neg <;> by_cases hj : k = j <;> simp [sgn, hj] <;> ring

/-- Number of the previous letter, `0` if there is none. -/
def raw : Option ℕ → ℕ
  | none => 0
  | some a => a + 1

/-- Coefficient for the previous letter. -/
noncomputable def gapO (T : MwordTable) (j : ℕ) : Option ℕ → ℕ → WordSeries
  | none, _ => 0
  | some a, i => gapC T j a i

theorem term_eval (hG : G.Good T) (j : ℕ) (i : Option ℕ) (i' v : ℕ) (neg : Bool)
    (hi : ∀ a ∈ i, a < 1023) (hi' : i' < 1023) (t : Tree) (K : Tree → Bool)
    (h : G.term (raw i) (i' + 1) v neg t K = true) : ∃ t', K t' = true ∧
      t'.eval (phi s Λ T j) = t.eval (phi s Λ T j) +
        sgn neg * gapO T j i i' * serW s Λ T (dec 5 v) := by
  cases i with
  | none => exact ⟨t, h, by simp [gapO]⟩
  | some a =>
    change cond (cond (Nat.beq (a + 1) 0) true (Nat.beq (a + 1) (i' + 1))) (K t)
      (G.get ((a + 1) * 1024 + (i' + 1)) fun S => S.insAll v neg t K) = true at h
    rw [show Nat.beq (a + 1) 0 = false from rfl, Bool.cond_false] at h
    cases h1 : Nat.beq (a + 1) (i' + 1) with
    | true =>
      rw [h1] at h
      obtain rfl : a = i' := Nat.succ.inj (Nat.eq_of_beq_eq_true h1)
      exact ⟨t, h, by simp [gapO, gapC, MwordTable.gap]⟩
    | false =>
      rw [h1] at h
      obtain ⟨S, h2, h3⟩ := hG a i' _ (hi a rfl) hi' h
      exact insAll_eval j v neg S _ h3 t K h2

theorem serW_of_zeroCode {v : ℕ} (h : zeroCode v = true) : serW s Λ T (dec 5 v) = 0 := by
  rw [zeroCode] at h
  cases h1 : Nat.beq v 1 with
  | true => rw [Nat.eq_of_beq_eq_true h1]; exact serW_zero 0
  | false =>
    cases h2 : Nat.beq v 1025 with
    | true => rw [Nat.eq_of_beq_eq_true h2]; exact serW_zero 1
    | false =>
      rw [h1, h2] at h
      rw [Nat.eq_of_beq_eq_true h]; exact serW_zero 2

theorem delLoop_succ (c f q prev : ℕ) (t : Tree) (K : Tree → Bool) :
    delLoop G c (f + 1) q prev t K = cond (Nat.beq (c / q) 0) (K t)
      (cond (zeroCode (c % q + q * (c / q / 1024)))
        (delLoop G c f (q * 1024) (c / q % 1024) t K)
        (G.term prev (c / q % 1024) (c % q + q * (c / q / 1024)) false t fun t =>
          G.term (c / q % 1024) (cond (Nat.beq (c / q / 1024) 0) 1 (c / q / 1024 % 1024))
            (c % q + q * (c / q / 1024)) true t fun t =>
              delLoop G c f (q * 1024) (c / q % 1024) t K)) := by
  rw [delLoop]
  simp only [mwpForce_eq, natMod_eq, natDiv_eq, natAdd_eq, natMul_eq]
  rfl

theorem delLoop_eval (hG : G.Good T) (j fuel : ℕ) (p : Option ℕ) (u w : List ℕ)
    (hp : ∀ a ∈ p, a < 1023) (hu : ∀ a ∈ u, a < 1023) (hw : ∀ a ∈ w, a < 1023)
    (hl : u.length + w.length ≤ 6) (t : Tree) (K : Tree → Bool)
    (h : delLoop G (enc (u.reverse ++ w)) fuel (1024 ^ u.length) (raw p) t K = true) :
    ∃ t', K t' = true ∧ t'.eval (phi s Λ T j) = t.eval (phi s Λ T j) +
      der j (ser s Λ (T.deletions (fibF T) p u w)) := by
  have hur : ∀ a ∈ u.reverse, a < 1023 := fun a ha => hu a (List.mem_reverse.1 ha)
  have hq : enc u.reverse < 1024 ^ u.length := by simpa using enc_lt u.reverse hur
  have hc : enc (u.reverse ++ w) = enc u.reverse + 1024 ^ u.length * enc w := by
    rw [enc_append, List.length_reverse]
  have hdiv : enc (u.reverse ++ w) / 1024 ^ u.length = enc w := by
    rw [hc, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hq, zero_add]
  have hmod : enc (u.reverse ++ w) % 1024 ^ u.length = enc u.reverse := by
    rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  induction fuel generalizing p u w t with
  | zero =>
    change cond (Nat.beq (enc (u.reverse ++ w) / 1024 ^ u.length) 0) (K t) false = true at h
    rw [hdiv] at h
    cases h1 : Nat.beq (enc w) 0 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [enc_eq_zero (Nat.eq_of_beq_eq_true h1)]
      exact ⟨t, h, by simp [deletions, ser_nil]⟩
  | succ fuel ih =>
    rw [delLoop_succ, hdiv, hmod] at h
    cases w with
    | nil => exact ⟨t, h, by simp [deletions, ser_nil]⟩
    | cons a w =>
      have ha := hw a List.mem_cons_self
      have hw' : ∀ b ∈ w, b < 1023 := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      have h1 : Nat.beq (enc (a :: w)) 0 = false := beq_ne (by rw [enc]; omega)
      rw [List.length_cons] at hl
      have hv : enc u.reverse + 1024 ^ u.length * enc w = enc (u.reverse ++ w) := by
        rw [enc_append, List.length_reverse]
      have hdec : dec 5 (enc (u.reverse ++ w)) = u.reverse ++ w :=
        dec_enc 5 _ (fun b hb => (List.mem_append.1 hb).elim (hur b) (hw' b))
          (by rw [List.length_append, List.length_reverse]; omega)
      have hnx : cond (Nat.beq (enc w) 0) 1 (enc w % 1024) = w.headD 0 + 1 := by
        cases w with
        | nil => rfl
        | cons b w =>
          rw [show Nat.beq (enc (b :: w)) 0 = false from beq_ne (by rw [enc]; omega),
            Bool.cond_false, enc_cons_mod b w (hw' b List.mem_cons_self)]
          rfl
      have hhd : w.headD 0 < 1023 := by
        cases w with
        | nil => simp
        | cons b w => exact hw' b List.mem_cons_self
      rw [h1, Bool.cond_false, enc_cons_mod a w ha, enc_cons_div a w ha, hnx, hv] at h
      have next (t : Tree) (h : delLoop G (enc (u.reverse ++ a :: w)) fuel
          (1024 ^ u.length * 1024) (a + 1) t K = true) : ∃ t', K t' = true ∧
          t'.eval (phi s Λ T j) = t.eval (phi s Λ T j) +
            der j (ser s Λ (T.deletions (fibF T) (some a) (a :: u) w)) := by
        have e : u.reverse ++ a :: w = (a :: u).reverse ++ w := by simp
        have hu' : ∀ b ∈ a :: u, b < 1023 := List.forall_mem_cons.2 ⟨ha, hu⟩
        have hur' : ∀ b ∈ (a :: u).reverse, b < 1023 := fun b hb =>
          hu' b (List.mem_reverse.1 hb)
        have hq' : enc (a :: u).reverse < 1024 ^ (a :: u).length := by
          simpa using enc_lt (a :: u).reverse hur'
        have hc' : enc ((a :: u).reverse ++ w) =
            enc (a :: u).reverse + 1024 ^ (a :: u).length * enc w := by
          rw [enc_append, List.length_reverse]
        rw [e, ← pow_succ] at h
        refine ih (some a) (a :: u) w (fun b hb => by cases hb; exact ha) hu' hw'
          (by rw [List.length_cons]; omega) t h hur' hq' hc' ?_ ?_
        · rw [hc', Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hq', zero_add]
        · rw [hc', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq']
      have hS : ser s Λ (fibF T (u.reverse ++ w)) = serW s Λ T (u.reverse ++ w) := rfl
      have hdel : der j (ser s Λ (T.deletions (fibF T) p u (a :: w))) =
          (gapO T j p a - gapC T j a (w.headD 0)) * serW s Λ T (u.reverse ++ w) +
            der j (ser s Λ (T.deletions (fibF T) (some a) (a :: u) w)) := by
        cases p with
        | none =>
          simp only [deletions, forceSum_eq, ser_append, der_add, der_ser_gapTerms, hS, gapO,
            ser_nil, der_zero, gapC]
          push_cast; ring
        | some b =>
          simp only [deletions, forceSum_eq, ser_append, der_add, der_ser_gapTerms, hS, gapO,
            gapC]
          push_cast; ring
      cases h2 : zeroCode (enc (u.reverse ++ w)) with
      | true =>
        rw [h2] at h
        obtain ⟨t', h3, e⟩ := next t h
        have h0 := serW_of_zeroCode (s := s) (Λ := Λ) (T := T) h2
        rw [hdec] at h0
        exact ⟨t', h3, by rw [e, hdel, h0, mul_zero, zero_add]⟩
      | false =>
        rw [h2, Bool.cond_false] at h
        obtain ⟨t1, h3, e1⟩ := term_eval (s := s) (Λ := Λ) hG j p a _ false hp ha t _ h
        obtain ⟨t2, h4, e2⟩ := term_eval (s := s) (Λ := Λ) hG j (some a) _ _ true
          (fun b hb => by cases hb; exact ha) hhd t1 _ h3
        obtain ⟨t', h5, e⟩ := next t2 h4
        refine ⟨t', h5, ?_⟩
        rw [e, e2, e1, hdel, hdec]
        simp only [sgn, gapO, Bool.false_eq_true, ite_false, ite_true]
        ring

/-- The code stored for an index. -/
noncomputable def Table.code (W : Table) (id : ℕ) : ℕ := W.get id fun w _ _ => w

variable (s Λ T W) in
/-- Series of the moving word with index `id`. -/
noncomputable def serV (id : ℕ) : WordSeries := serW s Λ T (dec 5 (W.code id))

variable (Λ At) in
/-- Value of the atom with index `id`. -/
noncomputable def atomV (id : ℕ) : ℝ := mwordInf ((atomWord At id).map Λ)

theorem Table.get_zero {R : Type} (W : Table) (K : ℕ → Diff → Sum → R) :
    W.get 0 K = K 0 .nil (.cons 0 1 0 .nil) := by
  induction W with
  | leaf => rfl
  | node w d m l r il ir => exact il

theorem diffSub_cons (k id a b : ℕ) (d : Diff) (t : Tree) (K : Tree → Bool) :
    (Diff.cons k id a b d).sub W t K = cond (Nat.ble (Nat.succ k) 64)
      (cond (Nat.ble (Nat.succ id) 4096)
        (t.ins (k + 64 * W.code id) b a fun t => d.sub W t K) false) false := by
  rw [show (Diff.cons k id a b d).sub W t K = cond (Nat.ble (Nat.succ k) 64)
    (cond (Nat.ble (Nat.succ id) 4096) (W.get id fun w _ _ =>
      mwpForce (Nat.add k (Nat.mul 64 w)) fun key => t.ins key b a fun t => d.sub W t K) false)
        false from rfl, Table.get_eq]
  simp only [mwpForce_eq, natAdd_eq, natMul_eq]
  rfl

theorem diffSub_eval (j : ℕ) (d : Diff) (t : Tree) (K : Tree → Bool)
    (h : d.sub W t K = true) : d.small ∧ ∃ t', K t' = true ∧
      t'.eval (phi s Λ T j) = t.eval (phi s Λ T j) - d.eval (serV s Λ T W) j := by
  induction d generalizing t with
  | nil => exact ⟨trivial, t, h, by simp [Diff.eval]⟩
  | cons k id a b d ih =>
    rw [diffSub_cons] at h
    cases h1 : Nat.ble (Nat.succ k) 64 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : Nat.ble (Nat.succ id) 4096 with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        obtain ⟨t1, h3, e1⟩ := t.ins_eval (phi s Λ T j) _ _ _ _ h
        obtain ⟨h4, t', h5, e2⟩ := ih t1 h3
        refine ⟨⟨Nat.le_of_ble_eq_true h2, h4⟩, t', h5, ?_⟩
        rw [e2, e1, phi_mk j _ (Nat.le_of_ble_eq_true h1), Diff.eval, serV]
        by_cases hj : k = j
        · rw [ite_eq_left hj, ite_eq_left hj.symm]; ring
        · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj)]; ring

theorem atomWords_prod (f c : ℕ) (hc : c < 4096 ^ f) :
    atomsProd Λ (atomWords At f c) = digitProd (atomV Λ At) c := by
  have h0 : atomV Λ At 0 = 1 := by
    rw [atomV, atomWord, Table.get_zero]; simp [dec]
  induction f generalizing c with
  | zero => obtain rfl : c = 0 := by simpa using hc
            simp [atomWords, atomsProd]
  | succ f ih =>
    rw [atomWords]
    cases h : Nat.beq c 0 with
    | true => rw [Nat.eq_of_beq_eq_true h]; simp [atomsProd]
    | false =>
      rw [Bool.cond_false, atomsProd, insAtom_prod, ← atomsProd,
        ih _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hc)), digitProd_step h0 c]
      rfl

theorem toMw_nil (m : Sum) (h : m.small = true) :
    ser s Λ (m.toMw At) [] = m.eval (digitProd (atomV Λ At)) := by
  induction m with
  | nil => rfl
  | cons c a b m ih =>
    rw [Sum.small] at h
    cases h1 : Nat.ble (Nat.succ c) (4096 ^ 5) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [Sum.toMw, ser_cons, WordSeries.add_apply, ih h, Sum.eval, serTerm, const_mul_apply]
      simp only [List.tail_cons, List.headD_cons, List.map_nil, word_nil, one_nil, mul_one]
      rw [atomWords_prod 5 c (Nat.le_of_ble_eq_true h1), Int.subNatNat_eq_coe]
      simp

/-- A correct row. -/
theorem rowOk_eval (hT : T.ok = true) (hG : G.Good T) {w : ℕ} {d : Diff} {m : Sum}
    (h : rowOk T G W At w d m = true) :
    (∀ j, der j (serW s Λ T (dec 5 w)) = d.eval (serV s Λ T W) j) ∧ d.small ∧
      serW s Λ T (dec 5 w) [] = m.eval (digitProd (atomV Λ At)) := by
  rw [rowOk] at h
  cases h1 : Nat.beq w 0 with
  | true => rw [h1] at h; exact absurd h (by simp)
  | false =>
    cases h2 : Nat.beq (enc (dec 5 w)) w with
    | false => rw [h1, h2] at h; exact absurd h (by simp)
    | true =>
      cases h3 : m.small with
      | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
      | true =>
        cases h4 : MwordSum.equal (T.limit T.scales (dec 5 w)) (m.toMw At) with
        | false => rw [h1, h2, h3, h4] at h; exact absurd h (by simp)
        | true =>
          rw [h1, h2, h3, h4] at h
          have hw := Nat.eq_of_beq_eq_true h2
          have hlt := dec_lt 5 w
          have hlen := dec_length 5 w
          obtain ⟨a, v, hv⟩ : ∃ a v, dec 5 w = a :: v := by
            cases e : dec 5 w with
            | nil => rw [e, enc] at hw; rw [← hw] at h1; exact absurd h1 (by simp)
            | cons a v => exact ⟨a, v, rfl⟩
          have key (j : ℕ) : d.small ∧
              der j (serW s Λ T (dec 5 w)) = d.eval (serV s Λ T W) j := by
            have h' : delLoop G (enc (([] : List ℕ).reverse ++ dec 5 w)) 6
                (1024 ^ ([] : List ℕ).length) (raw none) .nil
                (fun t => d.sub W t fun t => (t.toSum .nil).isNil) = true := by
              rw [List.reverse_nil, List.nil_append, hw]; exact h
            obtain ⟨t1, h5, e1⟩ := delLoop_eval (s := s) (Λ := Λ) hG j 6 none [] (dec 5 w)
              (by simp) (by simp) hlt (by simpa using hlen.trans (by norm_num)) _ _ h'
            obtain ⟨h6, t2, h7, e2⟩ := diffSub_eval (s := s) (Λ := Λ) (T := T) j d t1 _ h5
            refine ⟨h6, ?_⟩
            have h8 := Tree.eval_of_isNil (phi s Λ T j) h7
            rw [e2, e1, Tree.eval, zero_add] at h8
            rw [← sub_eq_zero.1 h8, hv, serW_cons, der_add, der_ser_limit hT, zero_add]
          refine ⟨fun j => (key j).2, (key 0).1, ?_⟩
          rw [hv, serW_cons, WordSeries.add_apply, ser_deletions_nil, add_zero, ← hv,
            ser_eq_of_equal h4, toMw_nil m h3]

/-- All rows of a table have a property. -/
def Table.Rows (P : ℕ → Diff → Sum → Prop) : Table → Prop
  | .leaf => True
  | .node w d m l r => P w d m ∧ Table.Rows P l ∧ Table.Rows P r

theorem Table.rows_of_ok {X : Table} (h : Table.rowsOk T G W At X = true) :
    X.Rows fun w d m => rowOk T G W At w d m = true := by
  induction X with
  | leaf => trivial
  | node w d m l r il ir =>
    rw [Table.rowsOk] at h
    cases h1 : rowOk T G W At w d m with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : Table.rowsOk T G W At l with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true => rw [h1, h2] at h; exact ⟨h1, il h2, ir h⟩

theorem Table.Rows.imp {P Q : ℕ → Diff → Sum → Prop} {X : Table} (h : X.Rows P)
    (hPQ : ∀ w d m, P w d m → Q w d m) : X.Rows Q := by
  induction X with
  | leaf => trivial
  | node w d m l r il ir => exact ⟨hPQ _ _ _ h.1, il h.2.1, ir h.2.2⟩

theorem Table.Rows.get {P : ℕ → Diff → Sum → Prop} {X : Table} (h : X.Rows P)
    (h0 : P 0 .nil (.cons 0 1 0 .nil)) (id : ℕ) : X.get id P := by
  induction X generalizing id with
  | leaf => exact h0
  | node w d m l r il ir =>
    change cond (Nat.beq id 1) (P w d m) (cond (Nat.beq (id % 2) 0) (l.get (id / 2) P)
      (r.get (id / 2) P))
    cases Nat.beq id 1 with
    | true => exact h.1
    | false =>
      cases Nat.beq (id % 2) 0 with
      | true => exact il h.2.1 _
      | false => exact ir h.2.2 _

/-- **A checked table is correct.** -/
theorem Table.ok_of_rows (hT : T.ok = true) (hG : G.Good T)
    (h : W.Rows fun w d m => rowOk T G W At w d m = true) :
    W.Ok (serV s Λ T W) (atomV Λ At) where
  zero := by rw [serV, Table.code, Table.get_zero]; exact serW_nil
  atom := by rw [atomV, atomWord, Table.get_zero]; simp [dec]
  row id := by
    have h1 := h.imp fun w d m => rowOk_eval (s := s) (Λ := Λ) hT hG
    have h2 := h1.get ⟨fun j => by simp [dec, serW_nil, Diff.eval], trivial,
      by simp [dec, serW_nil, Sum.eval]⟩ id
    rw [Table.get_eq] at h2 ⊢
    exact h2

/-! ### Values -/

/-- Value of a target, if `Z` evaluates the words in raw letters. -/
noncomputable def Target.value (A : ℕ → ℝ) : (List ℕ → ℝ) → Target → ℝ
  | _, .nil => 0
  | Z, .node k m s n => m.eval (digitProd A) * Z [k] + Target.value A (fun v => Z (k :: v)) s +
      Target.value A Z n

/-- Value of a packed key, if `Z` evaluates the words in raw letters and `R` the moving words. -/
noncomputable def keyVal (Z : List ℕ → ℝ) (R : ℕ → ℝ) (key : ℕ) : ℝ :=
  Z (keyWord (key % 16777216)) * digitProd R (key / 16777216)

theorem Target.evals (A : ℕ → ℝ) (Z : List ℕ → ℝ) (F : Target) :
    Evals Z (F.eval A) (F.value A Z) := by
  induction F generalizing Z with
  | nil => exact .zero
  | node k m s n is ih =>
    refine .add (.pre k (.add ?_ (is _))) (ih Z)
    simpa [word_nil] using
      Evals.const_mul (m.eval (digitProd A)) (Evals.word (Y := fun u => Z (k :: u)) [])

theorem Sum.evals {Z : List ℕ → ℝ} (hZ : Mult Z) {V : ℕ → WordSeries} {R : ℕ → ℝ}
    (hR : ∀ id, Evals Z (V id) (R id)) (E : Sum) :
    Evals Z (E.eval (keySeries V)) (E.eval (keyVal Z R)) := by
  have hp (l : List ℕ) : Evals Z (l.map V).prod (l.map R).prod := by
    induction l with
    | nil => exact .one hZ
    | cons a l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
                     exact .mul hZ (hR a) ih
  induction E with
  | nil => exact .zero
  | cons key a b E ih =>
    refine .add ?_ ih
    have h1 : ((a : WordSeries) - b) = const ((a : ℝ) - b) := by
      have := const_intCast ((a : ℤ) - b)
      push_cast at this
      exact this.symm
    rw [h1]
    exact .const_mul _ (.mul hZ (.word _) (hp _))

/-- **Values from an identity of series.** `Y` evaluates the words in the current variable. -/
theorem value_of_eval {Y : List ℕ → ℝ} (hY : Mult Y) {E m : Sum} {F : Target}
    (h : E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At)) :
    E.eval (keyVal (fun v => Y (v.map Nat.pred))
        fun id => value s Λ Y (fibF T (dec 5 (W.code id)))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => Y (v.map Nat.pred) := by
  have hZ := mult_pred hY
  have h1 := Sum.evals hZ (V := serV s Λ T W) (fun id => ser_evals (Y := Y) _) E
  rw [h] at h1
  refine h1.unique (.add (Evals.const (Y := fun v => Y (v.map Nat.pred)) ?_ _) (F.evals _ _))
  simpa using hY.one

/-- **Soundness, in one statement.** -/
theorem value_of_check (hT : T.ok = true) (hG : G.Good T)
    (hW : W.Rows fun w d m => rowOk T G W At w d m = true) {Y : List ℕ → ℝ} (hY : Mult Y)
    {fuel : ℕ} {E m : Sum} {F : Target} (h : check W fuel E m F = true) :
    E.eval (keyVal (fun v => Y (v.map Nat.pred))
        fun id => value s Λ Y (fibF T (dec 5 (W.code id)))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => Y (v.map Nat.pred) :=
  value_of_eval hY (check_eval (Table.ok_of_rows hT hG hW) fuel h)

end Series

end QED.Polylog.MwordPacked

end
