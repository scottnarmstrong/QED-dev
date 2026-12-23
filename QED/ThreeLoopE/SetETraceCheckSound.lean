/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckClifford
public import QED.ThreeLoopE.SetETraceCheckPoint

/-!
# Soundness of the comparison at one point

The evaluation functions are parametric in the operations: they preserve every relation that the
operations preserve (`Kin.trace_rel`, `polV_rel`). Applied to integer polynomials, once with a ring
homomorphism and once with the norm bounds, this shows that `checkT` proves the identity of a trace
with the claimed polynomial at every point of a commutative ring (`checkT_sound`).
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Algebra.IBPCert.Sector

/-- The operations preserve the relation. -/
structure OpsRel {α β : Type} (o : Ops α) (o' : Ops β) (R : α → β → Prop) : Prop where
  add : ∀ {a b a' b'}, R a a' → R b b' → R (o.add a b) (o'.add a' b')
  neg : ∀ {a a'}, R a a' → R (o.neg a) (o'.neg a')
  mul : ∀ {a b a' b'}, R a a' → R b b' → R (o.mul a b) (o'.mul a' b')
  ofInt : ∀ c, R (o.ofInt c) (o'.ofInt c)

/-- The coefficients are related. -/
inductive St.Rel {α β : Type} (R : α → β → Prop) : St α → St β → Prop
  | z : St.Rel R .z .z
  | lf {a b} : R a b → St.Rel R (.lf a) (.lf b)
  | nd {A B C D} : St.Rel R A C → St.Rel R B D → St.Rel R (.nd A B) (.nd C D)

variable {α β : Type} {o : Ops α} {o' : Ops β} {R : α → β → Prop}

theorem ndS_rel {A B : St α} {C D : St β} (h : St.Rel R A C) (h' : St.Rel R B D) :
    St.Rel R (ndS A B) (ndS C D) := by
  cases h with
  | z =>
    cases h' with
    | z => exact .z
    | lf h => exact .nd .z (.lf h)
    | nd h1 h2 => exact .nd .z (.nd h1 h2)
  | lf h => exact .nd (.lf h) h'
  | nd h1 h2 => exact .nd (.nd h1 h2) h'

theorem addS_rel (ho : OpsRel o o' R) {x : St α} {x' : St β} (h : St.Rel R x x') :
    ∀ {y : St α} {y' : St β}, St.Rel R y y' → St.Rel R (addS o x y) (addS o' x' y') := by
  induction h with
  | z => intro y y' hy; exact hy
  | lf ha =>
    intro y y' hy
    induction hy with
    | z => exact .lf ha
    | lf hb => exact .lf (ho.add ha hb)
    | nd _ hB ihA _ => exact .nd ihA hB
  | nd hA hB ihA ihB =>
    intro y y' hy
    cases hy with
    | z => exact .nd hA hB
    | lf hb => exact .nd (ihA (.lf hb)) hB
    | nd hC hD => exact .nd (ihA hC) (ihB hD)

theorem mapS_rel {f : α → α} {f' : β → β} (hf : ∀ {a b}, R a b → R (f a) (f' b)) {x : St α}
    {x' : St β} (h : St.Rel R x x') : St.Rel R (mapS f x) (mapS f' x') := by
  induction h with
  | z => exact .z
  | lf h => exact .lf (hf h)
  | nd _ _ ihA ihB => exact .nd ihA ihB

theorem sclS_rel (ho : OpsRel o o' R) (c : ℤ) {x : St α} {x' : St β} (h : St.Rel R x x') :
    St.Rel R (sclS o c x) (sclS o' c x') := by
  unfold sclS
  cases izero c
  · cases izero (Int.sub c 1)
    · cases izero (Int.add c 1)
      · exact mapS_rel (fun h => ho.mul (ho.ofInt c) h) h
      · exact mapS_rel ho.neg h
    · exact h
  · exact .z

/-- Two table rows with the same integers and related second entries. -/
@[expose] def RowRel (R : α → β → Prop) : List (ℤ × α) → List (ℤ × β) → Prop :=
  List.Forall₂ fun e e' => e.1 = e'.1 ∧ R e.2 e'.2

theorem mulV_rel (ho : OpsRel o o' R) {cs : List (ℤ × α)} {cs' : List (ℤ × β)}
    (h : RowRel R cs cs') : ∀ {x : St α} {x' : St β}, St.Rel R x x' →
      St.Rel R (mulV o cs x) (mulV o' cs' x') := by
  induction h with
  | nil => intro x x' _; exact .z
  | @cons e e' cs cs' he _ ih =>
    obtain ⟨c, g⟩ := e
    obtain ⟨c', g'⟩ := e'
    obtain ⟨hc, hg⟩ := he
    simp only at hc hg
    subst hc
    intro x x' hx
    cases hx with
    | z => exact .z
    | lf ha => exact ndS_rel (ih (.lf ha)) (sclS_rel ho c (.lf ha))
    | nd hA hB =>
      exact ndS_rel (addS_rel ho (ih hA) (mapS_rel (fun hb => ho.neg (ho.mul hg hb)) hB))
        (addS_rel ho (sclS_rel ho c hA) (mapS_rel ho.neg (ih hB)))

theorem rGetL_rel {S : α → β → Prop} {t : List (List α)} {t' : List (List β)}
    (h : List.Forall₂ (List.Forall₂ S) t t') : ∀ n, List.Forall₂ S (rGetL t n) (rGetL t' n) := by
  induction h with
  | nil => intro n; exact .nil
  | cons h _ ih =>
    intro n
    cases n with
    | zero => exact h
    | succ n => exact ih n

theorem evT_rel (ho : OpsRel o o' R) {tab : List (List (ℤ × α))} {tab' : List (List (ℤ × β))}
    (h : List.Forall₂ (RowRel R) tab tab') (t : Trie) :
    St.Rel R (evT o tab t) (evT o' tab' t) := by
  induction t with
  | nil => exact .z
  | cst c r ih => exact addS_rel ho (.lf (ho.ofInt c)) ih
  | br l ch s ihc ihs =>
    refine addS_rel ho ?_ ihs
    unfold act
    cases Nat.blt l 10
    · exact addS_rel ho ihc (mapS_rel ho.neg (mulV_rel ho (rGetL_rel h _) ihc))
    · exact mulV_rel ho (rGetL_rel h _) ihc

theorem trS_rel (ho : OpsRel o o' R) {f : List ℕ → α} {f' : List ℕ → β}
    (hf : ∀ l, R (f l) (f' l)) {x : St α} {x' : St β} (h : St.Rel R x x') :
    ∀ n l, R (trS o f x n l) (trS o' f' x' n l) := by
  induction h with
  | z => intro n l; exact ho.ofInt 0
  | lf h => intro n l; exact ho.mul h (hf l)
  | nd _ _ ihA ihB => intro n l; exact ho.add (ihA _ _) (ihB _ _)

theorem tw_rel (ho : OpsRel o o' R) {g : ℕ → ℕ → α} {g' : ℕ → ℕ → β}
    (hg : ∀ a b, R (g a b) (g' a b)) (l : List ℕ) : R (tw o g l) (tw o' g' l) := by
  match l with
  | [] => exact ho.ofInt 4
  | [_] => exact ho.ofInt 0
  | [b, a] => exact ho.mul (ho.ofInt _) (hg a b)
  | [_, _, _] => exact ho.ofInt 0
  | [d, c, b, a] =>
    exact ho.add (ho.add (ho.mul (hg a b) (hg c d)) (ho.neg (ho.mul (hg a c) (hg b d))))
      (ho.mul (hg a d) (hg b c))
  | _ :: _ :: _ :: _ :: _ :: _ => exact ho.ofInt 0

theorem lin_cons_cons (o : Ops α) (x : α) (X : List α) (c d : ℤ) (r : List ℤ) :
    lin o (x :: X) (c :: d :: r) =
      bif izero d then lin o X (c :: r) else o.add (o.mul (o.ofInt d) x) (lin o X (c :: r)) := rfl

theorem lin_rel (ho : OpsRel o o' R) {X : List α} {X' : List β} (h : List.Forall₂ R X X')
    (r : List ℤ) : R (lin o X r) (lin o' X' r) := by
  cases r with
  | nil => exact ho.ofInt 0
  | cons c r =>
    induction r generalizing X X' with
    | nil => exact ho.ofInt c
    | cons d r ih =>
      cases h with
      | nil => exact ho.ofInt c
      | cons hx h =>
        rw [lin_cons_cons, lin_cons_cons]
        cases izero d
        · exact ho.add (ho.mul (ho.ofInt d) hx) (ih h)
        · exact ih h

/-- The trace functional is parametric. -/
theorem Kin.trace_rel (ho : OpsRel o o' R) (K : Kin) {X : List α} {X' : List β}
    (h : List.Forall₂ R X X') (t : Trie) : R (K.trace o X t) (K.trace o' X' t) := by
  refine trS_rel ho (tw_rel ho fun a b => lin_rel ho h _) (evT_rel ho ?_ t) 0 []
  unfold Kin.tab
  generalize K.mom = m
  induction m with
  | nil => exact .nil
  | cons c m ih =>
    refine .cons ?_ ih
    beta_reduce
    generalize gamRow c K.gram = l
    induction l with
    | nil => exact .nil
    | cons e l ih => exact .cons ⟨rfl, lin_rel ho h _⟩ ih

theorem getDA_rel {d : α} {d' : β} (hd : R d d') {X : List α} {X' : List β}
    (h : List.Forall₂ R X X') : ∀ n, R (getDA d X n) (getDA d' X' n) := by
  induction h with
  | nil => intro n; exact hd
  | cons h _ ih =>
    intro n
    cases n with
    | zero => exact h
    | succ n => exact ih n

/-- The polynomial evaluation is parametric. -/
theorem polV_rel (ho : OpsRel o o' R) {X : List α} {X' : List β} (h : List.Forall₂ R X X')
    (Q : List (List ℕ × ℤ)) : R (polV o X Q) (polV o' X' Q) := by
  have hm : ∀ m, R (monV o X m) (monV o' X' m) := by
    intro m
    induction m with
    | nil => exact ho.ofInt 1
    | cons i m ih => exact ho.mul (getDA_rel (ho.ofInt 0) h i) ih
  induction Q with
  | nil => exact ho.ofInt 0
  | cons q Q ih => exact ho.add (ho.mul (ho.ofInt q.2) (hm q.1)) ih

/-! ### The two applications -/

/-- The nine entries of a function. -/
@[expose] def list9 {γ : Type} (X : Fin 9 → γ) : List γ :=
  [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8]

theorem list9_rel {X : Fin 9 → α} {X' : Fin 9 → β} (h : ∀ i, R (X i) (X' i)) :
    List.Forall₂ R (list9 X) (list9 X') := by
  simp [list9, h]

theorem hom_rel {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    OpsRel (ringOps A) (ringOps B) fun a b => φ a = b where
  add h h' := by simp [ringOps, ← h, ← h']
  neg h := by simp [ringOps, ← h]
  mul h h' := by simp [ringOps, ← h, ← h']
  ofInt c := by simp [ringOps]

theorem nrm_rel (w : ℕ) : OpsRel (ringOps Pol) absOps fun p n => nrm w p ≤ n where
  add h h' := (nrm_add w _ _).trans (Nat.add_le_add h h')
  neg h := (nrm_neg w _).le.trans h
  mul h h' := (nrm_mul w _ _).trans (Nat.mul_le_mul h h')
  ofInt c := by
    change nrm w ((c : ℤ) : Pol) ≤ c.natAbs
    simpa using nrm_C w c

theorem intOps_eq : intOps = ringOps ℤ := rfl

theorem pt_eq : pt = list9 fun i : Fin 9 => ((2 : ℤ) ^ ptBits) ^ expo i := by
  have h : ∀ a, Int.ofNat (Nat.pow 2 (Nat.mul ptBits a)) = ((2 : ℤ) ^ ptBits) ^ a := by
    intro a
    rw [← pow_mul]
    exact Int.natCast_pow 2 (ptBits * a)
  have h' : pt = ptExps.map fun a => ((2 : ℤ) ^ ptBits) ^ a :=
    List.map_congr_left fun a _ => h a
  rw [h']
  rfl

/-- **Soundness of the comparison.** -/
theorem checkT_sound (K : Kin) (t : Trie) (Q : List (List ℕ × ℤ)) (h : checkT K t Q = true) :
    t.closed = true ∧ ∀ {A : Type} [CommRing A] (D : Fin 9 → A),
      K.trace (ringOps A) (list9 D) t = polV (ringOps A) (list9 D) Q := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, h0⟩, h1⟩, h2⟩ := h
  refine ⟨hc, fun {A} _ D => ?_⟩
  let XP : Fin 9 → Pol := MvPolynomial.X
  let p : Pol := K.trace (ringOps Pol) (list9 XP) t - polV (ringOps Pol) (list9 XP) Q
  have hom : ∀ {B : Type} [CommRing B] (φ : Pol →+* B), φ p =
      K.trace (ringOps B) (list9 fun i => φ (XP i)) t -
        polV (ringOps B) (list9 fun i => φ (XP i)) Q := by
    intro B _ φ
    have hX := list9_rel (R := fun a b => φ a = b) (X := XP) fun i => rfl
    rw [map_sub, Kin.trace_rel (hom_rel φ) K hX t, polV_rel (hom_rel φ) hX Q]
  have hn : ∀ w, nrm w p ≤ K.trace absOps (constPt w) t + polV absOps (constPt w) Q := by
    intro w
    have hX : List.Forall₂ (fun (p : Pol) n => nrm w p ≤ n) (list9 XP) (constPt w) :=
      list9_rel (X' := fun _ => w) fun i => nrm_X w i
    have := Kin.trace_rel (nrm_rel w) K hX t
    have := polV_rel (nrm_rel w) hX Q
    change nrm w (_ - _) ≤ _
    rw [sub_eq_add_neg]
    refine (nrm_add _ _ _).trans ?_
    rw [nrm_neg]
    omega
  have hp : p = 0 := by
    refine eq_zero_of_eval (b := ptBits) (w := wt) (by decide) ?_ ?_ ?_
    · exact lt_of_le_of_lt (hn 1) (blt_iff.1 h1)
    · exact lt_of_le_of_lt (hn wt) (blt_iff.1 h2)
    · have h3 := eq_zero_of_izero h0
      rw [intOps_eq, pt_eq] at h3
      refine (hom (MvPolynomial.eval fun i : Fin 9 => ((2 : ℤ) ^ ptBits) ^ expo i)).trans ?_
      simp only [XP, MvPolynomial.eval_X]
      exact h3
  have h4 := hom (MvPolynomial.eval₂Hom (Int.castRingHom A) D)
  rw [hp, map_zero] at h4
  simpa [XP] using (sub_eq_zero.1 h4.symm)

end QED.ThreeLoopE.SetETrace.Check
