/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertCoef
public import QED.Polylog.MovingWordPackedNodes
public import QED.ThreeLoopE.SetEI1TabWB2Def
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the constants of the second step to the constants of `WB2`

The second step of the check by derivatives gives sums of products of words at infinity in constant
letters, times a word in `s` and a word in `g`. Here all these terms are collected in one search
tree, together with the terms of lists of `I1TabTerm` with the opposite sign.

A key is `k + 64 * (v + 2 ^ 24 * w)`: `k` is the number of a monomial `hplCertMono`, `v` and `w` are
the words in base `64`, first letter lowest. The products of words at infinity are looked up in a
list `C` of integer combinations of the monomials, with one common factor `D`.

* `addUnit_eval`: the terms of one identity.
* `addTab_eval`: the terms of a list of `I1TabTerm`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.WB2Conv

/-! ### Computation -/

/-- The list of the values: product of atoms, combination of monomials. -/
abbrev Consts := List (ℕ × Sum)

/-- Insert `a - b` times a combination of monomials, in front of the words `q`. -/
noncomputable def addVec (q a b : ℕ) (V : Sum) : Tree → (Tree → Bool) → Bool :=
  MwordPacked.Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun k p n _ ih t K => cond (Nat.blt k 64)
      (mwpForce (Nat.add k (Nat.mul 64 q)) fun key =>
        mwpForce (Nat.add (Nat.mul a p) (Nat.mul b n)) fun a' =>
        mwpForce (Nat.add (Nat.mul a n) (Nat.mul b p)) fun b' =>
        t.ins key a' b' fun t => ih t K) false) V

/-- Look up a product of atoms; the check fails if it is not in the list. -/
noncomputable def find (p : ℕ) (C : Consts) (K : Sum → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun c _ ih => cond (Nat.beq c.1 p) (K c.2) ih) C

/-- Insert `x - y` times a sum of products of atoms, in front of the words `q`. -/
noncomputable def addSum (C : Consts) (x y q : ℕ) (m : Sum) : Tree → (Tree → Bool) → Bool :=
  MwordPacked.Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun p a b _ ih t K => find p C fun V =>
      mwpForce (Nat.add (Nat.mul x a) (Nat.mul y b)) fun a' =>
      mwpForce (Nat.add (Nat.mul x b) (Nat.mul y a)) fun b' => addVec q a' b' V t fun t => ih t K) m

/-- Insert `x - y` times a target in the second word; `v` is the first word, `w` the second word so
far, `d` the place value of its next letter. -/
noncomputable def addTarget (C : Consts) (x y v : ℕ) (F : Target) :
    ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  Target.rec (motive := fun _ => ℕ → ℕ → Tree → (Tree → Bool) → Bool) (fun _ _ t K => K t)
    (fun k m _ _ is ix w d t K => cond (Nat.blt 0 k) (cond (Nat.blt k 64)
      (mwpForce (Nat.add w (Nat.mul d k)) fun w' => mwpForce (Nat.mul d 64) fun d' =>
        mwpForce (Nat.add v (Nat.mul 16777216 w')) fun q =>
        addSum C x y q m t fun t => is w' d' t fun t => ix w d t K) false) false) F

/-- Insert `x - y` times the results of the second step; `v` is the first word so far, `d` the place
value of its next letter. -/
noncomputable def addNodes (C : Consts) (x y : ℕ) (F : Target) :
    Nodes → ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  Target.rec (motive := fun _ => Nodes → ℕ → ℕ → Tree → (Tree → Bool) → Bool)
    (fun _ _ _ t K => K t)
    (fun k _ _ _ is ix N => Nodes.rec (motive := fun _ => ℕ → ℕ → Tree → (Tree → Bool) → Bool)
      (fun _ _ t K => K t)
      (fun m' F' f' n' _ _ v d t K => cond (Nat.blt 0 k) (cond (Nat.blt k 64)
        (mwpForce (Nat.add v (Nat.mul d k)) fun v' => mwpForce (Nat.mul d 64) fun d' =>
          cond (Nat.blt v' 16777216)
            (addSum C x y v' m' t fun t => addTarget C x y v' F' 0 1 t fun t =>
              is f' v' d' t fun t => ix n' v d t K) false) false) false) N) F

/-- Insert `x - y` times the value of one identity. -/
noncomputable def addUnit (C : Consts) (x y : ℕ) (n₀ : Sum) (N₀ F : Target) (N : Nodes) (t : Tree)
    (K : Tree → Bool) : Bool :=
  addSum C x y 0 n₀ t fun t => addTarget C x y 0 N₀ 0 1 t fun t => addNodes C x y F N 0 1 t K

/-- A word in base `64` in the numbering `ρ`. -/
noncomputable def packWord (ρ : ℕ → ℕ) (w : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (ρ a) (Nat.mul 64 ih)) w

/-- The monomial of a constant of `WB2`. -/
def constMono (c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun c _ => Nat.rec (motive := fun _ => ℕ) 3
    (fun c _ => Nat.rec (motive := fun _ => ℕ) 5 (fun _ _ => 9) c) c) c

/-- The denominator of a constant of `WB2`. -/
def constDen (c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun c _ => Nat.rec (motive := fun _ => ℕ) 6
    (fun c _ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 36) c) c) c

/-- Insert `x - y` times a list of terms. The words have letters `ρ`, `σ`. -/
noncomputable def addTab (ρ σ : ℕ → ℕ) (x y : ℕ) (L : List I1TabTerm) :
    Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun c _ ih t K => mwpForce (Nat.mul c.2.1 (constDen c.2.2.1)) fun e =>
      mwpForce (Nat.div x e) fun x' => mwpForce (Nat.div y e) fun y' =>
      cond (Nat.beq (Nat.mul x' e) x) (cond (Nat.beq (Nat.mul y' e) y)
        (cond (Nat.beq e 0) false (mwpForce (packWord ρ c.2.2.2.1) fun v =>
          cond (Nat.blt v 16777216)
          (mwpForce (packWord σ c.2.2.2.2) fun w =>
            mwpForce (Nat.add (constMono c.2.2.1)
              (Nat.mul 64 (Nat.add v (Nat.mul 16777216 w)))) fun key =>
            Int.rec (motive := fun _ => Bool)
              (fun n => mwpForce (Nat.mul n x') fun a => mwpForce (Nat.mul n y') fun b =>
                t.ins key a b fun t => ih t K)
              (fun n => mwpForce (Nat.mul (Nat.succ n) y') fun a =>
                mwpForce (Nat.mul (Nat.succ n) x') fun b =>
                t.ins key a b fun t => ih t K) c.1) false)) false) false) L

/-- The tree has only zero coefficients. -/
noncomputable def isZero (t : Tree) : Bool := (t.toSum .nil).isNil

/-! ### Evaluation -/

/-- The word with the number `n` in base `64`. -/
def unpack (n : ℕ) : List ℕ := Nat.digits 64 n

/-- The value of a key. -/
noncomputable def val (Y Z : List ℕ → ℝ) (key : ℕ) : ℝ :=
  hplCertMono (key % 64) * (Y (unpack (key / 64 % 16777216)) * Z (unpack (key / 64 / 16777216)))

/-- The value of a combination of monomials. -/
noncomputable def vecVal (V : Sum) : ℝ := V.eval hplCertMono

/-- The letters of a word fit in base `64`. -/
def Fits (u : List ℕ) : Prop := ∀ a ∈ u, 0 < a ∧ a < 64

theorem unpack_ofDigits {u : List ℕ} (h : Fits u) : unpack (Nat.ofDigits 64 u) = u :=
  Nat.digits_ofDigits 64 (by norm_num) u (fun a ha => (h a ha).2) fun hu =>
    (h _ (List.getLast_mem hu)).1.ne'

theorem Fits.snoc {u : List ℕ} (h : Fits u) {k : ℕ} (h0 : 0 < k) (h1 : k < 64) :
    Fits (u ++ [k]) := fun a ha => by
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.1 ha]; exact ⟨h0, h1⟩

theorem ofDigits_snoc (u : List ℕ) (k : ℕ) :
    Nat.ofDigits 64 (u ++ [k]) = Nat.ofDigits 64 u + 64 ^ u.length * k := by
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton]

variable {Y Z : List ℕ → ℝ}

theorem val_key {k q : ℕ} (h : k < 64) : val Y Z (k + 64 * q) =
    hplCertMono k * (Y (unpack (q % 16777216)) * Z (unpack (q / 16777216))) := by
  rw [val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h, zero_add]

/-- The value of the two words in a number. -/
noncomputable def words (Y Z : List ℕ → ℝ) (q : ℕ) : ℝ :=
  Y (unpack (q % 16777216)) * Z (unpack (q / 16777216))

theorem words_eq {u w : List ℕ} (hu : Fits u) (hw : Fits w) (h : Nat.ofDigits 64 u < 16777216) :
    words Y Z (Nat.ofDigits 64 u + 16777216 * Nat.ofDigits 64 w) = Y u * Z w := by
  rw [words, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h, zero_add, unpack_ofDigits hu,
    unpack_ofDigits hw]

theorem of_cond {b c : Bool} (h : cond b c false = true) : b = true ∧ c = true := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h (by simp)

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem addVec_eval (q a b : ℕ) (V : Sum) (t : Tree) (K : Tree → Bool)
    (h : addVec q a b V t K = true) : ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((a : ℝ) - b) * vecVal V * words Y Z q := by
  induction V generalizing t with
  | nil => exact ⟨t, h, by simp [vecVal, Sum.eval]⟩
  | cons k p n V ih =>
    obtain ⟨hk, h⟩ := of_cond h
    simp only [mwpForce_eq] at h
    obtain ⟨t1, h1, e1⟩ := Tree.ins_eval (val Y Z) _ _ _ t _ h
    obtain ⟨t2, h2, e2⟩ := ih _ h1
    refine ⟨t2, h2, ?_⟩
    have e : val Y Z (Nat.add k (Nat.mul 64 q)) =
        hplCertMono k * (Y (unpack (q % 16777216)) * Z (unpack (q / 16777216))) :=
      val_key (lt_of_blt hk)
    rw [e2, e1, e]
    simp only [vecVal, Sum.eval, words, natAdd_eq, natMul_eq]
    push_cast
    ring

/-- The list has the values of the products of atoms, times `D`. -/
def Consts.Ok (A : ℕ → ℝ) (D : ℝ) (C : Consts) : Prop :=
  ∀ c ∈ C, vecVal c.2 = D * digitProd A c.1

variable {A : ℕ → ℝ} {D : ℝ} {C : Consts}

theorem find_eval (hC : C.Ok A D) {p : ℕ} {K : Sum → Bool} (h : find p C K = true) :
    ∃ V, K V = true ∧ vecVal V = D * digitProd A p := by
  induction C with
  | nil => exact absurd h (by simp [find])
  | cons c C ih =>
    change cond (Nat.beq c.1 p) (K c.2) (find p C K) = true at h
    cases h1 : Nat.beq c.1 p with
    | true =>
      rw [h1] at h
      exact ⟨c.2, h, Nat.eq_of_beq_eq_true h1 ▸ hC c List.mem_cons_self⟩
    | false =>
      rw [h1] at h
      exact ih (fun c hc => hC c (List.mem_cons_of_mem _ hc)) h

theorem addSum_eval (hC : C.Ok A D) (x y q : ℕ) (m : Sum) (t : Tree) (K : Tree → Bool)
    (h : addSum C x y q m t K = true) : ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((x : ℝ) - y) * D * (m.eval (digitProd A) * words Y Z q) := by
  induction m generalizing t with
  | nil => exact ⟨t, h, by simp [Sum.eval]⟩
  | cons p a b m ih =>
    have h : find p C (fun V =>
        mwpForce (Nat.add (Nat.mul x a) (Nat.mul y b)) fun a' =>
        mwpForce (Nat.add (Nat.mul x b) (Nat.mul y a)) fun b' =>
        addVec q a' b' V t fun t => addSum C x y q m t K) = true := h
    obtain ⟨V, h1, e1⟩ := find_eval hC h
    simp only [mwpForce_eq] at h1
    obtain ⟨t1, h2, e2⟩ := addVec_eval (Y := Y) (Z := Z) _ _ _ _ _ _ h1
    obtain ⟨t2, h3, e3⟩ := ih _ h2
    refine ⟨t2, h3, ?_⟩
    rw [e3, e2, e1, Sum.eval]
    simp only [natMul_eq, natAdd_eq]
    push_cast
    ring

theorem addTarget_eval (hC : C.Ok A D) (x y : ℕ) {u : List ℕ} (hu : Fits u)
    (hv : Nat.ofDigits 64 u < 16777216) (F : Target) (w : List ℕ) (hw : Fits w) (t : Tree)
    (K : Tree → Bool)
    (h : addTarget C x y (Nat.ofDigits 64 u) F (Nat.ofDigits 64 w) (64 ^ w.length) t K = true) :
    ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((x : ℝ) - y) * D * (F.value A (fun v => Z (w ++ v)) * Y u) := by
  induction F generalizing w t K with
  | nil => exact ⟨t, h, by simp [Target.value]⟩
  | node k m s n is ix =>
    obtain ⟨h0, h⟩ := of_cond h
    obtain ⟨h1, h⟩ := of_cond h
    have hk := hw.snoc (lt_of_blt h0) (lt_of_blt h1)
    simp only [mwpForce_eq] at h
    have e : Nat.add (Nat.ofDigits 64 w) (Nat.mul (64 ^ w.length) k) =
        Nat.ofDigits 64 (w ++ [k]) := (ofDigits_snoc w k).symm
    have e' : Nat.mul (64 ^ w.length) 64 = 64 ^ (w ++ [k]).length := by
      rw [List.length_append, List.length_singleton, pow_succ]; rfl
    rw [e, e'] at h
    obtain ⟨t1, h2, e2⟩ := addSum_eval (Y := Y) (Z := Z) hC _ _ _ _ _ _ h
    obtain ⟨t2, h3, e3⟩ := is _ hk _ _ h2
    obtain ⟨t3, h4, e4⟩ := ix _ hw _ _ h3
    refine ⟨t3, h4, ?_⟩
    rw [e4, e3, e2, natAdd_eq, natMul_eq, words_eq hu hk hv, Target.value]
    simp only [List.append_assoc, List.singleton_append]
    ring

theorem addNodes_eval (hC : C.Ok A D) (x y : ℕ) (hZ : Z [] = 1) (F : Target) (N : Nodes)
    (u : List ℕ) (hu : Fits u) (t : Tree) (K : Tree → Bool)
    (h : addNodes C x y F N (Nat.ofDigits 64 u) (64 ^ u.length) t K = true) :
    ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((x : ℝ) - y) * D * Nodes.value A Z F N (fun v => Y (u ++ v)) := by
  induction F generalizing N u t K with
  | nil => exact ⟨t, h, by simp [Nodes.value]⟩
  | node k m f n is ix =>
    cases N with
    | nil => exact ⟨t, h, by simp [Nodes.value]⟩
    | node m' F' f' n' =>
      obtain ⟨h0, h⟩ := of_cond h
      obtain ⟨h1, h⟩ := of_cond h
      have hk := hu.snoc (lt_of_blt h0) (lt_of_blt h1)
      simp only [mwpForce_eq] at h
      have e : Nat.add (Nat.ofDigits 64 u) (Nat.mul (64 ^ u.length) k) =
          Nat.ofDigits 64 (u ++ [k]) := (ofDigits_snoc u k).symm
      have e' : Nat.mul (64 ^ u.length) 64 = 64 ^ (u ++ [k]).length := by
        rw [List.length_append, List.length_singleton, pow_succ]; rfl
      rw [e, e'] at h
      obtain ⟨hv, h⟩ := of_cond h
      have hv := lt_of_blt hv
      obtain ⟨t1, h2, e2⟩ := addSum_eval (Y := Y) (Z := Z) hC _ _ _ _ _ _ h
      obtain ⟨t2, h3, e3⟩ := addTarget_eval (Y := Y) (Z := Z) hC x y hk hv F' [] (by simp [Fits])
        _ _ h2
      obtain ⟨t3, h4, e4⟩ := is _ _ hk _ _ h3
      obtain ⟨t4, h5, e5⟩ := ix _ _ hu _ _ h4
      have e6 : words Y Z (Nat.ofDigits 64 (u ++ [k])) = Y (u ++ [k]) := by
        have := words_eq (Y := Y) (Z := Z) hk (w := []) (by simp [Fits]) hv
        simpa [hZ] using this
      refine ⟨t4, h5, ?_⟩
      rw [e5, e4, e3, e2, e6, Nodes.value]
      simp only [List.append_assoc, List.singleton_append, List.nil_append]
      ring

/-- The value of one identity after the second step. -/
noncomputable def unitVal (A : ℕ → ℝ) (Y Z : List ℕ → ℝ) (n₀ : Sum) (N₀ F : Target)
    (N : Nodes) : ℝ :=
  n₀.eval (digitProd A) + N₀.value A Z + Nodes.value A Z F N Y

/-- The value of an identity after the first step is `unitVal`, from the two checks of the second
step. -/
theorem unitVal_eq {R : ℕ → ℝ} {W : Table} {fuel : ℕ} {m n₀ : Sum} {N₀ F : Target} {N : Nodes}
    (hZ : Z [] = 1) (h : ∀ {E m : Sum} {F : Target}, check W fuel E m F = true →
      E.eval (keyVal Z R) = m.eval (digitProd A) + F.value A Z)
    (h₀ : check W fuel m.shift n₀ N₀ = true) (hN : Nodes.Ok R A Z F N) :
    m.eval (digitProd R) + F.value R Y = unitVal A Y Z n₀ N₀ F N := by
  rw [← Sum.eval_shift hZ m, h h₀, hN.value, unitVal]

theorem addUnit_eval (hC : C.Ok A D) (x y : ℕ) (hY : Y [] = 1) (hZ : Z [] = 1) {n₀ : Sum}
    {N₀ F : Target} {N : Nodes} (t : Tree) (K : Tree → Bool)
    (h : addUnit C x y n₀ N₀ F N t K = true) : ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((x : ℝ) - y) * D * unitVal A Y Z n₀ N₀ F N := by
  have h0 : Fits [] := by simp [Fits]
  obtain ⟨t1, h1, e1⟩ := addSum_eval (Y := Y) (Z := Z) hC _ _ _ _ _ _ h
  obtain ⟨t2, h2, e2⟩ := addTarget_eval (Y := Y) (Z := Z) hC x y h0 (by simp) N₀ [] h0 _ _ h1
  obtain ⟨t3, h3, e3⟩ := addNodes_eval (Y := Y) hC x y hZ F N [] h0 _ _ h2
  refine ⟨t3, h3, ?_⟩
  have e4 : words Y Z 0 = 1 := by simp [words, unpack, hY, hZ]
  rw [e3, e2, e1, e4, unitVal, hY]
  simp only [List.nil_append]
  ring

theorem packWord_eq (ρ : ℕ → ℕ) (w : List ℕ) :
    packWord ρ w = Nat.ofDigits 64 (w.map ρ) := by
  induction w with
  | nil => simp [packWord]
  | cons a w ih =>
    change ρ a + 64 * packWord ρ w = _
    rw [ih, List.map_cons, Nat.ofDigits_cons]

theorem const_eq (c : ℕ) : i1WB2Const c * constDen c = hplCertMono (constMono c) := by
  match c with
  | 0 =>
    change (1 : ℝ) * ((1 : ℕ) : ℝ) = hplCertMono 1
    simp
  | 1 =>
    change π ^ 2 / 6 * ((6 : ℕ) : ℝ) = hplCertMono 3
    rw [hplCertMono_3]
    push_cast
    ring
  | 2 =>
    change zeta3 * ((1 : ℕ) : ℝ) = hplCertMono 5
    rw [hplCertMono_5]
    simp
  | n + 3 =>
    change (π ^ 2 / 6) ^ 2 * ((36 : ℕ) : ℝ) = hplCertMono 9
    rw [hplCertMono_9]
    push_cast
    ring

theorem constMono_lt (c : ℕ) : constMono c < 64 := by
  match c with
  | 0 | 1 | 2 | n + 3 => exact lt_of_blt rfl

/-- **The terms of a list.** -/
theorem addTab_eval {ρ σ : ℕ → ℕ} {S G : ℕ → ℝ} {s g : ℝ} (hρ : ∀ a, 0 < ρ a ∧ ρ a < 64)
    (hσ : ∀ a, 0 < σ a ∧ σ a < 64) (hY : ∀ w : List ℕ, Y (w.map ρ) = mword (w.map S) s)
    (hZ : ∀ w : List ℕ, Z (w.map σ) = mword (w.map G) g) (x y : ℕ) (L : List I1TabTerm) (t : Tree)
    (K : Tree → Bool) (h : addTab ρ σ x y L t K = true) :
    ∃ t', K t' = true ∧ t'.eval (val Y Z) =
      t.eval (val Y Z) + ((x : ℝ) - y) * i1TabSum S G L s g := by
  have fits {τ : ℕ → ℕ} (hτ : ∀ a, 0 < τ a ∧ τ a < 64) (w : List ℕ) : Fits (w.map τ) :=
    List.forall_mem_map.2 fun a _ => hτ a
  induction L generalizing t with
  | nil => exact ⟨t, h, by simp [i1TabSum]⟩
  | cons c L ih =>
    change mwpForce _ _ = true at h
    simp only [mwpForce_eq] at h
    set e := Nat.mul c.2.1 (constDen c.2.2.1) with he
    obtain ⟨hx, h⟩ := of_cond h
    obtain ⟨hy, h⟩ := of_cond h
    cases h0 : Nat.beq e 0 with
    | true => rw [h0] at h; exact absurd h (by simp)
    | false =>
    rw [h0, Bool.cond_false] at h
    obtain ⟨hv, h⟩ := of_cond h
    have hv := lt_of_blt hv
    rw [packWord_eq] at hv
    have h0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_beq_eq_false h0)
    have hx : ((Nat.div x e : ℕ) : ℝ) * e = x := by exact_mod_cast Nat.eq_of_beq_eq_true hx
    have hy : ((Nat.div y e : ℕ) : ℝ) * e = y := by exact_mod_cast Nat.eq_of_beq_eq_true hy
    have hk : val Y Z (Nat.add (constMono c.2.2.1) (Nat.mul 64 (Nat.add (packWord ρ c.2.2.2.1)
        (Nat.mul 16777216 (packWord σ c.2.2.2.2))))) = i1WB2Const c.2.2.1 * constDen c.2.2.1 *
          (mword (c.2.2.2.1.map S) s * mword (c.2.2.2.2.map G) g) := by
      rw [natAdd_eq, natMul_eq, val_key (constMono_lt _), ← const_eq, natAdd_eq, natMul_eq]
      congr 1
      rw [← hY, ← hZ, packWord_eq, packWord_eq]
      exact words_eq (fits hρ _) (fits hσ _) hv
    have hL : i1TabSum S G (c :: L) s g = (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
        mword (c.2.2.2.1.map S) s * mword (c.2.2.2.2.map G) g + i1TabSum S G L s g := by
      simp [i1TabSum]
    have hee : (e : ℝ) = c.2.1 * constDen c.2.2.1 := by rw [he]; exact Nat.cast_mul _ _
    have h21 : (c.2.1 : ℝ) ≠ 0 := fun h => h0 (by rw [hee, h, zero_mul])
    have key {z : ℝ} (hz : z = c.1 * (((Nat.div x e : ℕ) : ℝ) - (Nat.div y e : ℕ))) :
        z * val Y Z (Nat.add (constMono c.2.2.1) (Nat.mul 64 (Nat.add (packWord ρ c.2.2.2.1)
          (Nat.mul 16777216 (packWord σ c.2.2.2.2))))) = ((x : ℝ) - y) * ((c.1 : ℝ) / c.2.1 *
            i1WB2Const c.2.2.1 * mword (c.2.2.2.1.map S) s * mword (c.2.2.2.2.map G) g) := by
      rw [hk, hz, ← hx, ← hy, hee]
      field_simp
    cases hc : c.1 with
    | ofNat n =>
      rw [hc] at h
      obtain ⟨t1, h1, e1⟩ := Tree.ins_eval (val Y Z) _ _ _ t _ h
      obtain ⟨t2, h2, e2⟩ := ih _ h1
      refine ⟨t2, h2, ?_⟩
      rw [e2, e1, key (by
        rw [hc, Int.ofNat_eq_natCast, Int.cast_natCast, natMul_eq, natMul_eq, Nat.cast_mul,
          Nat.cast_mul]
        ring), hL]
      ring
    | negSucc n =>
      rw [hc] at h
      obtain ⟨t1, h1, e1⟩ := Tree.ins_eval (val Y Z) _ _ _ t _ h
      obtain ⟨t2, h2, e2⟩ := ih _ h1
      refine ⟨t2, h2, ?_⟩
      rw [e2, e1, key (by
        rw [hc, Int.cast_negSucc, natMul_eq, natMul_eq, Nat.cast_mul, Nat.cast_mul]
        ring), hL]
      ring

theorem isZero_eval {t : Tree} (h : isZero t = true) (φ : ℕ → ℝ) : t.eval φ = 0 :=
  Tree.eval_of_isNil φ h

/-! ### The products of the words at infinity -/

/-- The value of a product of atoms, from the values `V` of the atoms. -/
def prodK (V : ℕ → Option HplCertK) : ℕ → ℕ → Option HplCertK
  | 0, _ => none
  | n + 1, p => bif Nat.beq p 0 then some [(1, .ofInt 1)] else
    match V (p % 4096), prodK V n (p / 4096) with
    | some a, some b => some (a.mul b)
    | _, _ => none

/-- A combination of monomials with integer coefficients. -/
def vecK : Sum → HplCertK
  | .nil => []
  | .cons k a b t => HplCertK.add [(k, .ofInt (Int.subNatNat a b))] (vecK t)

/-- The list `C` has `D` times the constant `u` times the values of the products. -/
def constsOk (V : ℕ → Option HplCertK) (u : HplCertK) (D : ℤ) (C : Consts) : Bool :=
  C.all fun c => match prodK V 6 c.1 with
    | some a => ((vecK c.2).add ((u.mul a).smul (.ofInt (-D)))).isZero
    | none => false

theorem val_vecK (V : Sum) : (vecK V).val = vecVal V := by
  induction V with
  | nil => rfl
  | cons k a b t ih =>
    rw [vecK, HplCertK.val_add, ih, HplCertK.val_cons, HplCertK.val_nil, HplCertQ.val_ofInt,
      Int.subNatNat_eq_coe, vecVal, vecVal, Sum.eval]
    push_cast
    ring

theorem prodK_eval {V : ℕ → Option HplCertK} (h1 : A 0 = 1)
    (hV : ∀ i a, V i = some a → A i = a.val) (n p : ℕ) {a : HplCertK}
    (h : prodK V n p = some a) : digitProd A p = a.val := by
  induction n generalizing p a with
  | zero => exact absurd h (by simp [prodK])
  | succ n ih =>
    rw [prodK] at h
    cases h0 : Nat.beq p 0 with
    | true =>
      rw [h0, Bool.cond_true, Option.some.injEq] at h
      rw [Nat.eq_of_beq_eq_true h0, ← h]
      simp
    | false =>
      rw [h0, Bool.cond_false] at h
      rw [digitProd_step h1]
      cases h2 : V (p % 4096) with
      | none => rw [h2] at h; exact absurd h (by simp)
      | some b =>
        cases h3 : prodK V n (p / 4096) with
        | none => rw [h2, h3] at h; exact absurd h (by simp)
        | some c =>
          rw [h2, h3, Option.some.injEq] at h
          rw [hV _ _ h2, ih _ h3, ← h, HplCertK.val_mul]

/-- **The list of the products is correct.** -/
theorem constsOk_eval {V : ℕ → Option HplCertK} (h1 : A 0 = 1)
    (hV : ∀ i a, V i = some a → A i = a.val) {u : HplCertK} {D : ℤ}
    (h : constsOk V u D C = true) : C.Ok A (D * u.val) := fun c hc => by
  have h2 := List.all_eq_true.1 h c hc
  cases h3 : prodK V 6 c.1 with
  | none => rw [h3] at h2; exact absurd h2 (by simp)
  | some a =>
    rw [h3] at h2
    have h4 := HplCertK.val_eq_zero h2
    rw [HplCertK.val_add, HplCertK.val_smul, HplCertK.val_mul, val_vecK, HplCertQ.val_ofInt] at h4
    rw [prodK_eval h1 hV _ _ h3]
    push_cast at h4
    linear_combination h4

/-! ### Words with other names of the letters -/

/-- The words in the letters `ρ` of a family of kernels are the words in the real letters `S`. -/
theorem words_of_kernels {K : ℕ → ℝ → ℝ} {ρ : ℕ → ℕ} {S : ℕ → ℝ}
    (h0 : ∀ a, (ρ a).pred = 0 ↔ S a = 0) (hK : ∀ a t, K (ρ a).pred t = (t + S a)⁻¹) (x : ℝ)
    (w : List ℕ) : mwordK K 0 ((w.map ρ).map Nat.pred) x = mword (w.map S) x := by
  have e (a : ℕ) : (K (ρ a).pred 0)⁻¹ = S a := by rw [hK, zero_add, inv_inv]
  rw [mwordK_eq_mword (c := fun i => (K i 0)⁻¹)]
  · simp only [List.map_map, Function.comp_def, e]
  · simp only [List.forall_mem_map, e]
    exact fun a _ => h0 a
  · simp only [List.forall_mem_map, e]
    exact fun a _ t => hK a t

end QED.ThreeLoopE.WB2Conv

end
