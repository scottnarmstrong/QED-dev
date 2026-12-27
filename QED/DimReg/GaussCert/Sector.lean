/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Tree
public import QED.Algebra.CompactCert.Label
public import QED.DimReg.GaussMove

/-!
# Kernel checks of linear combinations: sectors, labels and linear forms

A sector is a list of variables with integer data (`Var`, `Sec`): first the lines, then the
numerators. A label is packed into one number: nine digits of 4 bits for the powers plus `6`, and
above them the number of the sector. `value` is the value of a packed label.

`Lin` is a linear form in the operators which lower a power, with a constant. `linE` adds a multiple
of the values which such a form gives, and `expand` does this for a product of forms
(`expand_sound`).
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix

namespace QED.DimReg.GaussCert

/-! ### Data -/

/-- A variable: the constant `a + b t` and the quadratic form with the matrix
`(u vᵀ + v uᵀ) / 2` in the momenta, the external momentum last. -/
structure Var where
  /-- The constant part of the constant. -/
  a : ℤ
  /-- The coefficient of `t` in the constant. -/
  b : ℤ
  /-- The first linear form. -/
  u : List ℤ
  /-- The second linear form. -/
  v : List ℤ

/-- Twice the entry of the matrix of a variable. -/
def Var.mat (w : Var) (i j : ℕ) : ℤ :=
  w.u.getD i 0 * w.v.getD j 0 + w.v.getD i 0 * w.u.getD j 0

/-- A sector: `N` lines and `M` numerators. -/
structure Sec where
  /-- The number of lines. -/
  N : ℕ
  /-- The number of numerators. -/
  M : ℕ
  /-- The variables. -/
  vars : List Var

/-- The variable of number `h`. -/
def Sec.var (S : Sec) (h : ℕ) : Var := S.vars.getD h ⟨0, 0, [], []⟩

/-- The quadratic forms and the constants of the variables. -/
noncomputable def Sec.form (S : Sec) (L : ℕ) (t : ℝ) : GaussForm L (S.N + S.M) where
  B h := of fun i j => ((S.var h).mat i j : ℝ) / 2
  m h := (S.var h).a + (S.var h).b * t

/-- The lines among the variables. -/
def Sec.lines (S : Sec) : Fin S.N ↪ Fin (S.N + S.M) := Fin.castAddEmb S.M

/-- The data of a problem: the number of loop momenta, the square `s₀ + s₁ t` of the external
momentum, and the sectors. -/
structure Prob where
  /-- The number of loop momenta. -/
  L : ℕ
  /-- The constant part of the external square. -/
  s₀ : ℤ
  /-- The coefficient of `t` in the external square. -/
  s₁ : ℤ
  /-- The sectors. -/
  secs : List Sec

/-- The sector of number `k`. -/
def Prob.sec (P : Prob) (k : ℕ) : Sec := P.secs.getD k ⟨0, 0, []⟩

/-- The external square. -/
noncomputable def Prob.sq (P : Prob) (t : ℝ) : ℝ := P.s₀ + P.s₁ * t

/-- The value of the powers `n` in the sector `k`. -/
noncomputable def Prob.val (P : Prob) (d t : ℝ) (k : ℕ)
    (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ) : ℂ :=
  ((P.sec k).form P.L t).val (P.sec k).lines d (P.sq t) n

/-- **The value of a packed label.** -/
noncomputable def Prob.value (P : Prob) (d t : ℝ) (key : ℕ) : ℂ :=
  P.val d t (key / 16 ^ 9) (idx _ key)

/-- What is known about the sectors: the conditions on the lines hold, and all labels have
values. -/
def Prob.Fine (P : Prob) (d t : ℝ) (k : ℕ) : Prop :=
  ((P.sec k).form P.L t).Lines (P.sec k).lines (P.sq t) ∧
    ((P.sec k).form P.L t).Valued (P.sec k).lines d (P.sq t)

/-! ### Digits -/

theorem dgt_add {κ b : ℕ} (h : dgt κ b ≤ 14) (j : ℕ) :
    dgt (κ + 16 ^ b) j = dgt κ j + if j = b then 1 else 0 := by
  have hp (n : ℕ) : 0 < 16 ^ n := pow_pos (by norm_num) n
  unfold dgt at h ⊢
  rcases lt_trichotomy j b with hj | rfl | hj
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hj
    rw [ite_eq_right hj.ne, add_zero, show 16 ^ (j + c + 1) = 16 ^ j * (16 * 16 ^ c) by ring,
      Nat.add_mul_div_left _ _ (hp j), Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl, Nat.add_div_right _ (hp j)]
    omega
  · rw [ite_eq_right hj.ne', add_zero]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have h1 : (κ + 16 ^ b) / 16 ^ (b + c + 1) = κ / 16 ^ (b + c + 1) := by
      rw [show 16 ^ (b + c + 1) = 16 ^ b * (16 * 16 ^ c) by ring, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_right _ (hp b)]
      congr 1
      omega
    rw [h1]

theorem sec_add {κ b : ℕ} (h : dgt κ b ≤ 14) (hb : b < 9) : (κ + 16 ^ b) / 16 ^ 9 = κ / 16 ^ 9 := by
  have hp : 0 < 16 ^ b := pow_pos (by norm_num) b
  unfold dgt at h
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hb
  rw [hc, show 16 ^ (b + c + 1) = 16 ^ b * (16 * 16 ^ c) by ring, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_div_right _ hp]
  congr 1
  omega

theorem idx_add {κ b K : ℕ} (h : dgt κ b ≤ 14) (hb : b < K) :
    idx K (κ + 16 ^ b) = idx K κ + Pi.single ⟨b, hb⟩ 1 := by
  funext j
  rw [idx, dgt_add h, Pi.add_apply, idx]
  by_cases hj : (j : ℕ) = b
  · obtain rfl : j = ⟨b, hb⟩ := Fin.ext hj
    simp
    ring
  · rw [ite_eq_right hj, Pi.single_eq_of_ne fun h => hj (congrArg Fin.val h)]
    simp

theorem exists_sub {κ b : ℕ} (h : 1 ≤ dgt κ b) : ∃ κ', κ = κ' + 16 ^ b ∧ dgt κ' b ≤ 14 := by
  have hp : 0 < 16 ^ b := pow_pos (by norm_num) b
  have h1 : 16 ^ b ≤ κ := by
    by_contra h2
    rw [dgt, Nat.div_eq_of_lt (not_le.1 h2)] at h
    omega
  refine ⟨κ - 16 ^ b, by omega, ?_⟩
  unfold dgt at h ⊢
  rw [show κ = κ - 16 ^ b + 16 ^ b by omega, Nat.add_div_right _ hp] at h
  omega

theorem idx_sub {κ b K : ℕ} (h : 1 ≤ dgt κ b) (hb : b < K) :
    idx K (κ - 16 ^ b) = idx K κ - Pi.single ⟨b, hb⟩ 1 := by
  obtain ⟨κ', rfl, h1⟩ := exists_sub h
  rw [idx_add h1 hb, Nat.add_sub_cancel, add_sub_cancel_right]

theorem sec_sub {κ b : ℕ} (h : 1 ≤ dgt κ b) (hb : b < 9) :
    (κ - 16 ^ b) / 16 ^ 9 = κ / 16 ^ 9 := by
  obtain ⟨κ', rfl, h1⟩ := exists_sub h
  rw [sec_add h1 hb, Nat.add_sub_cancel]

/-! ### Linear forms -/

/-- A linear form: the terms `(b, c)`, for `c` times the operator which lowers the power `b`, and
the constant `e q² + m₀ + m₁ t`. -/
structure Lin where
  /-- The terms. -/
  cs : List (ℕ × ℤ)
  /-- The coefficient of the external square. -/
  e : ℤ
  /-- The constant part of the constant. -/
  m₀ : ℤ
  /-- The coefficient of `t` in the constant. -/
  m₁ : ℤ

/-- The constant of a form, at `t = 0`. -/
def Lin.c₀ (ℓ : Lin) (P : Prob) : ℤ := ℓ.e * P.s₀ + ℓ.m₀

/-- The coefficient of `t` in the constant of a form. -/
def Lin.c₁ (ℓ : Lin) (P : Prob) : ℤ := ℓ.e * P.s₁ + ℓ.m₁

/-- The constant of a form. -/
theorem Lin.const_eq (ℓ : Lin) (P : Prob) (t : ℝ) :
    ((ℓ.c₀ P : ℝ) + ℓ.c₁ P * t) = P.sq t * ℓ.e + (ℓ.m₀ + ℓ.m₁ * t) := by
  simp only [Lin.c₀, Lin.c₁, Prob.sq]
  push_cast
  ring

/-- One step of a check: from a coefficient, its bound, a label and a tree to a new tree. -/
abbrev Step := ℤ → ℕ → ℕ → T → (T → Bool) → Bool

/-- `Y` is the value of the second variable. Applies the step `A` to the terms of a linear form,
with `v` times the coefficients. The constant is `v * (c₀ + c₁ Y)`. -/
noncomputable def linE (Y : ℕ) (c₀ c₁ : ℤ) (cs : List (ℕ × ℤ)) (A : Step) : Step :=
  fun v n κ => List.rec (motive := fun _ => T → (T → Bool) → Bool)
    (fun t c => cif Bool.and (izero c₀) (izero c₁) then c t else
      forceZ (Int.mul v (Int.add c₀ (Int.mul c₁ (Int.ofNat Y)))) fun v =>
        force (Nat.mul n (Nat.add c₀.natAbs c₁.natAbs)) fun n => A v n κ t c)
    (fun u _ ih t c => cif Nat.blt (nat_lit 0) (digit κ u.1) then
      forceZ (Int.mul v u.2) fun v => force (Nat.mul n u.2.natAbs) fun n =>
        force (Nat.sub κ (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 4) u.1))) fun κ =>
          A v n κ t fun t => ih t c
      else false) cs

/-- Adds a multiple of one value. -/
noncomputable def addS : Step := fun v n κ t => t.add κ v n

/-- Expands a product of linear forms. -/
noncomputable def expand (Y : ℕ) (P : Prob) (ls : List Lin) : Step :=
  List.rec (motive := fun _ => Step) addS (fun ℓ _ ih => linE Y (ℓ.c₀ P) (ℓ.c₁ P) ℓ.cs ih) ls

section Sound

variable {W D e : ℕ} {x : ℂ} {t : ℝ} {I : ℕ → ℂ}

/-- A step that succeeds adds the coefficient times `Φ κ`, and the label `κ` satisfies `p`. -/
def StepOk (W D e : ℕ) (x : ℂ) (t : ℝ) (I : ℕ → ℂ) (p : ℕ → Prop) (Φ : ℕ → ℂ) (A : Step) : Prop :=
  ∀ v n κ T c a b, A v n κ T c = true → Good W D e x (t : ℂ) v n b →
    T.Rep W D e x (t : ℂ) I a → p κ ∧
      ∃ T', c T' = true ∧ T'.Rep W D e x (t : ℂ) I (a + b * Φ κ)

theorem addS_ok : StepOk W D e x t I (fun _ => True) I addS :=
  fun _ _ _ T _ _ _ h hb hT => ⟨trivial, T.add_sound hb h hT⟩

theorem izero_iff (a : ℤ) : izero a = true ↔ a = 0 := by
  rcases a with a | a
  · change Nat.beq a 0 = true ↔ _
    rw [Nat.beq_eq]
    exact Int.ofNat_eq_zero.symm
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (by simp)⟩

/-- The labels for which all powers in a linear form can be lowered. -/
def LinDom (p : ℕ → Prop) (cs : List (ℕ × ℤ)) (κ : ℕ) : Prop :=
  ∀ u ∈ cs, 1 ≤ dgt κ u.1 ∧ p (κ - 16 ^ u.1)

theorem linE_ok {p : ℕ → Prop} {Φ : ℕ → ℂ} {A : Step} (hA : StepOk W D e x t I p Φ A)
    (c₀ c₁ : ℤ) (cs : List (ℕ × ℤ)) :
    StepOk W D e x t I (fun κ => LinDom p cs κ ∧ (c₀ = 0 ∧ c₁ = 0 ∨ p κ))
      (fun κ => (cs.map fun u => (u.2 : ℂ) * Φ (κ - 16 ^ u.1)).sum +
        ((c₀ : ℂ) + c₁ * t) * Φ κ) (linE (bs W ^ D) c₀ c₁ cs A) := by
  intro v n κ T c a b h hb hT
  induction cs generalizing T a with
  | nil =>
    have h' : (cif (izero c₀ && izero c₁) then c T else
      forceZ (v * (c₀ + c₁ * ((bs W ^ D : ℕ) : ℤ))) fun v =>
        force (n * (c₀.natAbs + c₁.natAbs)) fun n => A v n κ T c : Bool) = true := h
    rw [forceZ_eq, force_eq] at h'
    rcases cond_true h' with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [Bool.and_eq_true, izero_iff, izero_iff] at h1
      exact ⟨⟨by simp [LinDom], .inl h1⟩, T, h2, by simpa [h1.1, h1.2] using hT⟩
    · have h3 : Good W D e x (t : ℂ) (v * (c₀ + c₁ * ((bs W ^ D : ℕ) : ℤ)))
          (n * (c₀.natAbs + c₁.natAbs)) (b * ((c₀ : ℂ) + c₁ * t)) := by
        have h4 := hb.mul ((Good.int (W := W) (D := D) (e := 0) (x := x) (y := (t : ℂ)) c₀).add
          (Good.intY c₁))
        push_cast
        exact h4
      obtain ⟨hp, T', h4, h5⟩ := hA _ _ _ _ _ _ _ h2 h3 hT
      exact ⟨⟨by simp [LinDom], .inr hp⟩, T', h4, by simpa [mul_assoc] using h5⟩
  | cons u cs ih =>
    have h' : (cif Nat.blt 0 (digit κ u.1) then forceZ (v * u.2) fun v =>
      force (n * u.2.natAbs) fun n => force (κ - 1 <<< (4 * u.1)) fun κ' =>
        A v n κ' T fun T => linE (bs W ^ D) c₀ c₁ cs A _ _ _ T c
      else false : Bool) = true := h
    rw [forceZ_eq, force_eq, force_eq] at h'
    rcases cond_true h' with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have h3 : 1 ≤ dgt κ u.1 := by
        rw [← digit_eq]
        exact Nat.succ_le_of_lt (by simpa using h1)
      have h4 : κ - 1 <<< (4 * u.1) = κ - 16 ^ u.1 := by
        rw [Nat.one_shiftLeft, pow_mul]; norm_num
      rw [h4] at h2
      obtain ⟨hp, T', h5, h6⟩ := hA _ _ _ _ _ _ _ h2 (hb.mul (Good.int (e := 0) u.2)) hT
      obtain ⟨⟨hp1, hp2⟩, T'', h7, h8⟩ := ih T' _ h5 h6
      refine ⟨⟨fun w hw => ?_, hp2⟩, T'', h7, ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨h3, hp⟩
        · exact hp1 w hw
      have h9 : a + b * (((u :: cs).map fun u => (u.2 : ℂ) * Φ (κ - 16 ^ u.1)).sum +
          ((c₀ : ℂ) + c₁ * t) * Φ κ) = a + b * u.2 * Φ (κ - 16 ^ u.1) +
          b * ((cs.map fun u => (u.2 : ℂ) * Φ (κ - 16 ^ u.1)).sum +
            ((c₀ : ℂ) + c₁ * t) * Φ κ) := by
        rw [List.map_cons, List.sum_cons]; ring
      rw [h9]
      exact h8
    · exact absurd h2 Bool.false_ne_true

/-! ### Products of forms -/

variable {P : Prob} {d : ℝ}

/-- A linear form as a polynomial in the operators. -/
noncomputable def Lin.poly (ℓ : Lin) (P : Prob) (t : ℝ) (K : ℕ) : MvPolynomial (Fin K) ℝ :=
  (ℓ.cs.map fun u => if h : u.1 < K then MvPolynomial.C (u.2 : ℝ) * MvPolynomial.X ⟨u.1, h⟩
    else 0).sum + MvPolynomial.C ((ℓ.c₀ P : ℝ) + ℓ.c₁ P * t)

theorem polyVal_add {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ) (n : Fin K → ℤ)
    (q r : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (q + r) = E.polyVal g d s n q + E.polyVal g d s n r := by
  simp only [GaussForm.polyVal_eq, map_add]

theorem polyVal_C_mul {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (n : Fin K → ℤ) (r : ℝ) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (MvPolynomial.C r * q) = r * E.polyVal g d s n q := by
  rw [← MvPolynomial.smul_eq_C_mul]
  simp only [GaussForm.polyVal_eq, map_smul, Complex.real_smul]

/-- An operator lowers a power. -/
theorem polyVal_X_mul {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (n : Fin K → ℤ) (b : Fin K) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (MvPolynomial.X b * q) = E.polyVal g d s (n - Pi.single b 1) q := by
  have hm (n : Fin K → ℤ) (α : Fin K →₀ ℕ) (r : ℝ) :
      E.polyVal g d s n (MvPolynomial.monomial α r) = r * E.val g d s fun b => n b - α b := by
    classical
    by_cases hr : r = 0
    · simp [hr, GaussForm.polyVal]
    · rw [GaussForm.polyVal, MvPolynomial.support_monomial, ite_eq_right hr,
        Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr => rw [mul_add, polyVal_add, polyVal_add, hq, hr]
  | monomial α r =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hm, hm]
    congr 2
    funext j
    by_cases hj : j = b
    · subst hj; simp; ring
    · simp [hj]

theorem polyVal_one {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (n : Fin K → ℤ) : E.polyVal g d s n 1 = E.val g d s n := by
  have h := GaussForm.polyVal_linear (E := E) (g := g) (d := d) (s := s) n (fun _ => 0) 1
  simpa using h

/-- The value of a product of forms, applied to a label. -/
noncomputable def prodVal (P : Prob) (d t : ℝ) (ls : List Lin) (κ : ℕ) : ℂ :=
  ((P.sec (κ / 16 ^ 9)).form P.L t).polyVal (P.sec (κ / 16 ^ 9)).lines d (P.sq t) (idx _ κ)
    (ls.map fun ℓ => ℓ.poly P t _).prod

/-- The terms of a form belong to the variables of the sector `k`. -/
def Lin.In (ℓ : Lin) (P : Prob) (k : ℕ) : Prop :=
  ∀ u ∈ ℓ.cs, u.1 < (P.sec k).N + (P.sec k).M

theorem prodVal_cons (ℓ : Lin) (ls : List Lin) {κ : ℕ} (hK : ∀ k, (P.sec k).N + (P.sec k).M ≤ 9)
    (hℓ : ℓ.In P (κ / 16 ^ 9)) (hd : ∀ u ∈ ℓ.cs, 1 ≤ dgt κ u.1) :
    prodVal P d t (ℓ :: ls) κ =
      (ℓ.cs.map fun u => (u.2 : ℂ) * prodVal P d t ls (κ - 16 ^ u.1)).sum +
      ((ℓ.c₀ P : ℂ) + ℓ.c₁ P * t) * prodVal P d t ls κ := by
  have h1 (cs : List (ℕ × ℤ))
      (h : ∀ u ∈ cs, u.1 < (P.sec (κ / 16 ^ 9)).N + (P.sec (κ / 16 ^ 9)).M)
      (h' : ∀ u ∈ cs, 1 ≤ dgt κ u.1) (q : MvPolynomial _ ℝ)
      (hq : q = (ls.map fun ℓ =>
        ℓ.poly P t ((P.sec (κ / 16 ^ 9)).N + (P.sec (κ / 16 ^ 9)).M)).prod) :
      ((P.sec (κ / 16 ^ 9)).form P.L t).polyVal (P.sec (κ / 16 ^ 9)).lines d (P.sq t) (idx _ κ)
        ((cs.map fun u => if h : u.1 < _ then MvPolynomial.C (u.2 : ℝ) * MvPolynomial.X ⟨u.1, h⟩
          else 0).sum * q) = (cs.map fun u => (u.2 : ℂ) * prodVal P d t ls (κ - 16 ^ u.1)).sum := by
    induction cs with
    | nil => simp [GaussForm.polyVal]
    | cons u cs ih =>
      have hu := h u List.mem_cons_self
      have hu' := h' u List.mem_cons_self
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul, polyVal_add,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) fun u hu =>
          h' u (List.mem_cons_of_mem _ hu), dite_eq_left hu, mul_assoc, polyVal_C_mul,
        polyVal_X_mul, prodVal, sec_sub hu' (hu.trans_le (hK _)), idx_sub hu' hu, hq]
      push_cast
      rfl
  rw [prodVal, List.map_cons, List.prod_cons, Lin.poly, add_mul, polyVal_add, polyVal_C_mul,
    h1 _ hℓ hd _ rfl, prodVal]
  push_cast
  rfl

theorem prodVal_nil (κ : ℕ) : prodVal P d t [] κ = P.value d t κ := polyVal_one _ _ _ _ _

/-- **The expansion of a product of forms.** -/
theorem expand_ok (hK : ∀ k, (P.sec k).N + (P.sec k).M ≤ 9) {k : ℕ} : ∀ {ls : List Lin},
    (∀ ℓ ∈ ls, ℓ.In P k) → ∀ v n κ T c a b, κ / 16 ^ 9 = k →
      expand (bs W ^ D) P ls v n κ T c = true → Good W D e x (t : ℂ) v n b →
        T.Rep W D e x (t : ℂ) (P.value d t) a →
          ∃ T', c T' = true ∧
            T'.Rep W D e x (t : ℂ) (P.value d t) (a + b * prodVal P d t ls κ) := by
  suffices H : ∀ ls : List Lin, (∀ ℓ ∈ ls, ℓ.In P k) → ∃ Φ : ℕ → ℂ, ∃ p : ℕ → Prop,
      StepOk W D e x t (P.value d t) p Φ (expand (bs W ^ D) P ls) ∧
        ∀ κ, κ / 16 ^ 9 = k → p κ → Φ κ = prodVal P d t ls κ by
    intro ls hls v n κ T c a b hκ h hb hT
    obtain ⟨Φ, p, h1, h2⟩ := H ls hls
    obtain ⟨hp, T', h3, h4⟩ := h1 v n κ T c a b h hb hT
    exact ⟨T', h3, h2 κ hκ hp ▸ h4⟩
  intro ls hls
  induction ls with
  | nil => exact ⟨_, _, addS_ok, fun κ _ _ => (prodVal_nil κ).symm⟩
  | cons ℓ ls ih =>
    obtain ⟨Φ, p, h1, h2⟩ := ih fun ℓ hℓ => hls ℓ (List.mem_cons_of_mem _ hℓ)
    refine ⟨_, _, linE_ok h1 (ℓ.c₀ P) (ℓ.c₁ P) ℓ.cs, fun κ hκ ⟨h3, h4⟩ => ?_⟩
    have hℓ := hls ℓ List.mem_cons_self
    subst hκ
    rw [prodVal_cons ℓ ls hK hℓ fun u hu => (h3 u hu).1]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      rw [h2 _ (sec_sub (h3 u hu).1 ((hℓ u hu).trans_le (hK _))) (h3 u hu).2]
    · rcases h4 with ⟨h5, h6⟩ | h5
      · simp [h5, h6]
      · rw [h2 κ rfl h5]

end Sound

end QED.DimReg.GaussCert
