/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.PoleFast

/-!
# The raises of all rows by one linear computation

The raise of a row by an exponent is linear in the exponent. So the packed list of the raises of
all rows is a combination of the packed columns of the matrix of the rows. `raiseOk` checks for one
exponent, with a few operations on natural numbers, that all raises are in the range from `0` to
`7`, and that a given number is their packed list. `rowsOk_of` and `expsOk_of` replace the
conditions `rowsOk` and `expsOk` for the tables.
-/

@[expose] public section

open QED.Algebra.CompactCert (force)
open QED.DimReg.LineCont.FacetPole QED.DimReg.LineCont.JetBound

namespace QED.DimReg.LineCont.Pack

/-- A list of integers as one integer, in the base `b`. -/
def encZ (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: l => d + b * encZ b l

/-- The value of the row `u`, all entries counted, at a list `z`. -/
def dotU (n : ℕ) (u : List ℤ) (z : List ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, u.getD i 0 * (z.getD i 0 : ℤ)

theorem encZ_dotU (b : ℤ) (n : ℕ) (f : List ℤ → ℤ) (z : List ℕ) (U : List (List ℤ)) :
    encZ b (U.map fun u => f u * dotU n u z) =
      ∑ i ∈ Finset.range n, encZ b (U.map fun u => f u * u.getD i 0) * (z.getD i 0 : ℤ) := by
  induction U with
  | nil => simp [encZ]
  | cons u U ih =>
    simp only [List.map_cons, encZ]
    rw [ih, dotU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The sum of the products of the entries of two lists. -/
noncomputable def dotK : List ℕ → List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => nat_lit 0) fun c _ ih z =>
    List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun x z _ => Nat.add (Nat.mul c x) (ih z)) z

theorem dotK_eq : ∀ (C z : List ℕ) (n : ℕ), C.length ≤ n →
    dotK C z = ∑ i ∈ Finset.range n, C.getD i 0 * z.getD i 0
  | [], z, n, _ => by simp [dotK]
  | c :: C, [], n, _ => by simp [dotK]
  | c :: C, x :: z, 0, h => by simp at h
  | c :: C, x :: z, n + 1, h => by
    rw [Finset.sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← dotK_eq C z n (by simpa using h)]
    rfl

/-- The packed columns: `P` and `M` are the positive and the negative parts. -/
def colsOk (b : ℤ) (n : ℕ) (f : List ℤ → ℤ) (U : List (List ℤ)) (P M : List ℕ) : Bool :=
  decide (P.length ≤ n ∧ M.length ≤ n) && (List.range n).all fun i =>
    decide (encZ b (U.map fun u => f u * u.getD i 0) = (P.getD i 0 : ℤ) - (M.getD i 0 : ℤ))

theorem encZ_eq_dotK {b : ℤ} {n : ℕ} {f : List ℤ → ℤ} {U : List (List ℤ)} {P M : List ℕ}
    (h : colsOk b n f U P M = true) (z : List ℕ) :
    encZ b (U.map fun u => f u * dotU n u z) = (dotK P z : ℤ) - (dotK M z : ℤ) := by
  simp only [colsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [encZ_dotU, dotK_eq P z n h1, dotK_eq M z n h2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h3 i (Finset.mem_range.1 hi)]
  ring

/-- `n` digits `1016 = 1024 - 8` in the base `1024`. -/
def mask : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1016 + 1024 * mask n

theorem land_1024 {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (x y : ℕ) :
    (a + 1024 * x) &&& (b + 1024 * y) = (a &&& b) + 1024 * (x &&& y) := by
  have hab : a &&& b < 2 ^ 10 := Nat.and_lt_two_pow _ hb
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a &&& b), show 1024 = 2 ^ 10 by rfl,
    Nat.testBit_two_pow_mul_add _ (show a < 2 ^ 10 from ha),
    Nat.testBit_two_pow_mul_add _ (show b < 2 ^ 10 from hb), Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp

theorem small_of_mask : ∀ a < 1024, a &&& 1016 = 0 → a < 8 := by decide +kernel

/-- Small digits can be read off from the packed number. -/
theorem range_of_mask : ∀ (v : List ℤ) (X : ℕ), (∀ d ∈ v, -512 < d ∧ d < 512) →
    encZ 1024 v = X → X &&& mask v.length = 0 → ∀ d ∈ v, 0 ≤ d ∧ d < 8
  | [], _, _, _, _ => by simp
  | d :: v, X, hv, h, hm => by
    have hd := hv d List.mem_cons_self
    have hX : X = X % 1024 + 1024 * (X / 1024) := by omega
    rw [hX, List.length_cons, mask, land_1024 (Nat.mod_lt _ (by norm_num)) (by norm_num)] at hm
    have h1 := small_of_mask _ (Nat.mod_lt X (by norm_num)) (by omega)
    rw [encZ] at h
    have h2 : encZ 1024 v = (X / 1024 : ℕ) := by omega
    have h3 := range_of_mask v _ (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h2 (by omega)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact h3 x hx

theorem enc_eq_encZ : ∀ v : List ℤ, (∀ d ∈ v, 0 ≤ d) → (enc (v.map Int.toNat) : ℤ) = encZ 16 v
  | [], _ => rfl
  | d :: v, h => by
    have := h d List.mem_cons_self
    rw [List.map_cons, enc, encZ, ← enc_eq_encZ v fun x hx => h x (List.mem_cons_of_mem _ hx)]
    push_cast
    omega

/-- The packed columns of the rows, in the base `1024`, and in the base `16` without the row of the
total degree. -/
structure Cols where
  /-- Positive part, base `1024`. -/
  P : List ℕ
  /-- Negative part, base `1024`. -/
  M : List ℕ
  /-- Positive part, base `16`. -/
  p : List ℕ
  /-- Negative part, base `16`. -/
  m : List ℕ

/-- The check of the packed columns. -/
def Cols.ok (C : Cols) (N Lp : ℕ) (U : List (List ℤ)) : Bool :=
  colsOk 1024 (N + 2) (fun _ => 1) U C.P C.M &&
  (colsOk 16 (N + 2) (fun u => bif FacetFamily.isDeg N Lp u then 0 else 1) U C.p C.m &&
  U.all fun u => u.all fun x => decide (-40 ≤ x ∧ x ≤ 40))

/-- The sum of a list, in the form for the kernel. -/
noncomputable def sumK (z : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun x _ ih => Nat.add x ih) z

theorem sumK_eq (z : List ℕ) : sumK z = z.sum := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    have h : sumK (x :: z) = x + sumK z := rfl
    rw [h, ih, List.sum_cons]

/-- **The check for one list `z`**: the raises are in the range, and `y` is their packed list. -/
noncomputable def raiseOk (P M p m : List ℕ) (mk : ℕ) (z : List ℕ) (y : ℕ) : Bool :=
  Bool.rec false (force (dotK P z) fun a => force (dotK M z) fun b => Bool.rec false
    (Bool.rec false (Nat.beq (Nat.add (dotK m z) y) (dotK p z))
      (Nat.beq (Nat.land (Nat.sub a b) mk) (nat_lit 0))) (Nat.ble b a))
    (Nat.ble (sumK z) (nat_lit 8))

theorem abs_dotU_le {n : ℕ} {u : List ℤ} (hu : ∀ x ∈ u, -40 ≤ x ∧ x ≤ 40) (z : List ℕ)
    (hz : z.length ≤ n) : |dotU n u z| ≤ 40 * z.sum := by
  have hs : ∀ (z : List ℕ) (n : ℕ), z.length ≤ n → ∑ i ∈ Finset.range n, z.getD i 0 = z.sum := by
    intro z
    induction z with
    | nil => intro n _; simp
    | cons x z ih =>
      intro n h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [Finset.sum_range_succ', List.sum_cons, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih n (by simpa using h)]
  rw [dotU, ← hs z n hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
  rcases lt_or_ge i u.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact abs_le.2 (hu _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ h]
    norm_num

theorem raiseOk_sound {N Lp : ℕ} {U : List (List ℤ)} {C : Cols} (hC : C.ok N Lp U = true)
    {z : List ℕ} (hz : z.length ≤ N + 2) {y : ℕ}
    (h : raiseOk C.P C.M C.p C.m (mask U.length) z y = true) :
    (∀ u ∈ U, 0 ≤ dotU (N + 2) u z ∧ dotU (N + 2) u z < 8) ∧
      y = enc (U.map fun u => dig N Lp u (dotU (N + 2) u z)) := by
  simp only [Cols.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hC
  obtain ⟨h1, h2, h3⟩ := hC
  simp only [raiseOk, force_eq', sumK_eq] at h
  cases c1 : Nat.ble z.sum 8 with
  | false => simp [c1] at h
  | true =>
  cases c2 : Nat.ble (dotK C.M z) (dotK C.P z) with
  | false => simp [c1, c2] at h
  | true =>
  simp only [c1, c2] at h
  cases c3 : Nat.beq ((dotK C.P z - dotK C.M z) &&& mask U.length) 0 with
  | false =>
    change (Bool.rec false _
      (Nat.beq ((dotK C.P z - dotK C.M z) &&& mask U.length) 0) : Bool) = _ at h
    simp [c3] at h
  | true =>
  change (Bool.rec false _
    (Nat.beq ((dotK C.P z - dotK C.M z) &&& mask U.length) 0) : Bool) = _ at h
  rw [c3] at h
  rw [Nat.ble_eq] at c1 c2
  have h4 := Nat.eq_of_beq_eq_true h
  have h5 := Nat.eq_of_beq_eq_true c3
  have e1 := encZ_eq_dotK h1 z
  have e2 := encZ_eq_dotK h2 z
  simp only [one_mul] at e1
  have hr := range_of_mask (U.map fun u => dotU (N + 2) u z) (dotK C.P z - dotK C.M z)
    (fun d hd => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
      have := abs_le.1 (abs_dotU_le (h3 u hu) z hz)
      omega) (by rw [e1]; omega) (by rw [List.length_map]; exact h5)
  have hr' : ∀ u ∈ U, 0 ≤ dotU (N + 2) u z ∧ dotU (N + 2) u z < 8 := fun u hu =>
    hr _ (List.mem_map_of_mem hu)
  refine ⟨hr', ?_⟩
  have h6 : dotK C.m z + y = dotK C.p z := h4
  have h7 := enc_eq_encZ (U.map fun u =>
    (bif FacetFamily.isDeg N Lp u then 0 else 1) * dotU (N + 2) u z) fun d hd => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
      have := hr' u hu
      cases FacetFamily.isDeg N Lp u <;> simp [this.1]
  rw [e2, List.map_map] at h7
  have h8 : (Int.toNat ∘ fun u => (bif FacetFamily.isDeg N Lp u then 0 else 1) *
      dotU (N + 2) u z) = fun u => dig N Lp u (dotU (N + 2) u z) := by
    funext u
    simp only [Function.comp, dig]
    cases FacetFamily.isDeg N Lp u <;> simp
  rw [h8] at h7
  omega

/-- The elements of two lists of the same length pass a check, one by one. -/
noncomputable def all2 {α β : Type} (f : α → β → Bool) (l : List α) : List β → Bool :=
  List.rec (motive := fun _ => List β → Bool)
    (List.rec (motive := fun _ => Bool) true fun _ _ _ => false)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false
      (fun b m _ => Bool.rec false (ih m) (f a b)) m) l

theorem all2_mem {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {m : List β},
    all2 f l m = true → ∀ a ∈ l, ∃ b ∈ m, f a b = true
  | [], _, _ => by simp
  | a :: l, [], h => by exact absurd h Bool.false_ne_true
  | a :: l, b :: m, h => by
    have h' : (Bool.rec false (all2 f l m) (f a b) : Bool) = true := h
    cases hf : f a b with
    | false => rw [hf] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hf] at h'
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hf⟩
      · obtain ⟨c, hc, h1⟩ := all2_mem h' x hx
        exact ⟨c, List.mem_cons_of_mem _ hc, h1⟩

theorem dotU_append {N : ℕ} {a : List ℕ} (ha : a.length = N) (u : List ℤ) (k : ℕ) :
    dotU (N + 2) u (a ++ [1, k]) = (k : ℤ) * lossW N u + rowNat N u a := by
  have h : ∀ i < N, (a ++ [1, k]).getD i 0 = a.getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ (by omega)
  have h1 : (a ++ [1, k]).getD N 0 = 1 := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp [ha]
  have h2 : (a ++ [1, k]).getD (N + 1) 0 = k := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp [ha]
  rw [dotU, Finset.sum_range_succ, Finset.sum_range_succ, h1, h2, rowNat, lossW,
    ← Fin.sum_univ_eq_sum_range (fun i => u.getD i 0 * ((a ++ [1, k]).getD i 0 : ℤ)) N,
    Finset.sum_congr rfl fun (i : Fin N) _ => by rw [h i i.2]]
  push_cast
  ring

/-- The check of the exponents of the face. -/
noncomputable def facesK (N : ℕ) (P M p m : List ℕ) (mk : ℕ) (A : List (List ℕ)) (As : List ℕ) :
    Bool :=
  all2 (fun a y => Bool.rec false (raiseOk P M p m mk (a ++ [nat_lit 1, nat_lit 0]) y)
    (Nat.beq a.length N)) A As

/-- `rowsOk` from the fast check. -/
theorem rowsOk_of {N Lp : ℕ} {U : List (List ℤ)} {C : Cols} (hC : C.ok N Lp U = true)
    {A : List (List ℕ)} {As : List ℕ} {nz : ℕ}
    (h : facesK N C.P C.M C.p C.m (mask U.length) A As = true)
    (hn : ((List.range U.length).all fun k =>
      !((nz >>> k) % 2 == 1) || decide ((U.getD k []).getD N 0 ≠ 0)) = true) :
    rowsOk N Lp U A nz As = true := by
  rw [rowsOk, hn, Bool.and_true]
  refine List.all_eq_true.2 fun a ha => ?_
  obtain ⟨y, hy, h1⟩ := all2_mem h a ha
  cases hl : Nat.beq a.length N with
  | false => simp [hl] at h1
  | true =>
  simp only [hl] at h1
  have hl := Nat.eq_of_beq_eq_true hl
  obtain ⟨h2, h3⟩ := raiseOk_sound hC (by simp [hl]) h1
  have h4 : ∀ u, dotU (N + 2) u (a ++ [1, 0]) = rowNat N u a := fun u => by
    rw [dotU_append hl]; simp
  simp only [h4] at h2 h3
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨h2, List.contains_iff_mem.2 (by rw [encR, ← h3]; exact hy)⟩

/-- The packed products of the entries of two lists. -/
noncomputable def codeK : List ℕ → List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => nat_lit 0) fun c _ ih z =>
    List.rec (motive := fun _ => ℕ) (nat_lit 0)
      (fun x z _ => Nat.add (Nat.mul c x) (Nat.mul (nat_lit 16) (ih z))) z

theorem codeK_eq : ∀ b e : List ℕ, codeK b e = enc (List.zipWith (· * ·) b e)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: b, x :: e => by
    rw [List.zipWith_cons_cons, enc, ← codeK_eq b e]
    rfl

theorem dotK_eq_sum : ∀ b e : List ℕ, dotK b e = (List.zipWith (· * ·) b e).sum
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: b, x :: e => by
    rw [List.zipWith_cons_cons, List.sum_cons, ← dotK_eq_sum b e]
    rfl

/-- The entries of a list at given positions, in the form for the kernel. -/
noncomputable def atK (gl e : List ℕ) : List ℕ := gl.map fun c => e.getD c (nat_lit 0)

/-- The check of all exponents; `bs` marks the variables off the face. -/
noncomputable def expsK (K : ℕ) (P M p m : List ℕ) (mk : ℕ) (gl bs : List ℕ) (E : List (List ℕ))
    (Es : List (ℕ × ℕ)) : Bool :=
  all2 (fun e y => Prod.rec (fun y1 y2 => Bool.rec false (Bool.rec false
    (force (dotK bs e) fun k => raiseOk P M p m mk (atK gl e ++ [nat_lit 1, k]) y2)
      (Nat.beq (codeK bs e) y1)) (Nat.beq e.length K)) y) E Es

/-- `expsOk` from the fast check. -/
theorem expsOk_of {N Lp K : ℕ} {U : List (List ℤ)} {C : Cols} (hC : C.ok N Lp U = true)
    {gl bs : List ℕ} {E : List (List ℕ)} {Es : List (ℕ × ℕ)} (hgl : gl.length = N)
    (hbs : bs = (List.range K).map fun c => bif gl.contains c then 0 else 1)
    (h : expsK K C.P C.M C.p C.m (mask U.length) gl bs E Es = true) :
    expsOk N Lp K U gl E Es = true := by
  refine List.all_eq_true.2 fun e he => ?_
  obtain ⟨⟨y1, y2⟩, hy, h1⟩ := all2_mem h e he
  cases hl : Nat.beq e.length K with
  | false => simp [hl] at h1
  | true =>
  cases hc : Nat.beq (codeK bs e) y1 with
  | false => simp [hl, hc] at h1
  | true =>
  simp only [hl, hc, force_eq'] at h1
  have hl := Nat.eq_of_beq_eq_true hl
  have hc := Nat.eq_of_beq_eq_true hc
  have hoff : List.zipWith (· * ·) bs e = offL K gl e := by
    refine List.ext_getElem (by simp [hbs, offL, hl]) fun i h2 h3 => ?_
    have hi : i < e.length := by simp [hbs] at h2; omega
    simp only [hbs, offL, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hi]
    cases gl.contains i <;> simp
  rw [codeK_eq, hoff] at hc
  rw [dotK_eq_sum, hoff] at h1
  have hs : (atK gl e ++ [1, (offL K gl e).sum]).sum ≤ 8 := by
    cases hb : Nat.ble (sumK (atK gl e ++ [1, (offL K gl e).sum])) 8 with
    | false => simp [raiseOk, hb] at h1
    | true => rwa [Nat.ble_eq, sumK_eq] at hb
  obtain ⟨h2, h3⟩ := raiseOk_sound hC (by simp [atK, hgl]) h1
  have h4 : ∀ u, dotU (N + 2) u (atK gl e ++ [1, (offL K gl e).sum]) = raiseL N K gl e u :=
    fun u => by rw [dotU_append (by simp [atK, hgl])]; rfl
  simp only [h4] at h2 h3
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨h2, fun d hd => ?_, ?_⟩
  · have := List.le_sum_of_mem hd
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs
    omega
  · rw [Bool.or_eq_true]
    right
    rw [List.contains_iff_mem, hc, ← h3]
    exact hy

end QED.DimReg.LineCont.Pack
