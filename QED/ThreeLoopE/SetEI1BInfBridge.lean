/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordConst
public import QED.Polylog.MovingWordPackedFamily
public import QED.ThreeLoopE.SetEI1TabWB2Def

/-!
# Tables of side B at `s = ∞` and packed sums

`tabInf S G T g` is the regularized value of a table at `s = ∞`, with letters `S` (at `g`) and
`G`. `tabMatch` compares a table, term by term and in its order, with a packed sum; the constants
`ζ(2)`, `ζ(3)` are words at infinity in the letters `0`, `1`. `tabMatch_eval` is its soundness.
`atom_values` has the values of the words at infinity in the letters `0`, `1` up to length `4`.
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.HPL QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.I1BInf

/-- The regularized value of a table at `s = ∞`. -/
noncomputable def tabInf (S G : ℕ → ℝ) (T : List I1TabTerm) (g : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mwordInf (c.2.2.2.1.map S) *
    mword (c.2.2.2.2.map G) g).sum

/-- The digits of a number, with a bound for their number. -/
def digs (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % b :: digs b f (n / b)

theorem digs_eq {b : ℕ} (hb : 1 < b) (f n : ℕ) (h : n < b ^ f) : digs b f n = Nat.digits b n := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    simp [digs]
  | succ f ih =>
    unfold digs
    split_ifs with h0
    · simp [h0]
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h0), ih]
      exact Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at h)

/-- The constants as products of words at infinity; `o` is the index of the letter `1`. -/
def constW (o : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | 1 => [[0, o]]
  | 2 => [[0, o, o]]
  | _ => [[0, o], [0, o]]

theorem constW_prod {S : ℕ → ℝ} {o : ℕ} (h0 : S 0 = 0) (h1 : S o = 1) (k : ℕ) :
    ((constW o k).map fun w => mwordInf (w.map S)).prod = i1WB2Const k := by
  match k with
  | 0 => simp [constW, i1WB2Const]
  | 1 => simp [constW, i1WB2Const, h0, h1, mwordInf_c01]
  | 2 => simp [constW, i1WB2Const, h0, h1, mwordInf_c011]
  | _ + 3 => simp [constW, i1WB2Const, h0, h1, mwordInf_c01]; ring

/-- One term of the table is a term of the packed sum, over the denominator `q`. -/
noncomputable def keyOk (o : ℕ) (W : Table) (q : ℕ) (c : I1TabTerm) (key a b : ℕ) : Bool :=
  decide (c.2.1 ≠ 0 ∧ c.2.1 ∣ q ∧ (a : ℤ) - b = c.1 * (q / c.2.1 : ℕ) ∧
    key / 16777216 < 4096 ^ 6 ∧ digs 64 4 (key % 16777216) = c.2.2.2.2.map (· + 1) ∧
    ∀ i ∈ c.2.2.2.2, i < 3) &&
  ((digs 4096 6 (key / 16777216)).map fun id => dec 5 (W.code id)).isPerm
    (constW o c.2.2.1 ++ if c.2.2.2.1 = [] then [] else [c.2.2.2.1])

/-- The word in `s` consists of zeros. -/
def isZeros (v : List ℕ) : Bool := decide (v ≠ [] ∧ ∀ a ∈ v, a = 0)

/-- The packed sum lists the terms of the table in their order, without the words of zeros. -/
noncomputable def tabMatch (o : ℕ) (W : Table) (q : ℕ) : List I1TabTerm → Sum → Bool
  | [], .nil => true
  | [], .cons _ _ _ _ => false
  | c :: T, .nil => isZeros c.2.2.2.1 && tabMatch o W q T .nil
  | c :: T, .cons key a b t => if isZeros c.2.2.2.1 then
      tabMatch o W q T (.cons key a b t) else
      keyOk o W q c key a b && tabMatch o W q T t

variable {S G : ℕ → ℝ} {K : ℕ → ℝ → ℝ} {W : Table} {o q : ℕ} {g : ℝ}

theorem tabInf_cons (c : I1TabTerm) (T : List I1TabTerm) : tabInf S G (c :: T) g =
    (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mwordInf (c.2.2.2.1.map S) *
      mword (c.2.2.2.2.map G) g + tabInf S G T g := by simp [tabInf]

theorem tabInf_congr {S' : ℕ → ℝ} {T : List I1TabTerm}
    (h : ∀ c ∈ T, ∀ a ∈ c.2.2.2.1, S a = S' a) : tabInf S G T g = tabInf S' G T g := by
  unfold tabInf
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [List.map_congr_left (h c hc)]

theorem isZeros_inf (h0 : S 0 = 0) {v : List ℕ} (h : isZeros v = true) :
    mwordInf (v.map S) = 0 := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  refine mwordInf_zeros ?_ (by simpa using h1)
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  rw [h2 a ha, h0]

/-- The letters `0`, `1`, `2` of the words in `g` have the kernels `K`. -/
def KerOk (K : ℕ → ℝ → ℝ) (G : ℕ → ℝ) : Prop :=
  ∀ i < 3, (i = 0 ↔ G i = 0) ∧ ∀ t, K i t = (t + G i)⁻¹

theorem keyOk_val (h0 : S 0 = 0) (h1 : S o = 1) (hK : KerOk K G) {c : I1TabTerm} {key a b : ℕ}
    (h : keyOk o W q c key a b = true) :
    ((a : ℝ) - b) * keyVal (fun v => mwordK K 0 (v.map Nat.pred) g)
      (fun id => mwordInf ((dec 5 (W.code id)).map S)) key =
    q * ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mwordInf (c.2.2.2.1.map S) *
      mword (c.2.2.2.2.map G) g) := by
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨hd, ⟨m, rfl⟩, hab, hk, hw, hl⟩ := of_decide_eq_true h2
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hab
  have hab' : (a : ℝ) - b = c.1 * m := by exact_mod_cast hab
  have hd' : (c.2.1 : ℝ) ≠ 0 := by exact_mod_cast hd
  have e1 : keyWord (key % 16777216) = c.2.2.2.2.map (· + 1) := by
    rw [← hw, digs_eq (b := 64) (by norm_num) 4 _ (show key % 16777216 < 64 ^ 4 from
      (Nat.mod_lt _ (by norm_num)).trans_eq (by norm_num)), keyWord]
  have e2 : mwordK K 0 ((c.2.2.2.2.map (· + 1)).map Nat.pred) g =
      mword (c.2.2.2.2.map G) g := by
    rw [List.map_map, show Nat.pred ∘ (· + 1) = id from funext fun n => rfl, List.map_id]
    exact mwordK_eq_mword (fun i hi => (hK i (hl i hi)).1) (fun i hi => (hK i (hl i hi)).2) g
  have e3 : digitProd (fun id => mwordInf ((dec 5 (W.code id)).map S)) (key / 16777216) =
      i1WB2Const c.2.2.1 * mwordInf (c.2.2.2.1.map S) := by
    rw [digitProd, ← digs_eq (by norm_num) 6 _ hk]
    have h4 := ((List.isPerm_iff.1 h3).map fun w => mwordInf (w.map S)).prod_eq
    rw [List.map_map] at h4
    refine h4.trans ?_
    rw [List.map_append, List.prod_append, constW_prod h0 h1]
    split_ifs with hv
    · simp [hv]
    · simp
  rw [keyVal, e1, e2, e3, hab']
  push_cast
  field_simp

/-- **Soundness of `tabMatch`.** -/
theorem tabMatch_eval (h0 : S 0 = 0) (h1 : S o = 1) (hK : KerOk K G) {T : List I1TabTerm}
    {E : Sum} (h : tabMatch o W q T E = true) :
    E.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) g)
      fun id => mwordInf ((dec 5 (W.code id)).map S)) = q * tabInf S G T g := by
  induction T generalizing E with
  | nil =>
    cases E with
    | nil => simp [Sum.eval, tabInf]
    | cons => simp [tabMatch] at h
  | cons c T ih =>
    cases E with
    | nil =>
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h
      rw [ih h3, tabInf_cons, isZeros_inf h0 h2]
      ring
    | cons key a b t =>
      rw [tabMatch] at h
      split_ifs at h with hz
      · rw [ih h, tabInf_cons, isZeros_inf h0 hz]
        ring
      · obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h
        rw [Sum.eval, ih h3, keyOk_val h0 h1 hK h2, tabInf_cons]
        ring

/-- All constants of a target vanish. -/
def AllZero (A : ℕ → ℝ) : Target → Prop
  | .nil => True
  | .node _ m s n => m.eval (digitProd A) = 0 ∧ AllZero A s ∧ AllZero A n

theorem AllZero.value {A : ℕ → ℝ} {F : Target} (h : AllZero A F) (Z : List ℕ → ℝ) :
    F.value A Z = 0 := by
  induction F generalizing Z with
  | nil => rfl
  | node k m s n is ih =>
    rw [Target.value, h.1, is h.2.1, ih h.2.2]
    ring

/-! ### Words at infinity in the letters `0` and `1` -/

/-- The product of a word with the letter `1`, whose value is `0`. -/
theorem one_mul_inf (w : List ℝ) (hw : ∀ r ∈ w, 0 ≤ r) :
    ((shuffle [1] w).map mwordInf).sum = 0 := by
  rw [← mwordInf_mul [1] w (by simp) hw, mwordInf_c1, zero_mul]

theorem inf_three : mwordInf [1, 1, 1] = 0 ∧ mwordInf [1, 0, 1] = -2 * zeta3 ∧
    mwordInf [1, 0, 0] = 0 ∧ mwordInf [1, 1, 0] = zeta3 := by
  have a := one_mul_inf [1, 1] (by simp)
  have b := one_mul_inf [0, 1] (by simp)
  have c := one_mul_inf [0, 0] (by simp)
  have d := one_mul_inf [1, 0] (by simp)
  simp only [shuffle, shuffleAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, mwordInf_c011, mwordInf_c010, mwordInf_c001] at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem inf_four : mwordInf [1, 1, 1, 1] = 0 ∧ mwordInf [1, 0, 0, 0] = -7 * π ^ 4 / 360 ∧
    mwordInf [1, 0, 0, 1] = -π ^ 4 / 72 ∧ mwordInf [1, 0, 1, 0] = -π ^ 4 / 40 ∧
    mwordInf [1, 0, 1, 1] = -π ^ 4 / 30 ∧ mwordInf [1, 1, 0, 0] = 7 * π ^ 4 / 360 ∧
    mwordInf [1, 1, 0, 1] = π ^ 4 / 30 ∧ mwordInf [1, 1, 1, 0] = -π ^ 4 / 90 := by
  have a := one_mul_inf [1, 1, 1] (by simp)
  have b := one_mul_inf [0, 0, 0] (by simp)
  have c := one_mul_inf [0, 0, 1] (by simp)
  have d := one_mul_inf [0, 1, 0] (by simp)
  have e := one_mul_inf [0, 1, 1] (by simp)
  have f := one_mul_inf [1, 0, 0] (by simp)
  have h := one_mul_inf [1, 0, 1] (by simp)
  have k := one_mul_inf [1, 1, 0] (by simp)
  simp only [shuffle, shuffleAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, mwordInf_c0111,
    mwordInf_c0011, mwordInf_c0101, mwordInf_c0001, mwordInf_c0010,
    mwordInf_c0100, mwordInf_c0110] at a b c d e f h k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end QED.ThreeLoopE.I1BInf

end
