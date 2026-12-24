/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordInf
public import QED.Polylog.MovingWordSum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Values of formal sums of moving words

The value of a formal sum, the hypotheses under which a table describes a family of moving
letters, and the soundness of collection, products and comparison.
-/

@[expose] public section

open Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog

namespace MwordSum

/-- Value of a coefficient list at `s`. -/
noncomputable def poly (s : ℝ) (c : List ℤ) : ℝ := c.foldr (fun (a : ℤ) x => (a : ℝ) + s * x) 0

/-- Value of a key: `Y` evaluates the word in the current variable, an atom `w` is the
regularized value at infinity of the word with letters `Λ`. -/
noncomputable def keyValue (Λ : ℕ → ℝ) (Y : List ℕ → ℝ) (k : MwordKey) : ℝ :=
  Y (k.headD []) * (k.tail.map fun w => mwordInf (w.map Λ)).prod

/-- Value of a formal sum. -/
noncomputable def value (s : ℝ) (Λ : ℕ → ℝ) (Y : List ℕ → ℝ) (S : MwordSum) : ℝ :=
  (S.map fun p => poly s p.2 * keyValue Λ Y p.1).sum

end MwordSum

/-- The table describes the moving letters `c` (with derivatives `c'`) on `(0, B)`, with kernels
`K` in the current variable and limit letters `Λ`. -/
structure MwordFamily (T : MwordTable) (B s : ℝ) (c c' K : ℕ → ℝ → ℝ) (Λ : ℕ → ℝ) : Prop where
  /-- Letter `0` is the zero letter. -/
  zero : ∀ y, c 0 y = 0
  /-- Its derivative is `0`. -/
  zero' : ∀ y, c' 0 y = 0
  /-- The other letters are positive. -/
  pos : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ioo 0 B, 0 < c i y
  /-- Derivatives of the letters. -/
  deriv : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ioo 0 B, HasDerivAt (c i) (c' i y) y
  /-- The derivatives are continuous. -/
  cont : ∀ i, 0 < i → i < T.lead.length → ContinuousOn (c' i) (Ioo 0 B)
  /-- Every kernel is admissible, and letter `0` has kernel `y⁻¹`. -/
  good : ∀ k, MwordGood K 0 B k
  /-- Logarithmic derivatives of differences. -/
  gap : ∀ p ∈ T.gaps, ∀ y ∈ Ioo 0 B,
    (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum * (c p.1 y - c p.2.1 y) =
      c' p.1 y - c' p.2.1 y
  /-- Limit letter `0` is the zero letter. -/
  lim_zero : Λ 0 = 0
  /-- The limit letters of nonzero letters are positive. -/
  lim_pos : ∀ i, 0 < i → i < T.lead.length → 0 < Λ (T.leadOf i).2
  /-- Leading behaviour at the base point. -/
  lead : ∀ i, 0 < i → i < T.lead.length → ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0,
    |c i y - y ^ (T.leadOf i).1 * Λ (T.leadOf i).2| ≤ C * y ^ ((T.leadOf i).1 + 1)
  /-- Values of the tabulated atoms. -/
  atom : ∀ p ∈ T.atoms, mwordInf (p.1.map Λ) = p.2.value s Λ fun _ => 1

/-- Value of a sum of products: coefficient, words with moving letters at infinity, word in the
current variable. -/
noncomputable def MwordTable.inputValue (s : ℝ) (c K : ℕ → ℝ → ℝ) (F : MwordTable.Input)
    (y : ℝ) : ℝ :=
  (F.map fun q => MwordSum.poly s q.1 *
    ((q.2.1.map fun w => mwordInf (w.map (c · y))).prod * mwordK K 0 q.2.2 y)).sum

/-- Partial fractions for a pole against the first letter of a word. -/
noncomputable def mwordPoleStep (J : ℕ → ℝ) (m d : ℝ) : ℕ → ℝ
  | 0 => m
  | j + 1 => (mwordPoleStep J m d j - J j) / d

/-- Regularized values of `∫ (t + r) ^ (-(k + 1)) * mword w t` over `(0, ∞)`, for all `k`. -/
noncomputable def mwordPoles (r : ℝ) : List ℝ → ℕ → ℝ
  | [], 0 => mwordInf [r]
  | [], k + 1 => (r ^ (k + 1))⁻¹ / (k + 1)
  | c :: w, 0 => mwordInf (r :: c :: w)
  | c :: w, k + 1 => (if c = r then mwordPoles r w (k + 1) else
      mwordPoleStep (mwordPoles r w) (mwordInf (c :: w)) (r - c) (k + 1)) / (k + 1)

/-- Regularized value of `∫ (t + r) ^ (-(k + 1)) * mword w t` over `(0, ∞)`. -/
noncomputable def mwordPole (k : ℕ) (r : ℝ) (w : List ℝ) : ℝ := mwordPoles r w k

/-- The leading behaviour of a letter `y ^ e * d y` with `d` differentiable at `0`. -/
theorem mwordFamily_lead {f d : ℝ → ℝ} {e : ℤ} {d' ℓ : ℝ} (hd : HasDerivAt d d' 0)
    (h0 : d 0 = ℓ) (hf : ∀ᶠ y in 𝓝[>] (0 : ℝ), f y = y ^ e * d y) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |f y - y ^ e * ℓ| ≤ C * y ^ (e + 1) := by
  obtain ⟨C, hC⟩ := (hd.isBigO_sub).bound
  refine ⟨C, ?_⟩
  filter_upwards [hf, hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2 hy
  have hy : 0 < y := hy
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy] at h2
  rw [h1, ← mul_sub, abs_mul, abs_of_pos (zpow_pos hy e), zpow_add_one₀ hy.ne']
  calc
    _ ≤ y ^ e * (C * y) := mul_le_mul_of_nonneg_left h2 (zpow_pos hy e).le
    _ = _ := by ring

/-- Harmonic polylogarithms are words with the kernels of the harmonic letters. -/
theorem hpl_eq_mwordK (e : ℕ → Letter) (he : ∀ k, e k = Letter.zero ↔ k = 0) (w : List ℕ)
    (x : ℝ) : hpl (w.map e) x = mwordK (fun k => (e k).kernel) 0 w x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    have h : AllZero ((a :: w).map e) ↔ MwordZeros 0 (a :: w) := by
      simp only [AllZero, MwordZeros, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, he]
    by_cases hz : MwordZeros 0 (a :: w)
    · rw [mwordK_of_zeros hz, hpl_of_allZero (h.2 hz), List.length_map]
    · rw [mwordK_cons hz, List.map_cons, hpl_cons_of_not_allZero fun hh => hz (h.1 hh)]
      simp only [ih]

namespace MwordSum

section Force

variable {R : Type}

@[simp] theorem forceNat_eq (n : ℕ) (k : ℕ → R) : forceNat n k = k n := by cases n <;> rfl

@[simp] theorem forceInt_eq (a : ℤ) (k : ℤ → R) : forceInt a k = k a := by
  cases a <;> simp [forceInt]

theorem forceList_eq {α : Type} {f : α → (α → R) → R} (hf : ∀ a k, f a k = k a) (l : List α)
    (k : List α → R) : forceList f l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [forceList, hf, ih]

@[simp] theorem forceTerm_eq (p : MwordKey × List ℤ) (k : MwordKey × List ℤ → R) :
    forceTerm p k = k p := by
  rw [forceTerm, forceList_eq (forceList_eq forceNat_eq), forceList_eq forceInt_eq]

@[simp] theorem forceSum_eq (S : MwordSum) (k : MwordSum → R) : forceSum S k = k S :=
  forceList_eq forceTerm_eq S k

end Force

section Poly

variable (s : ℝ)

@[simp] theorem poly_nil : poly s [] = 0 := rfl

@[simp] theorem poly_cons (a : ℤ) (c : List ℤ) : poly s (a :: c) = a + s * poly s c := rfl

theorem poly_add (c d : List ℤ) : poly s (polyAdd c d) = poly s c + poly s d := by
  induction c generalizing d with
  | nil => simp [polyAdd]
  | cons a c ih =>
    cases d with
    | nil => simp [polyAdd]
    | cons b d =>
      simp only [polyAdd, poly_cons, ih, Int.cast_add]
      ring

theorem poly_map_mul (m : ℤ) (c : List ℤ) : poly s (c.map (m * ·)) = m * poly s c := by
  induction c with
  | nil => simp
  | cons a c ih =>
    simp only [List.map_cons, poly_cons, ih, Int.cast_mul]
    ring

theorem poly_mul (c d : List ℤ) : poly s (polyMul c d) = poly s c * poly s d := by
  induction c with
  | nil => simp [polyMul]
  | cons a c ih =>
    simp only [polyMul, poly_add, poly_map_mul, poly_cons, ih, Int.cast_zero]
    ring

theorem poly_of_zero {c : List ℤ} (h : polyZero c = true) : poly s c = 0 := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simp only [polyZero, Bool.and_eq_true] at h
    have ha : a = 0 := by
      rcases a with (_ | n) | n
      · rfl
      · exact absurd h.1 Bool.false_ne_true
      · exact absurd h.1 Bool.false_ne_true
    rw [poly_cons, ha, ih h.2]
    simp

end Poly

theorem cmpWord_eq {u v : List ℕ} (h : cmpWord u v = 0) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [cmpWord]
  | cons a u ih =>
    cases v with
    | nil => simp [cmpWord] at h
    | cons b v =>
      rw [cmpWord] at h
      cases hab : Nat.beq a b with
      | true =>
        rw [hab, Bool.cond_true] at h
        rw [Nat.eq_of_beq_eq_true hab, ih h]
      | false =>
        rw [hab, Bool.cond_false] at h
        cases hc : Nat.ble a b <;> rw [hc] at h <;> simp at h

theorem cmpKey_eq {u v : MwordKey} (h : cmpKey u v = 0) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [cmpKey]
  | cons a u ih =>
    cases v with
    | nil => simp [cmpKey] at h
    | cons b v =>
      rw [cmpKey] at h
      split at h
      · next hab => rw [cmpWord_eq hab, ih h]
      · simp at h

section Value

variable (s : ℝ) (Λ : ℕ → ℝ) (Y : List ℕ → ℝ)

@[simp] theorem value_nil : value s Λ Y [] = 0 := rfl

@[simp] theorem value_cons (p : MwordKey × List ℤ) (S : MwordSum) :
    value s Λ Y (p :: S) = poly s p.2 * keyValue Λ Y p.1 + value s Λ Y S := rfl

@[simp] theorem value_append (S T : MwordSum) :
    value s Λ Y (S ++ T) = value s Λ Y S + value s Λ Y T := by
  simp [value]

/-- Value of a search tree. -/
noncomputable def treeValue : Tree → ℝ
  | .nil => 0
  | .node l k c r => treeValue l + poly s c * keyValue Λ Y k + treeValue r

theorem ins_value {R : Type} (k : MwordKey) (c : List ℤ) (t : Tree) (f : Tree → R) :
    ∃ t', t.ins k c f = f t' ∧
      treeValue s Λ Y t' = treeValue s Λ Y t + poly s c * keyValue Λ Y k := by
  induction t generalizing f with
  | nil => exact ⟨_, rfl, by simp [treeValue]⟩
  | node l k' c' r ihl ihr =>
    rw [Tree.ins]
    split
    · next h =>
      refine ⟨_, forceList_eq forceInt_eq _ _, ?_⟩
      rw [cmpKey_eq h, treeValue, treeValue, poly_add]
      ring
    · obtain ⟨t', h, h'⟩ := ihl fun l => f (.node l k' c' r)
      exact ⟨_, h, by rw [treeValue, treeValue, h']; ring⟩
    · obtain ⟨t', h, h'⟩ := ihr fun r => f (.node l k' c' r)
      exact ⟨_, h, by rw [treeValue, treeValue, h']; ring⟩

theorem addSum_value (c : List ℤ) (S : MwordSum) (t : Tree) :
    treeValue s Λ Y (Tree.addSum c S t) = treeValue s Λ Y t + poly s c * value s Λ Y S := by
  induction S generalizing t with
  | nil => simp [Tree.addSum]
  | cons p S ih =>
    rw [Tree.addSum, forceTerm_eq]
    obtain ⟨t', h, h'⟩ := ins_value s Λ Y p.1 (polyMul c p.2) t (Tree.addSum c S)
    rw [h, ih, h', poly_mul, value_cons]
    ring

theorem toSum_value (t : Tree) (S : MwordSum) :
    value s Λ Y (t.toSum S) = treeValue s Λ Y t + value s Λ Y S := by
  induction t generalizing S with
  | nil => simp [Tree.toSum, treeValue]
  | node l k c r ihl ihr =>
    rw [Tree.toSum, ihl, treeValue]
    cases h : polyZero c with
    | true => rw [Bool.cond_true, ihr, poly_of_zero s h]; ring
    | false => rw [Bool.cond_false, value_cons, ihr]; ring

@[simp] theorem collect_value (S : MwordSum) :
    value s Λ Y (collect S) = value s Λ Y S := by
  rw [collect, forceSum_eq, id, toSum_value, addSum_value]
  simp [treeValue]

variable {s Λ Y} in
/-- **Soundness of the comparison.** -/
theorem value_eq_of_equal {S T : MwordSum} (h : equal S T = true) :
    value s Λ Y S = value s Λ Y T := by
  rw [equal] at h
  split at h
  · next h0 =>
    have := toSum_value s Λ Y (Tree.addSum [-1] T (Tree.addSum [1] S .nil)) []
    rw [h0, addSum_value, addSum_value] at this
    simp only [value_nil, treeValue, poly_cons, poly_nil] at this
    push_cast at this
    linarith
  · simp at h

/-- Evaluations of words that respect shuffle products. -/
structure Mult (Y : List ℕ → ℝ) : Prop where
  /-- The empty word has value `1`. -/
  one : Y [] = 1
  /-- Products are sums over shuffles. -/
  mul : ∀ u v, Y u * Y v = ((shuffle u v).map Y).sum

theorem insAtom_prod (F : List ℕ → ℝ) (a : List ℕ) (l : List (List ℕ)) :
    ((insAtom a l).map F).prod = F a * (l.map F).prod := by
  induction l with
  | nil => simp [insAtom]
  | cons b l ih =>
    rw [insAtom]
    cases Nat.beq (cmpWord a b) 2 with
    | true =>
      simp only [Bool.cond_true, List.map_cons, List.prod_cons, ih]
      ring
    | false => simp

variable {Y} in
theorem mul_value (hY : Mult Y) (S T : MwordSum) :
    value s Λ Y (mul S T) = value s Λ Y S * value s Λ Y T := by
  have h1 (p q : MwordKey × List ℤ) : value s Λ Y (mulTerm p q) =
      (poly s p.2 * keyValue Λ Y p.1) * (poly s q.2 * keyValue Λ Y q.1) := by
    have h2 (L : List (List ℕ)) (l : List (List ℕ)) (c : List ℤ) :
        value s Λ Y (L.map fun w => (w :: l, c)) =
          poly s c * ((L.map Y).sum * (l.map fun w => mwordInf (w.map Λ)).prod) := by
      induction L with
      | nil => simp
      | cons w L ih =>
        rw [List.map_cons, value_cons, ih, keyValue]
        simp only [List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons]
        ring
    have h3 (l m : List (List ℕ)) : ((l.foldr insAtom m).map fun w => mwordInf (w.map Λ)).prod =
        (l.map fun w => mwordInf (w.map Λ)).prod * (m.map fun w => mwordInf (w.map Λ)).prod := by
      induction l with
      | nil => simp
      | cons a l ih => rw [List.foldr_cons, insAtom_prod, ih, List.map_cons, List.prod_cons,
          mul_assoc]
    rw [mulTerm, h2, h3, ← hY.mul, poly_mul, keyValue, keyValue]
    ring
  have h4 (p : MwordKey × List ℤ) (T : MwordSum) : value s Λ Y (T.flatMap (mulTerm p)) =
      (poly s p.2 * keyValue Λ Y p.1) * value s Λ Y T := by
    induction T with
    | nil => simp
    | cons q T ih => rw [List.flatMap_cons, value_append, h1, ih, value_cons]; ring
  rw [mul, collect_value, mulAll]
  induction S with
  | nil => simp
  | cons p S ih => rw [List.flatMap_cons, value_append, h4, ih, value_cons]; ring

variable {Y} in
theorem one_value (hY : Mult Y) : value s Λ Y one = 1 := by
  simp [one, keyValue, hY.one]

end Value

end MwordSum

/-- Words in the current variable respect shuffle products. -/
theorem mwordK_mult {K : ℕ → ℝ → ℝ} {B y : ℝ} (hK : ∀ k, MwordGood K 0 B k)
    (hy : y ∈ Ioo 0 B) : MwordSum.Mult fun w => mwordK K 0 w y :=
  ⟨mwordK_nil K 0 y, fun u v => mwordK_mul u v (fun k _ => hK k) (fun k _ => hK k) y hy⟩

/-- The regularized values at the base point respect shuffle products. -/
theorem mword_mult_zero : MwordSum.Mult fun w => if w = [] then 1 else 0 := by
  refine ⟨by simp, fun u v => ?_⟩
  by_cases h : u = [] ∧ v = []
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h0 : (if u = [] then (1 : ℝ) else 0) * (if v = [] then 1 else 0) = 0 := by
      by_cases hu : u = []
      · rw [ite_eq_right fun hv => h ⟨hu, hv⟩, mul_zero]
      · rw [ite_eq_right hu, zero_mul]
    rw [h0, List.sum_eq_zero]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine ite_eq_right fun h1 => ?_
    have := length_of_mem_shuffle hw
    rw [h1, List.length_nil] at this
    exact h ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩

end QED.Polylog

end
