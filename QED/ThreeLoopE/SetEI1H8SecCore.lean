/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Second
public import QED.ThreeLoopE.SetEI1USlice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

/-!
# Sums of words at a second root: the common part

The sums `h8SecGt`, `h8SecLt` are written as formal sums `H8Sec.raw` of words at infinity with
numbered letters, times words in `s`. This file has what does not depend on the row: root tables
from lists (`table_ok`), kernels in `s` and `g` that are logarithmic derivatives of polynomials
with nonnegative coefficients (`kern_good`), and the value of the formal sum (`raw_value`).
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE.H8Sec

/-! ### Root tables from lists -/

/-- The entry of the letter `i` in a list of triples: letter, shifted letter, quotient. -/
def find : List (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | p :: l, i => bif Nat.beq p.1 i then p.2 else find l i

/-- The operations at the root with number `r`. -/
def table (r : ℕ) (l : List (ℕ × ℕ × ℕ)) : RootTable where
  root := r
  one := 1
  vanish i := Nat.beq (find l i).1 0
  zero i := Nat.beq i 0
  quot i := (find l i).2
  shift i := (find l i).1

variable {L : ℕ → ℝ} {r N : ℕ} {l : List (ℕ × ℕ × ℕ)}

theorem find_mem {i : ℕ} (h : i ∈ l.map (·.1)) : (i, find l i) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : p.1 = i
    · subst hp; simp [find]
    · have h1 : i ∈ l.map (·.1) := by simpa [Ne.symm hp] using h
      simp [find, hp, ih h1]

/-- The numbers of a list of triples are less than `N`. -/
def below (N : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool := l.all fun p => Nat.blt p.1 N && Nat.blt p.2.1 N

theorem table_ok (h0 : L 0 = 0) (h1 : L 1 = 1) (hN : ∀ i < N, i ≠ 0 → L i ≠ 0) (hr : 0 < L r)
    (hb : below N l = true) (hs : ∀ p ∈ l, L p.2.1 = L p.1 + L r)
    (hq : ∀ p ∈ l, p.2.1 = 0 ∨ L p.2.2 * L p.2.1 = L p.1) :
    (table r l).Ok L (l.map (·.1)) := by
  have hb' : ∀ p ∈ l, p.1 < N ∧ p.2.1 < N := by simpa [below] using hb
  have hz (i : ℕ) (hi : i < N) : i = 0 ↔ L i = 0 :=
    ⟨fun h => h ▸ h0, fun h => by_contra fun h' => hN i hi h' h⟩
  refine ⟨hr, h1, fun i hi => ?_, fun i hi => ?_, fun i hi hv => ?_⟩
  · have hm := find_mem hi
    have h := hs _ hm
    simp only [table, Nat.beq_eq, hz _ (hb' _ hm).2, h]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [table, Nat.beq_eq, hz _ (hb' _ (find_mem hi)).1]
  · have hm := find_mem hi
    have hne : (find l i).1 ≠ 0 := fun h => by simp [table, h] at hv
    have h := (hq _ hm).resolve_left hne
    have h2 := hN _ (hb' _ hm).2 hne
    have h3 := hs _ hm
    simp only [table] at h h2 h3 ⊢
    rw [← h, add_comm (L r), ← (by simpa [h] using h3 : L (find l i).1 = _ + L r)]
    field_simp

theorem table_shift {S : List ℕ} (hs : ∀ p ∈ l, L p.2.1 = L p.1 + L r)
    (hS : (l.all fun p => S.contains p.2.1) = true) : ∀ i ∈ l.map (·.1),
      (table r l).shift i ∈ S ∧ L ((table r l).shift i) = L i + L (table r l).root := fun i hi =>
  ⟨by simpa [table] using List.all_eq_true.1 hS _ (find_mem hi), hs _ (find_mem hi)⟩

/-! ### Fractions -/

theorem frac_add {a b c d e f : ℝ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : a * (d * f) = (c * f + e * d) * b) : a / b = c / d + e / f := by
  field_simp; linarith

theorem frac_mul {a b c d e f : ℝ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : a * c * f = e * (b * d)) : a / b * (c / d) = e / f := by
  field_simp; linarith

theorem frac_eq {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) : a / b = c / d := by
  field_simp; linarith

/-! ### Kernels -/

/-- The kernels `1 / (y + R k)` for `k < n`, then the logarithmic derivatives of the polynomials
in the list. -/
noncomputable def kern (R : ℕ → ℝ) (n : ℕ) (E : List (List ℝ)) (k : ℕ) (y : ℝ) : ℝ :=
  if k < n then (y + R k)⁻¹ else listPoly' (E.getD (k - n) [1]) y / listPoly (E.getD (k - n) [1]) y

theorem listPoly_pos {P : List ℝ} (h0 : 0 < P.headD 0) (h : ∀ a ∈ P, 0 ≤ a) {y : ℝ} (hy : 0 ≤ y) :
    0 < listPoly P y := by
  have h1 (Q : List ℝ) (hQ : ∀ a ∈ Q, 0 ≤ a) : 0 ≤ listPoly Q y := by
    induction Q with
    | nil => exact le_rfl
    | cons a Q ih =>
      exact add_nonneg (hQ a List.mem_cons_self)
        (mul_nonneg hy (ih fun b hb => hQ b (List.mem_cons_of_mem _ hb)))
  cases P with
  | nil => simp at h0
  | cons a P =>
    exact add_pos_of_pos_of_nonneg h0
      (mul_nonneg hy (h1 P fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem kern_good {R : ℕ → ℝ} {n : ℕ} {E : List (List ℝ)} (hn : 0 < n) (h0 : R 0 = 0)
    (hR : ∀ k < n, k ≠ 0 → 0 < R k) (hE : ∀ P ∈ E, 0 < P.headD 0 ∧ ∀ a ∈ P, 0 ≤ a) (B : ℝ) (k : ℕ) :
    MwordGood (kern R n E) 0 B k := by
  by_cases hk : k < n
  · have h : 0 ≤ R k := by
      rcases eq_or_ne k 0 with rfl | h
      · exact h0.ge
      · exact (hR k hk h).le
    have hg := mwordGood_real (B := B) (Or.inl h)
    have e : kern R n E k = fun y => (y + R k)⁻¹ := by funext y; rw [kern, ite_eq_left hk]
    refine ⟨fun h t => by subst h; simp [e, h0], ?_, fun hk0 b hb => ?_⟩
    · rw [e]; exact hg.cont
    · rw [e]; exact hg.bdd (hR k hk hk0).ne' b hb
  · have e : kern R n E k = fun y => listPoly' (E.getD (k - n) [1]) y /
        listPoly (E.getD (k - n) [1]) y := by funext y; rw [kern, ite_eq_right hk]
    have hP : 0 < (E.getD (k - n) [1]).headD 0 ∧ ∀ a ∈ E.getD (k - n) [1], 0 ≤ a := by
      rw [List.getD_eq_getElem?_getD]
      cases h : E[k - n]? with
      | none => simp
      | some P => exact hE P (List.mem_of_getElem? h)
    have hc : ContinuousOn (kern R n E k) (Ici 0) := by
      rw [e]
      exact (listPoly'_continuous _).continuousOn.div (continuous_iff_continuousAt.2 fun y =>
        (listPoly_hasDerivAt _ y).continuousAt).continuousOn
          fun y hy => (listPoly_pos hP.1 hP.2 hy).ne'
    refine ⟨fun h => absurd (h ▸ hn) hk, hc.mono fun y hy => hy.1.le, fun _ b _ => ?_⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
      (hc.mono fun y hy => hy.1)
    exact ⟨M, fun t ht => by simpa using hM t ⟨ht.1.le, ht.2⟩⟩

theorem kern_word {R : ℕ → ℝ} {n : ℕ} {E : List (List ℝ)} (h0 : R 0 = 0)
    (hR : ∀ k < n, k ≠ 0 → 0 < R k) {w : List ℕ} (hw : ∀ k ∈ w, k < n) (x : ℝ) :
    mwordK (kern R n E) 0 w x = mword (w.map R) x :=
  mwordK_eq_mword (fun k hk => ⟨fun h => h ▸ h0, fun h => by_contra fun h' =>
    (hR k (hw k hk) h').ne' h⟩) (fun k hk t => by rw [kern, ite_eq_left (hw k hk)]) x

/-! ### The formal sum of a row -/

/-- The number of the letter `k` of the words in `g`; `h` is the number of `1/2`. -/
def gCode (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => h

/-- The formal sum of the terms `T`. -/
def raw (h : ℕ) (G : RootTable) (V : List ℕ → WordSum) (T : List I1B1Term) : MwordSum :=
  T.flatMap fun c => slTerm c.1 c.2.2.2.1 (symMul (bif Nat.beq c.2.1 0 then [(1, [])] else
    [(1, [[0, 1]])]) (symMul (symPrune 1 (symAt G (c.2.2.2.2.map (gCode h)))) (V c.2.2.1)))

/-- The constants are `1` and `ζ(2)`, the words in `s` have letters less than `9`, the words in `u`
letters in `I`. -/
def okRow (I : List ℕ) (T : List I1B1Term) : Bool :=
  T.all fun c => Nat.ble c.2.1 1 && c.2.2.2.1.all (fun k => Nat.blt k 9) &&
    c.2.2.1.all fun i => I.contains i

/-- **The value of the formal sum.** -/
theorem raw_value {U S G : ℕ → ℝ} {E : List (List ℝ)} {s g : ℝ} {h : ℕ} {RG : RootTable}
    {V : List ℕ → WordSum} {X : List ℝ → ℝ} {I : List ℕ} {T : List I1B1Term} (h0 : L 0 = 0)
    (h1 : L 1 = 1) (hh : L h = 1 / 2) (hg : 0 < g) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hG2 : ∀ k, G (k + 2) = 1 / 2) (hRG : RG.Ok L [0, 1, h]) (hRg : L RG.root = g)
    (hS0 : S 0 = 0) (hS : ∀ k < 9, k ≠ 0 → 0 < S k) (hT : okRow I T = true)
    (hV : ∀ x, (∀ i ∈ x, i ∈ I) → symVal L (V x) = X (x.map U)) :
    value 0 L (fun y => mwordK (kern S 9 E) 0 y s) (raw h RG V T) =
      (T.map fun c => h8Coef S G s g c * X (c.2.2.1.map U)).sum := by
  simp only [raw, value, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc := List.all_eq_true.1 hT c hc
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq,
    List.contains_iff_mem] at hc
  obtain ⟨⟨hz, hs⟩, hu⟩ := hc
  refine (slTerm_value _ _ _).trans ?_
  have hG : G = fun k => L (gCode h k) := by
    funext k
    match k with
    | 0 => rw [hG0, gCode, h0]
    | 1 => rw [hG1, gCode, h1]
    | k + 2 => rw [hG2, show gCode h (k + 2) = h from rfl, hh]
  have hm : ∀ i ∈ c.2.2.2.2.map (gCode h), i ∈ [0, 1, h] := by
    refine List.forall_mem_map.2 fun k _ => ?_
    match k with
    | 0 | 1 | k + 2 => simp [gCode]
  have hp : ∀ r ∈ (c.2.2.2.2.map (gCode h)).map L, 0 ≤ r := by
    refine List.forall_mem_map.2 fun i hi => ?_
    have := hm i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp [h0, h1, hh]
  have hA := (symAt_value hRG hm).trans (mwordAt_of_nonneg (hRg.symm ▸ hg) hp)
  have hz' : symVal L (bif Nat.beq c.2.1 0 then [(1, [])] else [(1, [[0, 1]])]) =
      i1WB2Const c.2.1 := by
    generalize c.2.1 = z at hz
    interval_cases z <;> simp [symVal, i1WB2Const, h0, h1, mwordInf_c01]
  rw [symVal_mul, symVal_mul, symPrune_value h1, hA, hRg, hz', hV _ hu, kern_word hS0 hS hs,
    h8Coef, List.map_map, hG]
  simp only [Function.comp_def]
  ring

/-- The check of a row: expansion in `s` and then in `g`, with the constants `E` as the value. -/
def check (TS TG : MwordTable) (W : List (List ℕ)) (F : MwordSum) (E : MwordTarget) : Bool :=
  forceSum (collect F) fun F => mwordChain₂ TS TG W (slInput F) E

/-- The limit letters at `g = 0`. -/
noncomputable def lam : ℕ → ℝ
  | 0 => 0
  | 2 => 1 / 2
  | 3 => 2
  | _ => 1

theorem check_value {TS TG : MwordTable} {W : List (List ℕ)} {F : MwordSum} {E : MwordTarget}
    {c c' d d' K K' : ℕ → ℝ → ℝ} {s g : ℝ} (hs : 0 < s) (hg : 0 < g)
    (h₂ : MwordFamily TS (s + 1) 0 c c' K (d · g)) (h₃ : MwordFamily TG (g + 1) 0 d d' K' lam)
    (o₂ : TS.ok = true) (o₃ : TG.ok = true) (hW : W.Nodup) (h : check TS TG W F E = true) :
    value 0 (c · s) (fun y => mwordK K 0 y s) F = (E.map fun e => mwordK K 0 e.2.1 s *
      (poly 0 e.2.2.2 * keyValue lam (fun w => mwordK K' 0 w g) e.2.2.1)).sum := by
  rw [← mwordChain₂_sound h₂ h₃ o₂ o₃ ⟨hs, by linarith⟩ ⟨hg, by linarith⟩ hW
    ((forceSum_eq _ _).symm.trans h), slInput_value, collect_value]

/-- The value of a rational letter as a fraction of expanded polynomials. -/
macro "h8s_val" : tactic =>
  `(tactic| (simp only [RatLetter.val, RatLetter.num, RatLetter.den, listPoly]
             exact congrArg₂ (· / ·) (by ring) (by ring)))

/-- An equation between rational functions. -/
macro "h8s_eq" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ds,*]
             first | (norm_num; done) | (field_simp; done) | (field_simp; ring)))

/-- The numerator and the denominator of a letter are positive. -/
macro "h8s_pos" : tactic =>
  `(tactic| (simp only [RatLetter.num, RatLetter.den, listPoly]
             constructor <;> positivity))

/-- The leading term of a letter. -/
macro "h8s_lead" : tactic =>
  `(tactic| (simp only [List.headD_cons, lam]
             refine ⟨by positivity, by norm_num, ?_⟩
             first | trivial | (norm_num; done) |
               exact frac_eq (by positivity) (by positivity) (by ring)))

/-- The relation for one gap of a table. -/
macro "h8s_gap" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Int.cast_one, Int.cast_neg, Int.cast_ofNat]
             simp only [$ds,*, RatLetter.val, RatLetter.val', RatLetter.num, RatLetter.num',
               RatLetter.den, RatLetter.den', listPoly, listPoly', pow_zero, pow_one,
               Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.sub_self,
               Nat.zero_sub, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, sub_zero,
               zero_sub, sub_self, div_one, one_pow, zero_div]
             try first | ring1 | (field_simp; done) | (field_simp; ring)))

end QED.ThreeLoopE.H8Sec

end
