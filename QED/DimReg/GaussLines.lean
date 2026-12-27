/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFamily
public import QED.DimReg.GaussExist
import QED.DimReg.GaussSub
import QED.ChainProof.SetDWardParamGram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# The certificate of a set of lines on the mass shell

The lines of a Gaussian form have the squares of vectors `u i` of the momenta, whose last entry is
the coefficient of the external momentum, and constants `m i`. The external square is `-1`. A line
without the external momentum has any constant `0 ≤ m i`; a line with it is on the mass shell,
`m i = (u i last) ^ 2`.

The coefficients of the second polynomial are, up to a factorial, the numbers `coeff u m q` of the
tuples `q` of `L + 1` lines. `Signs` is the condition on their signs, for tuples of different
lines.

* `OnShell.lines`: the conditions `Lines`;
* `OnShell.family`: **the certificate `Family`** for any number of loop momenta and lines;
* `Signs.comp`, `OnShell.comp`: both conditions pass to subsets of the lines;
* `Signs.mono`: the condition on the signs passes to larger constants.
-/

@[expose] public section

open Matrix Finset QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop

namespace QED.DimReg.LineCone

variable {L N M : ℕ} (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ)

/-- The loop part of the vectors. -/
def loopPart (i : Fin N) (j : Fin L) : ℝ := u i j.castSucc

/-- The minor of the loop parts of a tuple of `L` lines. -/
noncomputable def minor (b : Fin L → Fin N) : ℝ := (of fun k => loopPart u (b k)).det

/-- The coefficient of a tuple of `L + 1` lines in the second polynomial, up to a factorial. -/
noncomputable def coeff (q : Fin (L + 1) → Fin N) : ℝ :=
  ∑ j, m (q j) * minor u (q ∘ j.succAbove) ^ 2 - (of fun k => u (q k)).det ^ 2

/-- A line with a positive constant and without the external momentum. -/
def IsHeavy (i : Fin N) : Prop := u i (Fin.last L) = 0 ∧ 0 < m i

/-- A line with the external momentum. -/
def IsElectron (i : Fin N) : Prop := u i (Fin.last L) ≠ 0

/-- **The kinds of the lines**: each has a loop momentum; without the external momentum
the constant is any number `0 ≤ m i`, with it the line is on the mass shell. -/
structure OnShell : Prop where
  loop : ∀ i, loopPart u i ≠ 0
  kind : ∀ i, (u i (Fin.last L) = 0 ∧ 0 ≤ m i) ∨ m i = u i (Fin.last L) ^ 2

/-- **The condition on the signs** of the coefficients of tuples of different lines. -/
def Signs : Prop := ∀ q : Fin (L + 1) → Fin N, Function.Injective q → 0 ≤ coeff u m q ∧
  ∀ j, IsHeavy u m (q j) → minor u (q ∘ j.succAbove) ≠ 0 → 0 < coeff u m q

variable {u m}

theorem isBase_iff {b : Fin L → Fin N} : IsBase (loopPart u) b ↔ minor u b ≠ 0 := Iff.rfl

theorem OnShell.mass_nonneg (h : OnShell u m) (i : Fin N) : 0 ≤ m i := by
  rcases h.kind i with h | h
  · exact h.2
  · rw [h]
    positivity

theorem OnShell.mass_pos (h : OnShell u m) {i : Fin N} (hi : IsElectron u i) : 0 < m i := by
  rcases h.kind i with h | h
  · exact absurd h.1 hi
  · rw [h]
    exact (sq_pos_iff.2 hi : 0 < u i (Fin.last L) ^ 2)

theorem coeff_of_not_injective {q : Fin (L + 1) → Fin N} (hq : ¬ Function.Injective q) :
    coeff u m q = ∑ j, m (q j) * minor u (q ∘ j.succAbove) ^ 2 := by
  obtain ⟨i, j, h, hij⟩ : ∃ i j, q i = q j ∧ i ≠ j := by
    simpa [Function.Injective] using hq
  have h1 : (of fun k => u (q k)).det = 0 :=
    det_zero_of_row_eq hij (by funext c; simp [h])
  rw [coeff, h1]
  ring

theorem OnShell.coeff_pos_of_not_injective (h : OnShell u m) {q : Fin (L + 1) → Fin N}
    (hq : ¬ Function.Injective q) (j : Fin (L + 1)) (hj : 0 < m (q j))
    (hb : minor u (q ∘ j.succAbove) ≠ 0) : 0 < coeff u m q := by
  rw [coeff_of_not_injective hq]
  exact sum_pos' (fun i _ => mul_nonneg (h.mass_nonneg _) (sq_nonneg _))
    ⟨j, mem_univ _, by positivity⟩

theorem OnShell.coeff_nonneg (h : OnShell u m) (hs : Signs u m) (q : Fin (L + 1) → Fin N) :
    0 ≤ coeff u m q := by
  by_cases hq : Function.Injective q
  · exact (hs q hq).1
  · rw [coeff_of_not_injective hq]
    exact sum_nonneg fun i _ => mul_nonneg (h.mass_nonneg _) (sq_nonneg _)

/-- The determinant of all momenta by the minors of the loop momenta. -/
theorem det_eq_sum_minor (q : Fin (L + 1) → Fin N) : (of fun k => u (q k)).det =
    ∑ j : Fin (L + 1), (-1) ^ (j + L : ℕ) * u (q j) (Fin.last L) * minor u (q ∘ j.succAbove) := by
  rw [det_succ_column _ (Fin.last L)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.val_last, of_apply, minor]
  congr 2
  ext a c
  simp [loopPart]

/-- **The exponents of the second polynomial** satisfy the conditions `Kinds`. -/
theorem OnShell.kinds (h : OnShell u m) (hs : Signs u m) :
    Kinds (loopPart u) (IsHeavy u m) (IsElectron u) fun q => 0 < coeff u m q where
  disj i h1 h2 := h2 h1.1
  heavy b hb i hi := by
    have hc : (Fin.cons i b : Fin (L + 1) → Fin N) ∘ (0 : Fin (L + 1)).succAbove = b := by
      funext k
      simp
    by_cases hq : Function.Injective (Fin.cons i b : Fin (L + 1) → Fin N)
    · exact (hs _ hq).2 0 hi (by rw [hc]; exact hb)
    · exact h.coeff_pos_of_not_injective hq 0 hi.2 (by rw [hc]; exact hb)
  shell b hb k hk := by
    have hc : (Fin.cons (b k) b : Fin (L + 1) → Fin N) ∘ (0 : Fin (L + 1)).succAbove = b := by
      funext k
      simp
    refine h.coeff_pos_of_not_injective (fun hq => ?_) 0 (h.mass_pos hk) (by rw [hc]; exact hb)
    exact absurd (hq (a₁ := 0) (a₂ := k.succ) (by simp)) (Fin.succ_ne_zero k).symm
  only q hq := by
    by_contra! hn
    have h0 (j : Fin (L + 1)) (hj : ¬ IsElectron u (q j)) :
        m (q j) * minor u (q ∘ j.succAbove) ^ 2 = 0 := by
      by_cases h1 : minor u (q ∘ j.succAbove) = 0
      · simp [h1]
      have h2 : ¬ IsHeavy u m (q j) := (hn j h1).1
      have h3 : u (q j) (Fin.last L) = 0 := not_not.1 hj
      have h4 : m (q j) = 0 := le_antisymm (not_lt.1 fun h' => h2 ⟨h3, h'⟩) (h.mass_nonneg _)
      rw [h4, zero_mul]
    have h5 : 0 < ∑ j, m (q j) * minor u (q ∘ j.succAbove) ^ 2 :=
      hq.trans_le (sub_le_self _ (sq_nonneg _))
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h5.ne'
    have he : IsElectron u (q j) := not_not.1 fun h' => hj (h0 j h')
    have hb : minor u (q ∘ j.succAbove) ≠ 0 := fun h' => hj (by simp [h'])
    have h6 (j' : Fin (L + 1)) (hne : j' ≠ j) :
        u (q j') (Fin.last L) = 0 ∨ minor u (q ∘ j'.succAbove) = 0 := by
      by_contra! h7
      exact (hn j hb).2 he j' hne h7.2 h7.1
    have h7 : (of fun k => u (q k)).det ^ 2 = m (q j) * minor u (q ∘ j.succAbove) ^ 2 := by
      rw [det_eq_sum_minor, sum_eq_single j (fun j' _ hne => by
        rcases h6 j' hne with h8 | h8 <;> simp [h8]) (by simp)]
      rcases h.kind (q j) with h8 | h8
      · exact absurd h8.1 he
      · rw [h8, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have h8 : ∑ j', m (q j') * minor u (q ∘ j'.succAbove) ^ 2 =
        m (q j) * minor u (q ∘ j.succAbove) ^ 2 := by
      refine sum_eq_single j (fun j' _ hne => ?_) (by simp)
      rcases h6 j' hne with h9 | h9
      · exact h0 j' (not_not.2 h9)
      · simp [h9]
    have hq' : 0 < coeff u m q := hq
    rw [coeff, h7, h8, sub_self] at hq'
    exact lt_irrefl _ hq'

/-! ### Subsets and larger constants -/

theorem OnShell.comp (h : OnShell u m) (f : Fin M → Fin N) : OnShell (u ∘ f) (m ∘ f) :=
  ⟨fun i => h.loop (f i), fun i => h.kind (f i)⟩

/-- **The condition on the signs passes to subsets.** -/
theorem Signs.comp (h : Signs u m) {f : Fin M → Fin N} (hf : Function.Injective f) :
    Signs (u ∘ f) (m ∘ f) := fun q hq => h (f ∘ q) (hf.comp hq)

/-- **The condition on the signs passes to larger constants** of the lines without the external
momentum. A constant `0` stays `0`. -/
theorem Signs.mono (h : Signs u m) {m' : Fin N → ℝ} (hm : ∀ i, m i ≤ m' i)
    (h0 : ∀ i, m i = 0 → m' i = 0) (h1 : ∀ i, 0 ≤ m i) : Signs u m' := fun q hq => by
  have h2 : coeff u m q ≤ coeff u m' q :=
    sub_le_sub_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)) _
  refine ⟨(h q hq).1.trans h2, fun j hj hb => ((h q hq).2 j ⟨hj.1, ?_⟩ hb).trans_le h2⟩
  exact (h1 _).lt_of_ne fun h3 => hj.2.ne' (h0 _ h3.symm)

/-! ### The two polynomials -/

theorem factorial_mul_det (A : Fin N → Fin M → ℝ) (x : Fin N → ℝ) :
    (M.factorial : ℝ) * (∑ i, x i • vecMulVec (A i) (A i)).det =
      ∑ q : Fin M → Fin N, (∏ k, x (q k)) * (of fun k => A (q k)).det ^ 2 := by
  have h := QED.ChainProof.SetDWard.sd_factorial_det_weightedGram x (of A) (of A)
  rw [Fintype.card_fin] at h
  have h1 : QED.ChainProof.SetDWard.sdWeightedGram x (of A) (of A) =
      ∑ i, x i • vecMulVec (A i) (A i) := by
    ext a c
    simp only [QED.ChainProof.SetDWard.sdWeightedGram, of_apply, Matrix.sum_apply,
      Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [← h1, h]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc, ← sq]
  rfl

/-- The second polynomial as a sum over tuples. -/
theorem factorial_mul_phi (x : Fin N → ℝ) :
    ((L + 1).factorial : ℝ) * ((∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det *
      ∑ i, x i * m i - (∑ i, x i • vecMulVec (u i) (u i)).det) =
        ∑ q : Fin (L + 1) → Fin N, (∏ k, x (q k)) * coeff u m q := by
  have h1 (j : Fin (L + 1)) :
      (L.factorial : ℝ) * ((∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det *
        ∑ i, x i * m i) = ∑ q : Fin (L + 1) → Fin N,
          (∏ k, x (q k)) * (m (q j) * minor u (q ∘ j.succAbove) ^ 2) := by
    rw [← mul_assoc, factorial_mul_det, mul_comm, sum_mul_sum, ← Fintype.sum_prod_type',
      ← (Fin.insertNthEquiv (fun _ => Fin N) j).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    have h2 : (Fin.insertNthEquiv (fun _ => Fin N) j p : Fin (L + 1) → Fin N) ∘ j.succAbove =
        p.2 := by
      funext k
      simp [Fin.insertNthEquiv]
    have h3 : (Fin.insertNthEquiv (fun _ => Fin N) j p : Fin (L + 1) → Fin N) j = p.1 := by
      simp [Fin.insertNthEquiv]
    rw [h2, h3, Fin.prod_univ_succAbove _ j, h3]
    have h4 (k : Fin L) : (Fin.insertNthEquiv (fun _ => Fin N) j p : Fin (L + 1) → Fin N)
        (j.succAbove k) = p.2 k := congrFun h2 k
    simp only [h4]
    rw [minor]
    ring
  rw [mul_sub, factorial_mul_det, Nat.factorial_succ]
  push_cast
  have h2 : ((L : ℝ) + 1) * (L.factorial * ((∑ i, x i • vecMulVec (loopPart u i)
      (loopPart u i)).det * ∑ i, x i * m i)) = ∑ q : Fin (L + 1) → Fin N, ∑ j,
        (∏ k, x (q k)) * (m (q j) * minor u (q ∘ j.succAbove) ^ 2) := by
    rw [sum_comm, ← sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [mul_assoc, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [coeff, mul_sub, mul_sum]

variable (u m) in
open Classical in
/-- The coefficient of an exponent in the sum of the two polynomials. -/
noncomputable def expCoeff (a : List ℕ) : ℝ :=
  (∑ b : Fin L → Fin N, if expL b = a then minor u b ^ 2 else 0) / L.factorial +
    (∑ q : Fin (L + 1) → Fin N, if expL q = a then coeff u m q else 0) / (L + 1).factorial

theorem expL_ne (b : Fin L → Fin N) (q : Fin (L + 1) → Fin N) : expL b ≠ expL q := fun h => by
  have h1 := sum_expL b
  rw [h, sum_expL] at h1
  omega

theorem OnShell.expCoeff_pos (h : OnShell u m) (hs : Signs u m) {t : List ℕ × ℕ}
    (ht : t ∈ allG (loopPart u) fun q => 0 < coeff u m q) : 0 < expCoeff u m t.1 := by
  classical
  have h1 (b : Fin L → Fin N) (_ : b ∈ univ) :
      0 ≤ if expL b = t.1 then minor u b ^ 2 else 0 := by
    split <;> positivity
  have h2 (q : Fin (L + 1) → Fin N) (_ : q ∈ univ) :
      0 ≤ if expL q = t.1 then coeff u m q else 0 := by
    split
    · exact h.coeff_nonneg hs q
    · exact le_rfl
  obtain ⟨⟨b, hb, h3⟩ | ⟨q, hq, h3⟩, -⟩ := mem_allG.1 ht
  · refine add_pos_of_pos_of_nonneg (div_pos (sum_pos' h1 ⟨b, mem_univ _, ?_⟩) (by positivity))
      (div_nonneg (sum_nonneg h2) (by positivity))
    rw [ite_eq_left h3]
    exact (sq_pos_iff.2 hb : 0 < minor u b ^ 2)
  · refine add_pos_of_nonneg_of_pos (div_nonneg (sum_nonneg h1) (by positivity))
      (div_pos (sum_pos' h2 ⟨q, mem_univ _, ?_⟩) (by positivity))
    rw [ite_eq_left h3]
    exact hq

theorem wEval_toN (c : List ℕ → ℝ) (T : Finset (List ℕ)) (x : Fin N → ℝ) :
    wEval c (toN T) x = ∑ a ∈ T, c a * mono a x := by
  rw [wEval, toN, List.map_map]
  exact sum_map_toList T _

open Classical in
theorem sum_exp (T : Finset (List ℕ)) (f : (Fin M → Fin N) → ℝ)
    (hT : ∀ q, f q ≠ 0 → expL q ∈ T) (x : Fin N → ℝ) :
    ∑ a ∈ T, (∑ q, if expL q = a then f q else 0) * mono a x = ∑ q, (∏ k, x (q k)) * f q := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : f q = 0
  · simp [hq]
  rw [sum_eq_single (expL q) (fun a _ ha => by rw [ite_eq_right ha.symm, zero_mul])
    fun h => absurd (hT q hq) h, ite_eq_left rfl, mono_expL, mul_comm]

theorem eval_termsU (x : Fin N → ℝ) : wEval (expCoeff u m) (toN (termsU (loopPart u))) x =
    (∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det := by
  classical
  have h1 : (L.factorial : ℝ) ≠ 0 := by positivity
  rw [wEval_toN, ← mul_right_inj' h1, factorial_mul_det]
  refine Eq.trans ?_ (sum_exp (termsU (loopPart u)) (fun b => minor u b ^ 2)
      (fun b hb => mem_termsU.2 ⟨b, fun h => hb (by
        rw [show minor u b = 0 from h]; simp), rfl⟩) x)
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := mem_termsU.1 ha
  rw [expCoeff, sum_eq_zero (s := univ) (f := fun q : Fin (L + 1) → Fin N => _) fun q _ =>
    ite_eq_right (expL_ne b q).symm, zero_div, add_zero]
  field_simp

theorem OnShell.eval_termsPhi (h : OnShell u m) (hs : Signs u m) (x : Fin N → ℝ) :
    wEval (expCoeff u m) (toN (termsPhi fun q => 0 < coeff u m q)) x =
      (∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det * ∑ i, x i * m i -
        (∑ i, x i • vecMulVec (u i) (u i)).det := by
  classical
  have h1 : ((L + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [wEval_toN, ← mul_right_inj' h1, factorial_mul_phi,
    ← sum_exp (termsPhi fun q => 0 < coeff u m q) (coeff u m)
      (fun q hq => mem_termsPhi.2 ⟨q, (h.coeff_nonneg hs q).lt_of_ne' hq, rfl⟩) x, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨q, -, rfl⟩ := mem_termsPhi.1 ha
  rw [expCoeff, sum_eq_zero (s := univ) (f := fun b : Fin L → Fin N => _) fun b _ =>
    ite_eq_right (expL_ne b q), zero_div, zero_add]
  field_simp

/-- The family of the lines with the coefficients of the two polynomials. -/
noncomputable def OnShell.weights (h : OnShell u m) (hs : Signs u m)
    (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u m) (IsElectron u)) : WeightFamily N where
  F := lineFamily (h.kinds hs) h0 h.loop hn
  c := expCoeff u m
  pos _ ht := h.expCoeff_pos hs ht

/-- The two parts of the family of the lines. -/
noncomputable def OnShell.split (h : OnShell u m) (hs : Signs u m)
    (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u m) (IsElectron u)) : (h.weights hs h0 hn).Split where
  toSplit := lineSplit (h.kinds hs) h0 h.loop hn

end QED.DimReg.LineCone

/-! ### The certificate -/

namespace QED.DimReg.GaussForm

open LineCone

variable {L K N : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {u : Fin N → Fin (L + 1) → ℝ}

theorem loopBlock_Q_extend (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (x : Fin N → ℝ) :
    loopBlock (E.Q (mellinZeroExtend g x)) =
      ∑ i, x i • vecMulVec (loopPart u i) (loopPart u i) := by
  rw [Q_extend]
  refine Matrix.ext fun a c => ?_
  simp [loopBlock, Matrix.sum_apply, hB, vecMulVec_apply, loopPart]

theorem det_loopBlock_pos (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    0 < (loopBlock (E.Q (mellinZeroExtend g x))).det := by
  obtain ⟨b, hb⟩ := h0
  have h1 : (0 : ℝ) < L.factorial := by positivity
  rw [loopBlock_Q_extend hB, ← mul_pos_iff_of_pos_left h1, factorial_mul_det]
  exact sum_pos' (fun q _ => mul_nonneg (prod_nonneg fun k _ => (hx _).le) (sq_nonneg _))
    ⟨b, mem_univ _, mul_pos (prod_pos fun k _ => hx _) (sq_pos_iff.2 hb)⟩

/-- Lines on the mass shell satisfy the conditions `Lines`. -/
theorem _root_.QED.DimReg.LineCone.OnShell.lines (h : OnShell u fun i => E.m (g i))
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) (s : ℝ) : E.Lines g s where
  symm := hE
  line i := ⟨u i, hB i, by
    by_contra! h1
    exact h.loop i (funext h1)⟩
  mass := h.mass_nonneg
  det := ⟨fun _ => 1, fun _ => one_pos, (det_loopBlock_pos hB h0 fun _ => one_pos).ne'⟩

theorem mul_schur_eq {m : Fin N → ℝ} (hE : ∀ h, (E.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (h0 : ∃ b, IsBase (loopPart u) b)
    {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (loopBlock (E.Q (mellinZeroExtend g x))).det *
      (∑ i, x i * m i + -1 * schur (E.Q (mellinZeroExtend g x))) =
        (∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det * ∑ i, x i * m i -
          (∑ i, x i • vecMulVec (u i) (u i)).det := by
  have h1 := (det_loopBlock_pos hB h0 (mem_orth.1 hx)).ne'
  have h2 := det_loopBlock_mul_schur (isSymm_Q hE (mellinZeroExtend g x)) h1
  have h3 : E.Q (mellinZeroExtend g x) = ∑ i, x i • vecMulVec (u i) (u i) := by
    rw [Q_extend]
    exact sum_congr rfl fun i _ => by rw [hB]
  rw [← loopBlock_Q_extend hB, ← h3, ← h2]
  ring

/-- **The certificate of a set of lines on the mass shell**, for any number of loop momenta and any
finite number of lines. The conditions are the kinds of the lines, the signs of the coefficients of
tuples of different lines, that the lines span the loop momenta, and `NonSplit`. -/
noncomputable def _root_.QED.DimReg.LineCone.OnShell.family (h : OnShell u fun i => E.m (g i))
    (hs : Signs u fun i => E.m (g i)) (hE : ∀ h, (E.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u fun i => E.m (g i)) (IsElectron u)) :
    E.Family g (-1) where
  W := h.weights hs h0 hn
  S := h.split hs h0 hn
  l_eq := rfl
  evalU x _ := by
    rw [loopBlock_Q_extend hB]
    exact (eval_termsU x).symm
  evalΦ _ hx := (mul_schur_eq hE hB h0 hx).trans (h.eval_termsPhi hs _).symm

end QED.DimReg.GaussForm

end
