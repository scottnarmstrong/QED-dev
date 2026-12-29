/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussDeriv
public import QED.DimReg.GaussLineZero
public import QED.DimReg.LinePole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lines below the threshold

The lines have the squares of vectors `u i` of the momenta and constants `m i ≥ 0`, and the square
of the external momentum is `s`. `Below u Hv m s` says that the coefficients of the second
polynomial are not negative, and that the coefficient of a tuple of `L + 1` lines is positive
exactly if the tuple contains a line with a positive constant whose removal leaves a base. So the
exponents depend only on the set `Hv` of the lines with a positive constant. A line with the
external momentum is then like any other massive line.

* `Below.of_signs`: **the conditions hold below the threshold**, for the constants `c i M` and the
  external square `s` with `M > 0` and `M + s > 0`, if the condition on the signs holds on the mass
  shell, where `M = 1` and `s = -1`;
* `Below.family`: the certificate `Family` for the external square `s`;
* `Below.valued`: every label has a value, for irrational `d`;
* `Below.val_zero`: the labels with the value `0`;
* `exists_jet_below`: **the labels as integrals of a family**, for constants and an external square
  that are affine in a parameter;
* `isBigO_val_below`: **the value of a label is `O((d - 4) ^ (-L))`**, for `d → 4` and locally
  uniformly in the parameter;
* `hasDerivAt_val_square`: **the derivative in the external square**.
-/

@[expose] public section

open Filter Topology Asymptotics Matrix Finset
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.LineCont.FacetPole QED.DimReg.DilVal
open QED.DimReg.ThreeLoop

namespace QED.DimReg.LineCone

variable {L N M : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {Hv : Fin N → Prop} {m : Fin N → ℝ} {s : ℝ}

/-! ### The coefficients -/

/-- The coefficient of a tuple of `L + 1` lines in the second polynomial for the external square
`s`, up to a factorial. -/
noncomputable def coeffS (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (s : ℝ)
    (q : Fin (L + 1) → Fin N) : ℝ :=
  ∑ j, m (q j) * minor u (q ∘ j.succAbove) ^ 2 + s * (of fun k => u (q k)).det ^ 2

/-- The exponents of the second polynomial: one line has a positive constant, and the others are a
base. -/
def HeavyTuple (u : Fin N → Fin (L + 1) → ℝ) (Hv : Fin N → Prop) (q : Fin (L + 1) → Fin N) :
    Prop := ∃ j, Hv (q j) ∧ minor u (q ∘ j.succAbove) ≠ 0

variable (u Hv m s) in
/-- **Lines below the threshold**: each has a loop momentum, `Hv` are the lines with a positive
constant, and the coefficients of the second polynomial are positive for the tuples `HeavyTuple`
and `0` for the others. -/
structure Below : Prop where
  loop : ∀ i, loopPart u i ≠ 0
  nonneg : ∀ i, 0 ≤ m i
  heavy : ∀ i, 0 < m i ↔ Hv i
  pos : ∀ q, HeavyTuple u Hv q → 0 < coeffS u m s q
  zero : ∀ q, ¬ HeavyTuple u Hv q → coeffS u m s q = 0

/-- The tuples `HeavyTuple` satisfy the conditions `Kinds`, with the lines `Hv` as massive lines and
with no electron lines. -/
theorem kinds_heavy (u : Fin N → Fin (L + 1) → ℝ) (Hv : Fin N → Prop) :
    Kinds (loopPart u) Hv (fun _ => False) (HeavyTuple u Hv) where
  disj _ _ h := h
  heavy b hb i hi := ⟨0, hi, by
    have h : (Fin.cons i b : Fin (L + 1) → Fin N) ∘ (0 : Fin (L + 1)).succAbove = b := by
      funext k
      simp
    rw [h]
    exact hb⟩
  shell _ _ _ h := h.elim
  only _ hq := hq.imp fun _ h => ⟨h.2, .inl h.1⟩

/-- If the constants `c` are not negative and satisfy the condition on the signs, then the squared
determinant of a tuple of `L + 1` lines is at most the sum of the constants times the squared
minors. -/
theorem det_sq_le {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : Signs u c)
    (q : Fin (L + 1) → Fin N) : (of fun k => u (q k)).det ^ 2 ≤
      ∑ j, c (q j) * minor u (q ∘ j.succAbove) ^ 2 := by
  by_cases hq : Function.Injective q
  · exact sub_nonneg.1 (hs q hq).1
  · have h := coeff_of_not_injective (u := u) (m := c) hq
    rw [coeff, sub_eq_self] at h
    rw [h]
    exact sum_nonneg fun j _ => mul_nonneg (hc _) (sq_nonneg _)

/-- **Below the threshold.** The constants are `c i M`, and `M > 0`, `M + s > 0`. The condition on
the signs is the one on the mass shell, for the constants `c i` and the external square `-1`. -/
theorem Below.of_signs {c : Fin N → ℝ} (hu : ∀ i, loopPart u i ≠ 0) (hc : ∀ i, 0 ≤ c i)
    (hs : Signs u c) {M s : ℝ} (hM : 0 < M) (hMs : 0 < M + s) :
    Below u (fun i => 0 < c i) (fun i => c i * M) s := by
  have h0 (q : Fin (L + 1) → Fin N) : coeffS u (fun i => c i * M) s q =
      M * ∑ j, c (q j) * minor u (q ∘ j.succAbove) ^ 2 + s * (of fun k => u (q k)).det ^ 2 := by
    rw [coeffS, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have h1 (q : Fin (L + 1) → Fin N) (j : Fin (L + 1)) :
      0 ≤ c (q j) * minor u (q ∘ j.succAbove) ^ 2 := mul_nonneg (hc _) (sq_nonneg _)
  refine ⟨hu, fun i => mul_nonneg (hc i) hM.le, fun i => mul_pos_iff_of_pos_right hM,
    fun q ⟨j, h2, h3⟩ => ?_, fun q hq => ?_⟩
  · have h4 : 0 < ∑ j, c (q j) * minor u (q ∘ j.succAbove) ^ 2 :=
      sum_pos' (fun j _ => h1 q j) ⟨j, mem_univ _, by positivity⟩
    have h5 := det_sq_le hc hs q
    have h6 := sq_nonneg (of fun k => u (q k)).det
    rw [h0]
    generalize (of fun k => u (q k)).det ^ 2 = D at h5 h6 ⊢
    generalize ∑ j, c (q j) * minor u (q ∘ j.succAbove) ^ 2 = S at h4 h5 ⊢
    rcases le_total 0 s with h | h
    · have := mul_pos hM h4
      have := mul_nonneg h h6
      linarith
    · have := mul_pos hMs h4
      have := mul_le_mul_of_nonpos_left h5 h
      linarith
  · have h2 : ∑ j, c (q j) * minor u (q ∘ j.succAbove) ^ 2 = 0 := sum_eq_zero fun j _ => by
      rcases (hc (q j)).eq_or_lt with h3 | h3
      · rw [← h3, zero_mul]
      · have : minor u (q ∘ j.succAbove) = 0 := by_contra fun h => hq ⟨j, h3, h⟩
        rw [this]
        ring
    have h3 := det_sq_le hc hs q
    rw [h2] at h3
    rw [h0, h2, le_antisymm h3 (sq_nonneg _)]
    ring

/-- For lines below the threshold, the coefficients of the second polynomial are not negative. -/
theorem Below.coeff_nonneg (h : Below u Hv m s) (q : Fin (L + 1) → Fin N) :
    0 ≤ coeffS u m s q := by
  by_cases hq : HeavyTuple u Hv q
  exacts [(h.pos q hq).le, (h.zero q hq).ge]

/-- Lines taken by any map from lines below the threshold are again below the threshold. -/
theorem Below.comp (h : Below u Hv m s) (f : Fin M → Fin N) :
    Below (u ∘ f) (Hv ∘ f) (m ∘ f) s :=
  ⟨fun i => h.loop (f i), fun i => h.nonneg (f i), fun i => h.heavy (f i),
    fun q hq => h.pos (f ∘ q) hq, fun q hq => h.zero (f ∘ q) hq⟩

/-- `coeffS` is `coeff` plus `1 + s` times the squared determinant of the tuple. -/
theorem coeffS_eq (q : Fin (L + 1) → Fin N) :
    coeffS u m s q = coeff u m q + (1 + s) * (of fun k => u (q k)).det ^ 2 := by
  rw [coeffS, coeff]
  ring

/-- The coefficients are affine in the constants and in the external square. -/
theorem coeffS_affine (u : Fin N → Fin (L + 1) → ℝ) (a b : Fin N → ℝ) (s₀ s₁ t : ℝ)
    (q : Fin (L + 1) → Fin N) : coeffS u (fun i => a i + b i * t) (s₀ + s₁ * t) q =
      coeffS u a s₀ q + coeffS u b s₁ q * t := by
  simp only [coeffS, add_mul, sum_add_distrib, sum_mul]
  have h : ∑ j, b (q j) * t * minor u (q ∘ j.succAbove) ^ 2 =
      ∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2 * t := sum_congr rfl fun j _ => by ring
  rw [h]
  ring

/-! ### The two polynomials -/

variable (u m s) in
open Classical in
/-- The coefficient of an exponent in the sum of the two polynomials. -/
noncomputable def expCoeffS (a : List ℕ) : ℝ :=
  (∑ b : Fin L → Fin N, if expL b = a then minor u b ^ 2 else 0) / L.factorial +
    (∑ q : Fin (L + 1) → Fin N, if expL q = a then coeffS u m s q else 0) / (L + 1).factorial

open Classical in
/-- For constants `a + b t` and the external square `s₀ + s₁ t`, the coefficient of an exponent is
an affine function of `t`. -/
theorem expCoeffS_affine (u : Fin N → Fin (L + 1) → ℝ) (a b : Fin N → ℝ) (s₀ s₁ t : ℝ)
    (e : List ℕ) : expCoeffS u (fun i => a i + b i * t) (s₀ + s₁ * t) e = expCoeffS u a s₀ e +
      (∑ q : Fin (L + 1) → Fin N, if expL q = e then coeffS u b s₁ q else 0) /
        (L + 1).factorial * t := by
  have h (q : Fin (L + 1) → Fin N) :
      (if expL q = e then coeffS u (fun i => a i + b i * t) (s₀ + s₁ * t) q else 0) =
        (if expL q = e then coeffS u a s₀ q else 0) +
          (if expL q = e then coeffS u b s₁ q else 0) * t := by
    split
    · exact coeffS_affine u a b s₀ s₁ t q
    · simp
  simp only [expCoeffS, h, sum_add_distrib, ← sum_mul]
  ring

/-- For lines below the threshold, the coefficient of every exponent of the two polynomials is
positive. -/
theorem Below.expCoeff_pos (h : Below u Hv m s) {t : List ℕ × ℕ}
    (ht : t ∈ allG (loopPart u) (HeavyTuple u Hv)) : 0 < expCoeffS u m s t.1 := by
  classical
  have h1 (b : Fin L → Fin N) (_ : b ∈ univ) :
      0 ≤ if expL b = t.1 then minor u b ^ 2 else 0 := by
    split <;> positivity
  have h2 (q : Fin (L + 1) → Fin N) (_ : q ∈ univ) :
      0 ≤ if expL q = t.1 then coeffS u m s q else 0 := by
    split
    · exact h.coeff_nonneg q
    · exact le_rfl
  obtain ⟨⟨b, hb, h3⟩ | ⟨q, hq, h3⟩, -⟩ := mem_allG.1 ht
  · refine add_pos_of_pos_of_nonneg (div_pos (sum_pos' h1 ⟨b, mem_univ _, ?_⟩) (by positivity))
      (div_nonneg (sum_nonneg h2) (by positivity))
    rw [ite_eq_left h3]
    exact (sq_pos_iff.2 hb : 0 < minor u b ^ 2)
  · refine add_pos_of_nonneg_of_pos (div_nonneg (sum_nonneg h1) (by positivity))
      (div_pos (sum_pos' h2 ⟨q, mem_univ _, ?_⟩) (by positivity))
    rw [ite_eq_left h3]
    exact h.pos q hq

/-- The first polynomial with the coefficients `expCoeffS` is the determinant of the weighted sum of
the squares of the loop parts. -/
theorem eval_termsU_below (x : Fin N → ℝ) :
    wEval (expCoeffS u m s) (toN (termsU (loopPart u))) x =
      (∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det := by
  classical
  rw [← eval_termsU (m := m), wEval_toN, wEval_toN]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := mem_termsU.1 ha
  rw [expCoeffS, expCoeff,
    sum_eq_zero (s := univ) (f := fun q : Fin (L + 1) → Fin N => ite _ (coeffS u m s q) _)
      fun q _ => ite_eq_right (expL_ne b q).symm,
    sum_eq_zero (s := univ) (f := fun q : Fin (L + 1) → Fin N => ite _ (coeff u m q) _)
      fun q _ => ite_eq_right (expL_ne b q).symm]

/-- The second polynomial for the external square `s` as a sum over tuples. -/
theorem factorial_mul_phiS (x : Fin N → ℝ) :
    ((L + 1).factorial : ℝ) * ((∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det *
      ∑ i, x i * m i + s * (∑ i, x i • vecMulVec (u i) (u i)).det) =
        ∑ q : Fin (L + 1) → Fin N, (∏ k, x (q k)) * coeffS u m s q := by
  have h1 := factorial_mul_phi (u := u) (m := m) x
  have h2 := factorial_mul_det u x
  simp only [coeffS_eq, mul_add, sum_add_distrib]
  rw [← h1]
  have h3 : ∑ q : Fin (L + 1) → Fin N, (∏ k, x (q k)) * ((1 + s) *
      (of fun k => u (q k)).det ^ 2) = (1 + s) * ∑ q : Fin (L + 1) → Fin N,
        (∏ k, x (q k)) * (of fun k => u (q k)).det ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  rw [h3, ← h2]
  ring

/-- The second polynomial with the coefficients `expCoeffS` is the determinant of the loop block
times the weighted sum of the constants, plus `s` times the determinant of the full form. -/
theorem Below.eval_termsPhi (h : Below u Hv m s) (x : Fin N → ℝ) :
    wEval (expCoeffS u m s) (toN (termsPhi (HeavyTuple u Hv))) x =
      (∑ i, x i • vecMulVec (loopPart u i) (loopPart u i)).det * ∑ i, x i * m i +
        s * (∑ i, x i • vecMulVec (u i) (u i)).det := by
  classical
  have h1 : ((L + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [wEval_toN, ← mul_right_inj' h1, factorial_mul_phiS,
    ← sum_exp (termsPhi (HeavyTuple u Hv)) (coeffS u m s)
      (fun q hq => mem_termsPhi.2 ⟨q, not_not.1 fun h' => hq (h.zero q h'), rfl⟩) x, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨q, -, rfl⟩ := mem_termsPhi.1 ha
  rw [expCoeffS, sum_eq_zero (s := univ) (f := fun b : Fin L → Fin N => _) fun b _ =>
    ite_eq_right (expL_ne b q), zero_div, zero_add]
  field_simp

/-- The family of the lines with the coefficients of the two polynomials. The exponents and the rows
depend only on `u` and `Hv`. -/
noncomputable def Below.weights (h : Below u Hv m s) (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) Hv fun _ => False) : WeightFamily N where
  F := lineFamily (kinds_heavy u Hv) h0 h.loop hn
  c := expCoeffS u m s
  pos _ ht := h.expCoeff_pos ht

/-- The two parts of the family of the lines. -/
noncomputable def Below.split (h : Below u Hv m s) (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) Hv fun _ => False) : (h.weights h0 hn).Split where
  toSplit := lineSplit (kinds_heavy u Hv) h0 h.loop hn

end QED.DimReg.LineCone

/-! ### The certificate -/

namespace QED.DimReg.GaussForm

open MvPolynomial QED.DimReg.F3cJet QED.DimReg.PolyJet QED.DimReg.LineCone
open QED.DimReg.LineCont.JetBound
open QED.DimReg.ThreeLoop (mellinZeroExtend)

variable {L K N M : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {u : Fin N → Fin (L + 1) → ℝ}
  {Hv : Fin N → Prop} {s d : ℝ}

/-- Lines below the threshold satisfy the conditions `Lines`, for any external square. -/
theorem _root_.QED.DimReg.LineCone.Below.lines {s' : ℝ} (h : Below u Hv (fun i => E.m (g i)) s')
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) (s : ℝ) : E.Lines g s where
  symm := hE
  line i := ⟨u i, hB i, by
    by_contra! h1
    exact h.loop i (funext h1)⟩
  mass := h.nonneg
  det := ⟨fun _ => 1, fun _ => one_pos, (det_loopBlock_pos hB h0 fun _ => one_pos).ne'⟩

/-- **The certificate of a set of lines below the threshold**, for any number of loop momenta and
any finite number of lines. -/
noncomputable def _root_.QED.DimReg.LineCone.Below.family (h : Below u Hv (fun i => E.m (g i)) s)
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) (hn : NonSplit (loopPart u) Hv fun _ => False) :
    E.Family g s where
  W := h.weights h0 hn
  S := h.split h0 hn
  l_eq := rfl
  evalU x _ := by
    rw [loopBlock_Q_extend hB]
    exact (eval_termsU_below x).symm
  evalΦ x hx := by
    have h1 := (det_loopBlock_pos hB h0 (mem_orth.1 hx)).ne'
    have h2 := det_loopBlock_mul_schur (isSymm_Q hE (mellinZeroExtend g x)) h1
    have h3 : E.Q (mellinZeroExtend g x) = ∑ i, x i • vecMulVec (u i) (u i) := by
      rw [Q_extend]
      exact sum_congr rfl fun i _ => by rw [hB]
    refine Eq.trans ?_ (h.eval_termsPhi x).symm
    rw [← loopBlock_Q_extend hB, ← h3, ← h2]
    ring

/-- **The value `0` in the excluded case**: if `NonSplit` fails, then each label has the value
`0`. -/
theorem _root_.QED.DimReg.LineCone.Below.isVal_zero (hd : Irr d)
    (h : Below u Hv (fun i => E.m (g i)) s) (hu : ∀ i, ¬ Hv i → u i (Fin.last L) = 0)
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) (hn : ¬ NonSplit (loopPart u) Hv fun _ => False)
    (n : Fin K → ℤ) : E.IsVal g d s n 0 := by
  rw [NonSplit] at hn
  push Not at hn
  obtain ⟨S, ⟨i, hi⟩, hS, h1⟩ := hn
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (h.loop i)
  have hr : 1 ≤ cnt b' S := one_le_cnt (k := k) (by rwa [hk])
  refine isVal_zero_of_split hd hE hB ⟨b, hb⟩ (S := S) (r := cnt b' S) (fun j hj => ?_)
    (Nat.one_le_iff_ne_zero.1 hr) (fun c hc => le_antisymm (h1 _ _ hb' hc)
      (h1 _ _ hc hb')) n
  have h2 : ¬ Hv j := (hS j hj).1
  exact ⟨hu j h2, le_antisymm (not_lt.1 fun h3 => h2 ((h.heavy j).1 h3)) (h.nonneg j)⟩

/-- **Every label of lines below the threshold has a value**, for irrational `d` and with any
numerators, if the lines span the loop momenta. -/
theorem _root_.QED.DimReg.LineCone.Below.valued (hd : Irr d)
    (h : Below u Hv (fun i => E.m (g i)) s) (hu : ∀ i, ¬ Hv i → u i (Fin.last L) = 0)
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) : E.Valued g d s := by
  by_cases hn : NonSplit (loopPart u) Hv fun _ => False
  · exact (h.family hE hB h0 hn).valued (h.lines hE hB h0 s) hd
  · exact fun n _ => ⟨0, h.isVal_zero hd hu hE hB h0 hn n⟩

/-- **The value `0` from the bases**: the lines outside `p` have powers at most `0`. If there is a
base in `p`, then `S` is a set of photons, and each base in `p` contains the same number `r ≠ 0` of
its lines. -/
theorem _root_.QED.DimReg.LineCone.Below.val_zero (hd : Irr d) (hd0 : 0 < d)
    (h : Below u Hv (fun i => E.m (g i)) s)
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) {n : Fin K → ℤ} (p : Finset (Fin N)) (hn : Off g n)
    (hp : ∀ i ∉ p, n (g i) ≤ 0) {S : Finset (Fin N)}
    (hS : (∃ b, IsBase (loopPart u) b ∧ ∀ k, b k ∈ p) → ∃ r ≠ 0,
      (∀ i ∈ S, u i (Fin.last L) = 0 ∧ E.m (g i) = 0) ∧
        ∀ b, IsBase (loopPart u) b → (∀ k, b k ∈ p) → cnt b S = r) : E.val g d s n = 0 := by
  classical
  let f : Fin p.card ↪ Fin N := (p.orderEmbOfFin rfl).toEmbedding
  have hf (i : Fin p.card) : f i ∈ p := p.orderEmbOfFin_mem rfl i
  have hf' (i : Fin N) (hi : i ∈ p) : ∃ j, f j = i := by
    have h1 : i ∈ Set.range (p.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact h1
  by_cases h1 : ∃ b, IsBase (loopPart (u ∘ f)) b
  · obtain ⟨b, hb⟩ := h1
    obtain ⟨r, hr, hph, hc⟩ := hS ⟨f ∘ b, hb, fun k => hf _⟩
    have hB' (i : Fin p.card) : E.B ((f.trans g) i) = vecMulVec ((u ∘ f) i) ((u ∘ f) i) :=
      hB (f i)
    have hn' : ∀ b ∉ Set.range (f.trans g), n b ≤ 0 := fun b hb => by
      by_cases h2 : b ∈ Set.range g
      · obtain ⟨i, rfl⟩ := h2
        refine hp i fun hi => hb ?_
        obtain ⟨j, rfl⟩ := hf' i hi
        exact ⟨j, rfl⟩
      · exact hn b h2
    refine val_eq_zero hn fun v hv => ?_
    have hl' : E.Lines (f.trans g) s :=
      Below.lines (u := u ∘ f) (g := f.trans g) (h.comp f) hE hB' ⟨b, hb⟩ s
    have h2 := hv.sub hd0 hl' hn' (h.lines hE hB h0 s) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩)
    refine h2.unique hn' (isVal_zero_of_split (u := u ∘ f) (S := Finset.univ.filter fun i => f i ∈
      S) hd hE hB' ⟨b, hb⟩ (fun i hi => hph _ (Finset.mem_filter.1 hi).2) hr (fun c hc' => ?_) n)
    rw [← hc (f ∘ c) hc' fun k => hf _, cnt_eq_sum, cnt_eq_sum]
    simp
  · obtain ⟨v, h2, h3⟩ : ∃ v : Fin L → ℝ, (∀ i, loopPart (u ∘ f) i ⬝ᵥ v = 0) ∧ v ≠ 0 := by
      by_contra! h2
      exact h1 (exists_isBase_of_span h2)
    refine val_zero_of_dir hd hd0 (h.lines hE hB h0 s) hn (w := loopVec v)
      (by rw [loopVec, Fin.snoc_last]) (fun h4 => h3 (funext fun j => ?_)) fun i hi => ?_
    · have h5 := congrFun h4 j.castSucc
      rwa [loopVec, Fin.snoc_castSucc] at h5
    · obtain ⟨j, rfl⟩ := hf' i (by
        by_contra h5
        exact absurd hi (not_lt.2 (hp i h5)))
      have h4 : u (f j) ⬝ᵥ loopVec v = 0 := (dotProduct_loopVec _ _).trans (h2 j)
      rw [hB, vecMulVec_mulVec, h4]
      simp

/-! ### Constants and an external square that are affine in a parameter -/

/-- For constants `a + b t` and the external square `s₀ + s₁ t`, the sum of the two polynomials is
its value at `t = 0` plus `t` times a fixed polynomial. -/
theorem total_affineS (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a b : Fin K → ℝ)
    (s₀ s₁ t : ℝ) : total (affineForm B a b t).polyU ((affineForm B a b t).phi (s₀ + s₁ * t)) =
      total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s₀) + C (t : ℂ) *
        MvPolynomial.map Complex.ofRealHom ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h +
          C s₁ * (affineForm B a b 0).polyV) := by
  have h1 := total_affine B a b (s₀ + s₁ * t) t
  have h2 : (affineForm B a b 0).phi (s₀ + s₁ * t) =
      (affineForm B a b 0).phi s₀ + C t * (C s₁ * (affineForm B a b 0).polyV) := by
    rw [phi, phi, C_add, C_mul]
    ring
  rw [h1, h2, total, total]
  simp only [map_add, map_mul, map_C, Complex.ofRealHom_eq_coe]
  ring

/-- Each exponent of the sum of the two polynomials at `t` is an exponent of this sum at `t = 0` or
of the coefficient of `t`. -/
theorem support_total_affineS (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (a b : Fin K → ℝ) (s₀ s₁ t : ℝ) {β : Fin K →₀ ℕ}
    (h : β ∈ (total (affineForm B a b t).polyU
      ((affineForm B a b t).phi (s₀ + s₁ * t))).support) :
    β ∈ (total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s₀)).support ∨
      β ∈ (MvPolynomial.map Complex.ofRealHom ((affineForm B a b 0).polyU *
        ∑ h, C (b h) * X h + C s₁ * (affineForm B a b 0).polyV)).support := by
  classical
  rw [total_affineS] at h
  refine (mem_union.1 (support_add h)).imp_right fun h => ?_
  rw [mem_support_iff, coeff_C_mul] at h
  exact mem_support_iff.2 (right_ne_zero_of_mul h)

/-- The data for the numerators, for constants and an external square that are affine in a bounded
parameter. -/
noncomputable def belowJet {F : FacetFamily N} {Ω : Type*} {l : Filter Ω}
    (A : WeightFamily.Params F l) (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (a b : Fin K → ℝ) (s₀ s₁ : ℝ) (g : Fin N ↪ Fin K) (T : Ω → ℝ)
    (hT : (fun x => (T x : ℂ)) =O[l] fun _ => (1 : ℂ))
    (hf : ∀ x z, eval (mellinZeroExtend g z) (affineForm B a b (T x)).polyU +
      eval (mellinZeroExtend g z) ((affineForm B a b (T x)).phi (s₀ + s₁ * T x)) = (A.fam x).g z) :
    JetParams A K where
  g := g
  P x := total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi (s₀ + s₁ * T x))
  face x z := by rw [eval_total, hf]
  bdd := by
    have h1 : Bdd l fun x => (C (T x : ℂ) : MvPolynomial (Fin K) ℂ) := fun α => by
      classical
      simp only [coeff_C]
      split
      · exact hT
      · exact isBigO_zero _ l
    rw [funext fun x => total_affineS B a b s₀ s₁ (T x)]
    exact (bdd_const _).add (h1.mul (bdd_const _))
  E := ((total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s₀)).support.toList ++
    (MvPolynomial.map Complex.ofRealHom
      ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h +
        C s₁ * (affineForm B a b 0).polyV)).support.toList).map
        fun β : Fin K →₀ ℕ => List.ofFn fun i => β i
  exps x β hβ := by
    refine ⟨List.ofFn fun i => β i, List.mem_map.2 ⟨β, ?_, rfl⟩, funext fun i => ?_⟩
    · rw [List.mem_append, mem_toList, mem_toList]
      exact support_total_affineS B a b s₀ s₁ (T x) hβ
    · simp [exF, List.getD_eq_getElem?_getD]

/-! ### The labels as integrals -/

/-- **The labels of lines below the threshold as integrals of a family.** `g₀` are all lines, and
the labels `n` are positive on the lines `g` and at most `0` on the other variables. The constants
are `a + b t` and the external square is `s₀ + s₁ t`; the conditions hold for all `t` with `R t`, a
property that holds near `t₀`. The lines `g` span the loop momenta, and no photons split off. For
`d → 4` along dimensions that are not rational, and for `t` near `t₀`, the values are those of the
family of the lines `g`. Its coefficients, and the polynomial in all variables, are affine in
`t`. -/
theorem exists_jet_below {B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {a b : Fin K → ℝ}
    {s₀ s₁ : ℝ} {g₀ : Fin M ↪ Fin K} {g : Fin N ↪ Fin K} (hg : Set.range g ⊆ Set.range g₀)
    (hB : ∀ i, B (g i) = vecMulVec (u i) (u i)) {R : ℝ → Prop} {t₀ : ℝ} (hR₀ : R t₀)
    (hR : ∀ᶠ t in 𝓝 t₀, R t)
    (ho : ∀ t, R t → Below u Hv (fun i => a (g i) + b (g i) * t) (s₀ + s₁ * t))
    (h0 : ∃ b, IsBase (loopPart u) b) (hn : NonSplit (loopPart u) Hv fun _ => False)
    (hl : ∀ t, R t → (affineForm B a b t).Lines g₀ (s₀ + s₁ * t))
    (hv : ∀ d t : ℝ, Irr d → R t → (affineForm B a b t).Valued g₀ d (s₀ + s₁ * t))
    {l : Filter ℝ} (hl4 : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ (A : WeightFamily.Params (lineFamily (kinds_heavy u Hv) h0 (ho t₀ hR₀).loop hn) (l ×ˢ 𝓝 t₀))
        (J : JetParams A K), J.g = g ∧ (∀ x, A.y x = x.1) ∧
      (∀ e : List ℕ, ∃ α β : ℝ, ∀ᶠ x in l ×ˢ 𝓝 t₀, A.c x e = α + β * x.2) ∧
      (∃ P₀ P₁ : MvPolynomial (Fin K) ℂ, ∀ᶠ x in l ×ˢ 𝓝 t₀, J.P x = P₀ + C (x.2 : ℂ) * P₁) ∧
      (∀ x, ∃ t, R t ∧ J.P x = total (affineForm B a b t).polyU
        ((affineForm B a b t).phi (s₀ + s₁ * t))) ∧
      ∀ n : Fin K → ℤ, (∀ i, 1 ≤ n (g i)) → (∀ b ∉ Set.range g, n b ≤ 0) →
        (fun x : ℝ × ℝ => (affineForm B a b x.2).val g₀ x.1 (s₀ + s₁ * x.2) n) =ᶠ[l ×ˢ 𝓝 t₀]
          J.jetJ n := by
  classical
  set F := lineFamily (kinds_heavy u Hv) h0 (ho t₀ hR₀).loop hn with hF
  let α : List ℕ → ℝ := expCoeffS u (fun i => a (g i)) s₀
  let β : List ℕ → ℝ := fun e => (∑ q : Fin (L + 1) → Fin N, if expL q = e then
    coeffS u (fun i => b (g i)) s₁ q else 0) / (L + 1).factorial
  have hc (t : ℝ) (e : List ℕ) :
      expCoeffS u (fun i => a (g i) + b (g i) * t) (s₀ + s₁ * t) e = α e + β e * t :=
    expCoeffS_affine u (fun i => a (g i)) (fun i => b (g i)) s₀ s₁ t e
  have hpos (t : ℝ) (ht : R t) : ∀ e ∈ F.G, 0 < α e.1 + β e.1 * t := fun e he => by
    rw [← hc]
    exact (ho t ht).expCoeff_pos he
  obtain ⟨δ, C', hδ, hC, h5⟩ := GaussCert.exists_bounds F.coeff_pos (hpos t₀ hR₀)
  -- the parameters
  let T : ℝ × ℝ → ℝ := fun x => if R x.2 then x.2 else t₀
  have hT (x : ℝ × ℝ) : R (T x) := by
    simp only [T]
    split
    · assumption
    · exact hR₀
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 4) := tendsto_fst.mono_right hl4
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  have hT1 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, T x = x.2 := by
    filter_upwards [hsnd.eventually hR] with x hx
    exact ite_eq_left hx
  have h6 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, ∀ e ∈ F.G, δ * e.2 ≤ α e.1 + β e.1 * T x ∧
      α e.1 + β e.1 * T x ≤ C' * e.2 := by
    filter_upwards [hsnd.eventually h5, hT1] with x hx hx'
    rwa [hx']
  let A : WeightFamily.Params F (l ×ˢ 𝓝 t₀) :=
    { c := fun x e => α e + β e * T x
      pos := fun x => hpos _ (hT x)
      y := fun x => (x.1 : ℂ)
      tendsto := by
        have := (Complex.continuous_ofReal.tendsto 4).comp hd
        rwa [Complex.ofReal_ofNat] at this
      irr := tendsto_fst.eventually hi
      δ := δ
      C := C'
      δ_pos := hδ
      C_pos := hC
      lower := h6.mono fun x hx e he => (hx e he).1
      upper := h6.mono fun x hx e he => (hx e he).2 }
  have hTO : (fun x => (T x : ℂ)) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
    have h7 : Tendsto (fun x : ℝ × ℝ => ((x.2 : ℝ) : ℂ)) (l ×ˢ 𝓝 t₀) (𝓝 (t₀ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto t₀).comp hsnd
    exact (h7.isBigO_one ℂ).congr' (hT1.mono fun x hx => by beta_reduce; rw [hx]) .rfl
  -- the two polynomials on the lines `g`
  have hU (t : ℝ) (z : Fin N → ℝ) : eval (mellinZeroExtend g z) (affineForm B a b t).polyU =
      (∑ i, z i • vecMulVec (loopPart u i) (loopPart u i)).det := by
    rw [eval_polyU, loopBlock_Q_extend (E := affineForm B a b t) hB]
  have hΦ (t : ℝ) (ht : R t) (z : Fin N → ℝ) :
      eval (mellinZeroExtend g z) ((affineForm B a b t).phi (s₀ + s₁ * t)) =
        wEval (fun e => α e + β e * t) (toN (termsPhi (HeavyTuple u Hv))) z := by
    rw [← funext (hc t), (ho t ht).eval_termsPhi, eval_phi, hU, eval_polyV, Q_extend]
    have h7 : ∑ h, (affineForm B a b t).m h * mellinZeroExtend g z h =
        ∑ i, z i * (a (g i) + b (g i) * t) := by
      exact (sum_congr rfl fun h _ => mul_comm _ _).trans
        (sum_extend_mul (g := g) z (affineForm B a b t).m)
    have h8 : ∑ i, z i • (affineForm B a b t).B (g i) = ∑ i, z i • vecMulVec (u i) (u i) :=
      sum_congr rfl fun i _ => by rw [show (affineForm B a b t).B (g i) = _ from hB i]
    rw [h7, h8]
  let J := belowJet A B a b s₀ s₁ g T hTO fun x z => by
    rw [hΦ _ (hT x), hU,
      ← eval_termsU_below (m := fun i => a (g i) + b (g i) * T x) (s := s₀ + s₁ * T x),
      funext (hc (T x))]
    simp only [wEval, ← List.sum_append, ← List.map_append]
    rfl
  refine ⟨A, J, rfl, fun x => rfl, fun e => ⟨α e, β e, ?_⟩,
    ⟨total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s₀),
      MvPolynomial.map Complex.ofRealHom ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h +
        C s₁ * (affineForm B a b 0).polyV), ?_⟩,
    fun x => ⟨T x, hT x, rfl⟩, fun n hn1 hoff => ?_⟩
  · filter_upwards [hT1] with x hx
    change α e + β e * T x = _
    rw [hx]
  · filter_upwards [hT1] with x hx
    change total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi (s₀ + s₁ * T x)) = _
    rw [hx, total_affineS]
  filter_upwards [hT1, tendsto_fst.eventually hi,
    hd.eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num))] with x hx1 hx2 hx3
  have hx : R x.2 := hx1 ▸ hT x
  refine val_eq_jetJ J hg (hl x.2 hx) (hv x.1 x.2 hx2 hx) (face_of_signs (fun z hz => ?_)
    fun z hz => ?_) rfl (degree_total_le _ _) hx3 hx2 rfl ?_ hn1 hoff
  · change 0 < eval (mellinZeroExtend g z) (affineForm B a b x.2).polyU
    rw [eval_polyU]
    exact det_loopBlock_pos (E := affineForm B a b x.2) hB h0 (mem_orth.1 hz)
  · change 0 ≤ eval (mellinZeroExtend g z) ((affineForm B a b x.2).phi (s₀ + s₁ * x.2))
    rw [hΦ _ hx, wEval]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (mul_pos (hpos x.2 hx e (List.mem_append_right _ he))
      (Sector.mono_pos _ (mem_orth.1 hz))).le
  · change total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi (s₀ + s₁ * T x)) = _
    rw [hx1]

/-- The rows of a family of lines below the threshold whose slacks vanish have at most the rank
`L`; so the values are `O((d - 4) ^ (-L))` for `d → 4` along dimensions that are not rational,
locally uniformly in the parameter. The conditions are those of `exists_jet_below`. -/
theorem isBigO_val_below {B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {a b : Fin K → ℝ}
    {s₀ s₁ : ℝ} {g₀ : Fin M ↪ Fin K} {g : Fin N ↪ Fin K} (hg : Set.range g ⊆ Set.range g₀)
    (hB : ∀ i, B (g i) = vecMulVec (u i) (u i)) {R : ℝ → Prop} {t₀ : ℝ} (hR₀ : R t₀)
    (hR : ∀ᶠ t in 𝓝 t₀, R t)
    (ho : ∀ t, R t → Below u Hv (fun i => a (g i) + b (g i) * t) (s₀ + s₁ * t))
    (h0 : ∃ b, IsBase (loopPart u) b) (hn : NonSplit (loopPart u) Hv fun _ => False)
    (hl : ∀ t, R t → (affineForm B a b t).Lines g₀ (s₀ + s₁ * t))
    (hv : ∀ d t : ℝ, Irr d → R t → (affineForm B a b t).Valued g₀ d (s₀ + s₁ * t))
    {n : Fin K → ℤ} (hn1 : ∀ i, 1 ≤ n (g i)) (hoff : ∀ b ∉ Set.range g, n b ≤ 0)
    {l : Filter ℝ} (hl4 : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    (fun x : ℝ × ℝ => (affineForm B a b x.2).val g₀ x.1 (s₀ + s₁ * x.2) n) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ L := by
  obtain ⟨A, J, hJ, hy, -, -, -, h⟩ :=
    exists_jet_below hg hB hR₀ hR ho h0 hn hl hv hl4 hi
  refine (J.isBigO_jetJ_of_bound (fun m j hm => A.isBigO_normJ_of_rank
    (lineFamily_rank _ _ _ _) hm j) (n := n) (by rwa [hJ])).congr' (h n hn1 hoff).symm ?_
  exact .of_forall fun x => by beta_reduce; rw [hy]

/-! ### The derivative in the external square -/

/-- The change of the momenta that multiplies all of them by the same factor. -/
theorem move_one : E.Move 1 (fun h b => if h = b then 2 else 0) 0
    fun h => -(2 * E.m h) where
  last j := Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'
  form h := by
    rw [Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul]
    simp [ite_smul, two_smul]
  mass h := by simp

/-- **The derivative of a value in the external square** `σ₀ + σ t`, at a point where it is not `0`,
for lines below the threshold. -/
theorem hasDerivAt_val_square {R : ℝ → Prop} {σ₀ σ t : ℝ} (hd : Irr d) (h0 : 0 < d)
    (h : ∀ t, R t → Below u Hv (fun i => E.m (g i)) (σ₀ + σ * t)) (hR : ∀ᶠ s in 𝓝 t, R s)
    (hs : σ₀ + σ * t ≠ 0) (hu : ∀ i, ¬ Hv i → u i (Fin.last L) = 0) (hE : ∀ h, (E.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (hb : ∃ b, IsBase (loopPart u) b)
    {n : Fin K → ℤ} (hn : Off g n) :
    HasDerivAt (fun t => E.val g d (σ₀ + σ * t) n) ((σ : ℂ) / (2 * ((σ₀ + σ * t : ℝ) : ℂ)) *
      ((L * d - 2 * ∑ v, (n v : ℂ)) * E.val g d (σ₀ + σ * t) n +
        2 * ∑ v, (E.m v : ℂ) * n v * E.val g d (σ₀ + σ * t) (n + Pi.single v 1))) t := by
  have hRt : R t := hR.self_of_nhds
  by_cases hS : NonSplit (loopPart u) Hv fun _ => False
  swap
  · have h1 (s : ℝ) (hs : R s) (n : Fin K → ℤ) (hn : Off g n) : E.val g d (σ₀ + σ * s) n = 0 :=
      ((h s hs).isVal_zero hd hu hE hB hb hS n).val_eq hn
    rw [h1 t hRt n hn, sum_eq_zero (s := univ) (f := fun v => (E.m v : ℂ) * n v * _) fun v _ => ?_,
      mul_zero, mul_zero, add_zero, mul_zero]
    · refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hR] with s hs using h1 s hs n hn
    · by_cases hv : n v = 0
      · simp [hv]
      rw [h1 t hRt _ fun a ha => ?_, mul_zero]
      have h2 := hn a ha
      by_cases hav : a = v
      · subst hav
        rw [Pi.add_apply, Pi.single_eq_same]
        omega
      · rwa [Pi.add_apply, Pi.single_eq_of_ne hav, add_zero]
  obtain ⟨t₁, ht₁, hne⟩ : ∃ t₁, R t₁ ∧ t₁ ≠ t :=
    ((hR.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {t}ᶜ))).exists
  have hA (t : ℝ) : E = E.aff 0 t := by
    cases E
    simp [aff]
  have hl := (h t hRt).lines hE hB hb (σ₀ + σ * t)
  have hv (s : ℝ) (hs : R s) : E.Valued g d (σ₀ + σ * s) := (h s hs).valued hd hu hE hB hb
  obtain ⟨A₀, h₀⟩ := ((h t hRt).family hE hB hb hS).exists_of_eq (hA t) rfl
  obtain ⟨A₁, h₁⟩ := ((h t₁ ht₁).family hE hB hb hS).exists_of_eq (hA t₁) rfl
  have hAA : A₁.W.F = A₀.W.F := h₁.trans h₀.symm
  clear h₀ h₁
  obtain ⟨k, hk⟩ := exists_lift hn
  have key := fun w hw => hasDerivAt_val_of_dens (w := w) hd h0
    (hR.mono fun s hs => by rw [← hA s]; exact (h s hs).lines hE hB hb _)
    (hR.mono fun s hs => by rw [← hA s]; exact hv s hs) A₀ A₁ hAA hne hn hk hw
  clear hAA
  have hsm := E.smooth_gauss d (σ₀ + σ * t)
  have hs0 : ((σ₀ + σ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  set S : ℝ := σ₀ + σ * t with hSdef
  set c : Fin K → Fin K → ℝ := fun h b => if h = b then 2 else 0
  set m : Fin K → ℝ := fun h => -(2 * E.m h)
  -- the relation of the scaling
  have hsum : E.moveSum g d S c 0 m n = 2 * (∑ v, (n v : ℂ)) * E.val g d S n -
      2 * ∑ v, (E.m v : ℂ) * n v * E.val g d S (n + Pi.single v 1) := by
    rw [moveSum, mul_sum, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single v (fun b _ hb => by simp [c, hb.symm]) (by simp), add_sub_cancel_right]
    simp only [c, m, ite_true, Pi.zero_apply, mul_zero, zero_add]
    push_cast
    ring
  let G (y : Fin K → ℝ) : ℂ := (E.gauss d S y : ℂ)
  let F (y : Fin K → ℝ) : ℂ := ∑ h, (y h : ℂ) * (∑ b, (c h b : ℂ) * ins b G y +
    (S * (0 : Fin K → ℝ) h + m h : ℝ) * G y)
  have hF : F3cJet.Smooth E.dom F := by
    refine ⟨hsm.isOpen, ContDiffOn.sum fun h _ => ?_⟩
    refine (F3cJet.Smooth.mul_coord (f := fun y => ∑ b, (c h b : ℂ) * ins b G y +
      (S * (0 : Fin K → ℝ) h + m h : ℝ) * G y) ⟨hsm.isOpen, ?_⟩ h).contDiffOn
    exact (ContDiffOn.sum fun b _ => contDiffOn_const.mul (hsm.ins b).contDiffOn).add
      (contDiffOn_const.mul hsm.contDiffOn)
  have hw : HasVal (densOf g n k fun y =>
      -(∑ h, (((0 : Fin K → ℝ) h : ℝ) : ℂ) * (y h * (E.aff 0 t).gauss d S y) +
        ((σ * schur (E.Q y) : ℝ) : ℂ) * (E.aff 0 t).gauss d S y))
      (-(σ : ℂ) / (2 * (S : ℂ)) * E.moveSum g d S c 0 m n +
        (σ : ℂ) * (d * L) / (2 * (S : ℂ)) * E.val g d S n) := by
    have h2 := ((Move.hasVal_sum (c := c) (e := 0) (m := m) hl (hv t hRt) hn hk).const_mul
      (-(σ : ℂ) / (2 * (S : ℂ)))).add (((hv t hRt).isVal hn k hk).const_mul
        ((σ : ℂ) * (d * L) / (2 * (S : ℂ))))
    refine h2.congr fun x hx => ?_
    have hx' := hl.mem_dom (mem_orth.1 hx)
    let T (i : Bool) (y : Fin K → ℝ) : ℂ := bif i then -(σ : ℂ) / (2 * (S : ℂ)) * F y else
      (σ : ℂ) * (d * L) / (2 * (S : ℂ)) * G y
    have hT (i : Bool) : F3cJet.Smooth E.dom (T i) := by
      cases i
      · exact ⟨hsm.isOpen, contDiffOn_const.mul hsm.contDiffOn⟩
      · exact ⟨hsm.isOpen, contDiffOn_const.mul hF.contDiffOn⟩
    have h3 : Set.EqOn (fun y => -(∑ h, (((0 : Fin K → ℝ) h : ℝ) : ℂ) *
        (y h * (E.aff 0 t).gauss d S y) + ((σ * schur (E.Q y) : ℝ) : ℂ) *
          (E.aff 0 t).gauss d S y)) (fun y => ∑ i, T i y) E.dom := fun y hy => by
      have h4 := (move_one (E := E)).gauss_eq (d := d) (s := S) hE hy
      have h5 : F y = ((d * L + 2 * (S * schur (E.Q y)) : ℝ) : ℂ) * G y := by
        refine h4.trans ?_
        simp [G]
      simp only [Fintype.sum_bool, T, Bool.cond_true, Bool.cond_false, h5, ← hA t, Pi.zero_apply,
        Complex.ofReal_zero, zero_mul, sum_const_zero, zero_add]
      push_cast
      field_simp
      ring
    symm
    rw [densOf, insPow_congr hsm.isOpen h3 k hx', insPow_sum _ hsm.isOpen hT k hx']
    simp only [Fintype.sum_bool, T, Bool.cond_true, Bool.cond_false, insPow_const_mul]
    rw [densOf, dens_eq, densOf]
    ring
  replace key := key _ hw
  simp only [← hA] at key
  refine key.congr_deriv ?_
  rw [hsum]
  field_simp
  ring

end QED.DimReg.GaussForm

end
