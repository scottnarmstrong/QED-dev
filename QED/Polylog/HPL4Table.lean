/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Decode
public import QED.Polylog.HPL4FinitePart
public import QED.Polylog.WordTrie
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Tables of words in `g`: finite parts by a kernel check

A table is a list of pairs `(F, T)`: a rational combination `F` of the factors `gFac` and a list
`T` of terms `(q, k, w)`, that is a rational number, the index of a constant `κ k`, and a word `w`
in kernels `K` in the variable `g`. If each `K c g dg` is an integral combination `G c` of the
kernels of the five letters at `y = g / (1 + g)`, the words in `g` are combinations of words in `y`
(`mwordK_eq_wordImage`).

Three kernel checks then give the finite part of the table over `g` (`hasFP_of_checks`):
* `rowsOK`: the table equals a collected list `R` of rows `(q, k, f, w)` in the variable `y`;
* `valOK`: the finite part of `R` equals an explicit combination `V` of values at `1` of
  convergent words;
* `leadOK`: the power-divergent terms at `y = 1` are explicit combinations `D j`. Their vanishing
  as numbers is a hypothesis of the theorem.
-/

@[expose] public section

open Real Set Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-! ### Words in `g` -/

/-- **Words in `g` as words in `y = g / (1 + g)`.** -/
theorem mwordK_eq_wordImage {K : ℕ → ℝ → ℝ} {G : ℕ → List (ℤ × Letter4)}
    (hgood : ∀ c B, MwordGood K 0 B c)
    (hK : ∀ c g, 0 < g → g * K c g = ((G c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum) :
    ∀ (w : List ℕ) {g : ℝ}, 0 < g → mwordK K 0 w g = hpl4Eval (wordImage G w) (gy g)
  | [], g, _ => by simp [wordImage]
  | c :: w, g, hg => by
    have hreg : MwordReg (𝓝[>] 0) (fun x => hpl4Eval (wordImage G (c :: w)) (gy x)) 0 := by
      have h := mwordReg_sum (wordImage G (c :: w)) fun r _ =>
        (hpl4_gy_reg_zero r.2).const_mul (r.1 : ℝ)
      have e : ((wordImage G (c :: w)).map fun r =>
          (r.1 : ℝ) * (if r.2 = [] then 1 else 0)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p, -, r', -, rfl⟩ := mem_wordImage_cons hr
        simp
      rw [e] at h
      exact h
    have hreg' := mwordK_reg_zero (K := K) (o := 0) (B := g + 1) (w := c :: w) (by linarith)
      fun a _ => hgood a _
    rw [ite_eq_right (List.cons_ne_nil c w)] at hreg'
    refine mword_eq_of_deriv (B := g + 1) (d := fun x => K c x * mwordK K 0 w x)
      (fun x hx => mwordK_hasDerivAt (fun a _ => hgood a _) hx) (fun x hx => ?_) hreg' hreg
      ⟨hg, by linarith⟩
    have h : HasDerivAt (fun x => hpl4Eval (wordImage G (c :: w)) (gy x)) _ x :=
      HasDerivAt.comp (h₂ := hpl4Eval (wordImage G (c :: w))) (h := gy) x
        (hasDerivAt_hpl4Eval_wordImage G c w (gy_mem hx.1)) (hasDerivAt_gy hx.1)
    refine h.congr_deriv ?_
    rw [mwordK_eq_wordImage hgood hK w hx.1]
    have h1 := hK c x hx.1
    have h2 : ((G c).map fun p => (p.1 : ℝ) * gKernel p.2 x).sum =
        gy x * (1 - gy x) * ((G c).map fun p => (p.1 : ℝ) * p.2.kernel (gy x)).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      rw [gKernel]
      ring
    have h3 : K c x = gy x * (1 - gy x) *
        ((G c).map fun p => (p.1 : ℝ) * p.2.kernel (gy x)).sum / x := by
      rw [← h2, ← h1, mul_div_cancel_left₀ _ hx.1.ne']
    rw [h3]
    ring

/-! ### Codes -/

/-- The digit of a letter. -/
def Letter4.dig : Letter4 → Dig
  | zero => .d0
  | one => .d1
  | negOne => .d2
  | qa => .d3
  | qb => .d4

/-- The letter of a digit. -/
def digLetter : Dig → Letter4
  | .d0 => zero
  | .d1 => one
  | .d2 => negOne
  | .d3 => qa
  | _ => qb

@[simp] theorem digLetter_dig (d : Letter4) : digLetter d.dig = d := by cases d <;> rfl

/-- The digit of a factor. -/
def Fac4.dig : Fac4 → Dig
  | .letter d => d.dig
  | .sqOne => .d5
  | .sqNeg => .d6

/-- The factor of a digit. -/
def digFac : Dig → Fac4
  | .d5 => .sqOne
  | .d6 => .sqNeg
  | d => .letter (digLetter d)

@[simp] theorem digFac_dig (f : Fac4) : digFac f.dig = f := by
  cases f with
  | letter d => cases d <;> rfl
  | sqOne => rfl
  | sqNeg => rfl

/-- The code of a word. -/
def codeWord (w : List Letter4) : List Dig := w.map Letter4.dig

@[simp] theorem map_codeWord (w : List Letter4) : (codeWord w).map digLetter = w := by
  simp [codeWord, Function.comp_def]

/-! ### Tables -/

/-- A row of a table in the variable `g`. -/
abbrev GRow := List (ℚ × Fac4) × List (ℚ × Dig × List ℕ)

/-- A row in the variable `y`: coefficient, constant, factor, word. -/
abbrev YRow := ℚ × Dig × Fac4 × List Letter4

/-- A term of a value: coefficient, constant, word. -/
abbrev VTerm := ℚ × Dig × List Letter4

/-- The function of a row in the variable `g`. -/
noncomputable def gRowFun (K : ℕ → ℝ → ℝ) (κ : Dig → ℝ) (t : GRow) (g : ℝ) : ℝ :=
  (t.1.map fun r => (r.1 : ℝ) * gFac r.2 g).sum *
    (t.2.map fun c => (c.1 : ℝ) * κ c.2.1 * mwordK K 0 c.2.2 g).sum

/-- The function of a list of rows in the variable `y`. -/
noncomputable def yRowsFun (κ : Dig → ℝ) (R : List YRow) (g : ℝ) : ℝ :=
  (R.map fun r => (r.1 : ℝ) * κ r.2.1 * (gFac r.2.2.1 g * hpl4 r.2.2.2 (gy g))).sum

/-- The value of a combination of words at `1`. -/
noncomputable def vEval (κ : Dig → ℝ) (V : List VTerm) : ℝ :=
  (V.map fun r => (r.1 : ℝ) * κ r.2.1 * hpl4 r.2.2 1).sum

/-- The check that a table equals a list of rows in the variable `y`. -/
def rowsOK (G : ℕ → List (ℤ × Letter4)) (T : List GRow) (R : List YRow) : Bool :=
  (WTrie.add
    (WTrie.sum (fun t : GRow =>
      let u := WTrie.sum (fun c => WTrie.sum (fun s =>
        WTrie.single (c.1 * (s.1 : ℚ)) (c.2.1 :: codeWord s.2)) (wordImage G c.2.2)) t.2
      WTrie.sum (fun r => ((u.smul r.1).push (Fac4.dig r.2))) t.1) T)
    (WTrie.sum (fun r : YRow =>
      WTrie.single (-r.1) (Fac4.dig r.2.2.1 :: r.2.1 :: codeWord r.2.2.2)) R)).isZero

/-- The check of the values. -/
def valOK (R : List YRow) (V : List VTerm) : Bool :=
  (WTrie.add
    (WTrie.sum (fun r : YRow => WTrie.sum (fun s => WTrie.sum (fun t =>
      WTrie.single (r.1 * s.1 * (t.1 : ℚ)) (r.2.1 :: codeWord t.2))
      (hpl4Conv s.2)) (val4 r.2.2.1 r.2.2.2)) R)
    (WTrie.sum (fun r : VTerm => WTrie.single (-r.1) (r.2.1 :: codeWord r.2.2)) V)).isZero

/-- The combination of convergent words for `leadRow j f w`. -/
def leadConv : ℕ → Fac4 → List Letter4 → List (ℤ × List Letter4)
  | 0, .sqOne, w => hpl4Conv w
  | j + 1, .sqOne, one :: w => leadConv j .sqOne w
  | _, _, _ => []

/-- The check of the power-divergent terms. -/
def leadOK (j : ℕ) (R : List YRow) (V : List VTerm) : Bool :=
  (WTrie.add
    (WTrie.sum (fun r : YRow => WTrie.sum (fun t =>
      WTrie.single (r.1 * (t.1 : ℚ)) (r.2.1 :: codeWord t.2))
      (leadConv j r.2.2.1 r.2.2.2)) R)
    (WTrie.sum (fun r : VTerm => WTrie.single (-r.1) (r.2.1 :: codeWord r.2.2)) V)).isZero

theorem leadRow_eq : ∀ (j : ℕ) (f : Fac4) (w : List Letter4),
    leadRow j f w = hpl4Eval (leadConv j f w) 1
  | 0, .sqOne, w => by simp only [leadRow, leadReg, leadConv, hpl4Reg_eq_hpl4Conv]
  | j + 1, .sqOne, [] => by simp [leadRow, leadReg, leadConv]
  | j + 1, .sqOne, d :: w => by
    have ih := leadRow_eq j .sqOne w
    cases d <;> first | exact ih | simp [leadRow, leadReg, leadConv]
  | 0, .letter d, w => by simp [leadRow, leadConv]
  | j + 1, .letter d, w => by simp [leadRow, leadConv]
  | 0, .sqNeg, w => by simp [leadRow, leadConv]
  | j + 1, .sqNeg, w => by simp [leadRow, leadConv]

theorem leadReg_eq_zero : ∀ (j : ℕ) (w : List Letter4), w.length < j → leadReg j w = 0
  | j + 1, [], _ => rfl
  | j + 1, d :: w, h => by
    have ih := leadReg_eq_zero j w (by simpa using h)
    cases d <;> first | exact ih | rfl

theorem rowsOK_sound {K : ℕ → ℝ → ℝ} {G : ℕ → List (ℤ × Letter4)} (κ : Dig → ℝ)
    (hgood : ∀ c B, MwordGood K 0 B c)
    (hK : ∀ c g, 0 < g → g * K c g = ((G c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum)
    {T : List GRow} {R : List YRow} (h : rowsOK G T R = true) {g : ℝ} (hg : 0 < g) :
    (T.map fun t => gRowFun K κ t g).sum = yRowsFun κ R g := by
  have h1 := WTrie.eval_eq_zero _ h fun w => match w with
    | f :: k :: w => κ k * (gFac (digFac f) g * hpl4 (w.map digLetter) (gy g))
    | _ => 0
  simp only [WTrie.eval_add, WTrie.eval_sum, WTrie.eval_single, WTrie.eval_push, WTrie.eval_smul,
    digFac_dig, map_codeWord] at h1
  have e1 : (R.map fun r : YRow => ((-r.1 : ℚ) : ℝ) *
      (κ r.2.1 * (gFac r.2.2.1 g * hpl4 r.2.2.2 (gy g)))).sum = -yRowsFun κ R g := by
    rw [yRowsFun, ← neg_one_mul, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    push_cast
    ring
  rw [e1, add_neg_eq_zero] at h1
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [gRowFun, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [mwordK_eq_wordImage hgood hK _ hg, hpl4Eval, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  push_cast
  ring

theorem sum_neg_vterm (κ : Dig → ℝ) (V : List VTerm) :
    (V.map fun r : VTerm => ((-r.1 : ℚ) : ℝ) * (κ r.2.1 * hpl4 r.2.2 1)).sum = -vEval κ V := by
  rw [vEval, ← neg_one_mul, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  push_cast
  ring

theorem valOK_sound (κ : Dig → ℝ) {R : List YRow} {V : List VTerm} (h : valOK R V = true) :
    (R.map fun r => (r.1 : ℝ) * κ r.2.1 * regEval (val4 r.2.2.1 r.2.2.2)).sum = vEval κ V := by
  have h1 := WTrie.eval_eq_zero _ h fun w => match w with
    | k :: w => κ k * hpl4 (w.map digLetter) 1
    | _ => 0
  simp only [WTrie.eval_add, WTrie.eval_sum, WTrie.eval_single, map_codeWord] at h1
  rw [sum_neg_vterm, add_neg_eq_zero] at h1
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [regEval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [hpl4Reg_eq_hpl4Conv, hpl4Eval, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

theorem leadOK_sound (κ : Dig → ℝ) {j : ℕ} {R : List YRow} {V : List VTerm}
    (h : leadOK j R V = true) :
    (R.map fun r => (r.1 : ℝ) * κ r.2.1 * leadRow j r.2.2.1 r.2.2.2).sum = vEval κ V := by
  have h1 := WTrie.eval_eq_zero _ h fun w => match w with
    | k :: w => κ k * hpl4 (w.map digLetter) 1
    | _ => 0
  simp only [WTrie.eval_add, WTrie.eval_sum, WTrie.eval_single, map_codeWord] at h1
  rw [sum_neg_vterm, add_neg_eq_zero] at h1
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [leadRow_eq, hpl4Eval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

/-- **The finite part of a table by kernel checks.** All words of `R` have at most `n` letters;
`D j` is the power-divergent term with the `j`-th power of the logarithm. -/
theorem hasFP_of_checks {K : ℕ → ℝ → ℝ} {G : ℕ → List (ℤ × Letter4)} (κ : Dig → ℝ)
    (hgood : ∀ c B, MwordGood K 0 B c)
    (hK : ∀ c g, 0 < g → g * K c g = ((G c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum)
    {T : List GRow} {R : List YRow} {V : List VTerm} {D : ℕ → List VTerm} {n : ℕ}
    (hR : rowsOK G T R = true) (hV : valOK R V = true)
    (hn : (R.all fun r => decide (r.2.2.2.length ≤ n)) = true)
    (hD : ∀ j ≤ n, leadOK j R (D j) = true) (h0 : ∀ j ≤ n, vEval κ (D j) = 0) :
    HasFP (fun g => (T.map fun t => gRowFun K κ t g).sum) (vEval κ V) := by
  have h := hasFP_table (R.map fun r => ((r.1 : ℝ) * κ r.2.1, r.2.2.1, r.2.2.2)) fun j => by
    rw [List.map_map]
    by_cases hj : j ≤ n
    · exact (leadOK_sound κ (hD j hj)).trans (h0 j hj)
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have h1 : r.2.2.2.length ≤ n := by simpa using List.all_eq_true.1 hn r hr
      have h2 : leadRow j r.2.2.1 r.2.2.2 = 0 := by
        cases r.2.2.1 <;> simp only [leadRow]
        exact leadReg_eq_zero j _ (by omega)
      simp [h2]
  rw [List.map_map] at h
  simp only [List.map_map] at h
  rw [← valOK_sound κ hV]
  exact h.congr fun g hg => (rowsOK_sound κ hgood hK hR hg).symm

/-! ### Splitting a value by constants -/

/-- The value of a list of parts: a coefficient, a constant, an integral combination of words. -/
noncomputable def splitVal (κ : Dig → ℝ) (L : List (ℚ × Dig × List (ℤ × List Letter4))) : ℝ :=
  (L.map fun p => (p.1 : ℝ) * κ p.2.1 * combEval (fun w => hpl4 w 1) p.2.2).sum

/-- The check that a value is the sum of its parts. -/
def splitOK (V : List VTerm) (L : List (ℚ × Dig × List (ℤ × List Letter4))) : Bool :=
  (WTrie.add
    (WTrie.sum (fun p : ℚ × Dig × List (ℤ × List Letter4) => WTrie.sum (fun t =>
      WTrie.single (p.1 * (t.1 : ℚ)) (p.2.1 :: codeWord t.2)) p.2.2) L)
    (WTrie.sum (fun r : VTerm => WTrie.single (-r.1) (r.2.1 :: codeWord r.2.2)) V)).isZero

theorem vEval_split (κ : Dig → ℝ) {V : List VTerm}
    {L : List (ℚ × Dig × List (ℤ × List Letter4))} (h : splitOK V L = true) :
    vEval κ V = splitVal κ L := by
  have h1 := WTrie.eval_eq_zero _ h fun w => match w with
    | k :: w => κ k * hpl4 (w.map digLetter) 1
    | _ => 0
  simp only [WTrie.eval_add, WTrie.eval_sum, WTrie.eval_single, map_codeWord] at h1
  rw [sum_neg_vterm, add_neg_eq_zero] at h1
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [combEval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

theorem vEval_append (κ : Dig → ℝ) (V W : List VTerm) :
    vEval κ (V ++ W) = vEval κ V + vEval κ W := by simp [vEval]

end QED.Polylog.HPL4

end
