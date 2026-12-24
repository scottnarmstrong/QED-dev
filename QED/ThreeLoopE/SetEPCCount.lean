/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCRay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound of one monomial in one chart

This file is independent of the family. `count_le` bounds the product of the powers of the line
parameters, of the determinant, of the size of one monomial of the numerator and of the decaying
exponential by the majorant, in logarithmic variables: `y e` is the logarithm of the parameter of
the line `e`, `x r` that of the chord `r`, and `lev e` is the smallest chord on the circuit of `e`.

The hypotheses are integer inequalities for the six rays of the chart. `G r` and `S r` are the
numbers of covariances and means of the numerator along the momentum `r`, and `PKind` records the
decay of a line.
-/

public section

namespace QED.ThreeLoopE.SetEPC

/-- The decay on a line: none, an electron outside the blocks, a photon inside a block, or a chord
on which the exponential decays. -/
inductive PKind
  | free | electron | damped | kill
  deriving DecidableEq

/-- Twice the exponent of a large chord. -/
@[expose] def PKind.rate : PKind → ℕ → ℤ
  | .free, ν => 2 * ν
  | .electron, ν => ν
  | .damped, _ => 0
  | .kill, _ => -80

/-- The decaying quantity for a line with logarithm `y` and smallest chord `l`. -/
@[expose] noncomputable def PKind.dec : PKind → ℝ → ℝ → ℝ
  | .free, _, _ => 0
  | .electron, y, l => Real.exp (2 * y - l)
  | .damped, y, _ => Real.exp y
  | .kill, _, l => Real.exp l

/-- The four bounds of one line in one statement. -/
theorem line_all {c : ℝ} (hc : 0 < c) (k : PKind) {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ K, 0 ≤ K ∧ ∀ y l : ℝ, y ≤ l → (k = .kill → y = l) →
      ν * y + 1 / 400 * |y| - c * k.dec y l ≤
        K + ((k.rate ν : ℝ) / 2 + 1 / 400) * max l 0 + ((ν : ℝ) - 1 / 400) * min l 0 := by
  have h1 : (1 / 400 : ℝ) ≤ ν := by
    have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  have h0 : (0 : ℝ) ≤ 1 / 400 := by norm_num
  cases k with
  | free =>
    refine ⟨0, le_rfl, fun y l h _ => ?_⟩
    have := line_free h0 h1 h
    simp only [PKind.dec, PKind.rate]; push_cast; linarith
  | electron =>
    obtain ⟨K, hK, b⟩ := line_electron hc h0 h1
    exact ⟨K, hK, fun y l h _ => by
      have := b y l h
      simp only [PKind.dec, PKind.rate]; push_cast; linarith⟩
  | damped =>
    obtain ⟨K, hK, b⟩ := line_damped hc h0 h1
    exact ⟨K, hK, fun y l h _ => by
      have := b y l h
      simp only [PKind.dec, PKind.rate]; push_cast; linarith⟩
  | kill =>
    obtain ⟨K, hK, b⟩ := line_kill hc h0 h1
    exact ⟨K, hK, fun y l h hy => by
      have := b l
      rw [hy rfl]
      simp only [PKind.dec, PKind.rate]; push_cast; linarith⟩

/-- The steps between consecutive chords, for the negative parts of the logarithms. -/
@[expose] noncomputable def pStep (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-min (x 0) 0, min (x 0) 0 - min (x 1) 0, min (x 1) 0 - min (x 2) 0]

/-- The total length of the steps between the chords `o` and `i`. -/
@[expose] noncomputable def pGap (x : Fin 3 → ℝ) (o i : Fin 3) : ℝ := min (x o) 0 - min (x i) 0

/-- **The hypothesis on one ray towards large momenta.** `u` is twice the exponent of the ray, `g`
says that the difference gives a gain, `o < i` are the chords between which the gain acts
(`o = i` if there is none). -/
@[expose] def PRay (x : Fin 3 → ℝ) (g : Bool) (o i t : Fin 3) (u : ℤ) : Prop :=
  ((o < t ∧ t ≤ i) ∧ 0 ≤ u ∧ (g = true ∨ 1 ≤ u)) ∨ (¬(o < t ∧ t ≤ i) ∧ 1 ≤ u) ∨
    (¬(o < t ∧ t ≤ i) ∧ 0 ≤ u ∧ pStep x t ≤ pGap x o i + max (x 0) 0)

private theorem gap_sum (x : Fin 3 → ℝ) {o i : Fin 3} (h : o ≤ i) :
    ∑ t, (if o < t ∧ t ≤ i then pStep x t else 0) = pGap x o i := by
  fin_cases o <;> fin_cases i <;> simp [Fin.sum_univ_three, pStep, pGap] at h ⊢

/-- **One monomial in one chart**, in logarithmic variables. -/
theorem count_le {c : ℝ} (hc : 0 < c) {ν : Fin 8 → ℕ} (hν : ∀ e, 1 ≤ ν e) (k : Fin 8 → PKind)
    (lev : Fin 8 → Fin 3) : ∃ K : ℝ, ∀ (x : Fin 3 → ℝ) (y : Fin 8 → ℝ) (η E : ℝ) (G S : Fin 3 → ℕ)
      (g : Bool) (o i : Fin 3), x 1 ≤ x 0 → x 2 ≤ x 1 → (∀ e, y e ≤ x (lev e)) →
      (∀ e, k e = .kill → y e = x (lev e)) → (∀ e, c * (k e).dec (y e) (x (lev e)) ≤ E) →
      |η| ≤ 1 / 100 → o ≤ i →
      (∀ t : Fin 3, ∑ r, (if r ≤ t then
        (∑ e, if lev e = r then (k e).rate (ν e) else 0) - 4 - G r - S r else 0) ≤ -1) →
      (∀ t : Fin 3, PRay x g o i t (∑ r, if t ≤ r then
        2 * (∑ e, if lev e = r then (ν e : ℤ) else 0) - 4 - G r else 0)) →
      ∑ e, (ν e : ℝ) * y e - (2 + η) * ∑ r, x r -
        1 / 2 * ∑ r, ((G r : ℝ) * x r + S r * max (x r) 0) - E / 2 +
        (if g then max (x 0) 0 / 8 - pGap x o i / 4 else 0) ≤ K - ∑ e, 1 / 400 * |y e| := by
  choose Kf hKf bf using fun e => line_all (show 0 < c / 16 by positivity) (k e) (hν e)
  refine ⟨∑ e, Kf e, fun x y η E G S g o i h01 h12 hy hkill hE hη hoi hIR hUV => ?_⟩
  -- the lines
  have h1 : ∑ e, ((ν e : ℝ) * y e + 1 / 400 * |y e| - c / 16 * (k e).dec (y e) (x (lev e))) ≤
      ∑ e, (Kf e + (((k e).rate (ν e) : ℝ) / 2 + 1 / 400) * max (x (lev e)) 0 +
        ((ν e : ℝ) - 1 / 400) * min (x (lev e)) 0) :=
    Finset.sum_le_sum fun e _ => bf e _ _ (hy e) (hkill e)
  have h2 : ∑ e, c / 16 * (k e).dec (y e) (x (lev e)) ≤ E / 2 := by
    have : ∀ e ∈ Finset.univ, c / 16 * (k e).dec (y e) (x (lev e)) ≤ E / 16 := fun e _ => by
      linarith [hE e]
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    simp; ring
  -- sums over the lines, sorted by the smallest chord
  have sort : ∀ (f : Fin 8 → ℝ) (z : Fin 3 → ℝ),
      ∑ e, f e * z (lev e) = ∑ r, (∑ e, if lev e = r then f e else 0) * z r := fun f z => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [ite_mul]
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℤ, A = fun r => ∑ e, if lev e = r then (k e).rate (ν e) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Bν, hB⟩ : ∃ B : Fin 3 → ℤ, B = fun r => ∑ e, if lev e = r then (ν e : ℤ) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = fun r => ∑ e, if lev e = r then (1 / 400 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have n0 : ∀ r, 0 ≤ n r := fun r => by
    rw [hn]; exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  have n1 : n 0 + n 1 + n 2 = 1 / 50 := by
    have := sort (fun _ => 1 / 400) fun _ => 1
    simp only [mul_one, Fin.sum_univ_three] at this
    rw [hn, ← this]; simp; norm_num
  have hA' : ∀ r, (∑ e, if lev e = r then ((k e).rate (ν e) : ℝ) / 2 + 1 / 400 else 0) =
      (A r : ℝ) / 2 + n r := fun r => by
    have dv : ∀ f : Fin 8 → ℝ, (∑ e, f e) / 2 = ∑ e, f e / 2 := fun f => by
      simp only [Fin.sum_univ_eight]; ring
    rw [hA, hn]; push_cast
    rw [dv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hB' : ∀ r, (∑ e, if lev e = r then (ν e : ℝ) - 1 / 400 else 0) = (Bν r : ℝ) - n r :=
    fun r => by
      rw [hB, hn]; push_cast
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have s1 := sort (fun e => ((k e).rate (ν e) : ℝ) / 2 + 1 / 400) fun r => max (x r) 0
  have s2 := sort (fun e => (ν e : ℝ) - 1 / 400) fun r => min (x r) 0
  simp only [hA'] at s1
  simp only [hB'] at s2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at h1
  -- the rays
  have hA2 : ∀ r, (∑ e, if lev e = r then (k e).rate (ν e) else 0) = A r := fun r => by rw [hA]
  have hB2 : ∀ r, (∑ e, if lev e = r then (ν e : ℤ) else 0) = Bν r := fun r => by rw [hB]
  simp only [hA2] at hIR
  simp only [hB2] at hUV
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = if g then 1 else 0 := ⟨_, rfl⟩
  have q0 : 0 ≤ q ∧ q ≤ 1 := by rw [hq]; split_ifs <;> norm_num
  have hη1 := (abs_le.1 hη).1; have hη2 := (abs_le.1 hη).2
  have nn0 := n0 0; have nn1 := n0 1; have nn2 := n0 2
  have key := ray_sum (p := fun r => max (x r) 0) (n := fun r => min (x r) 0)
    (D := fun t => o < t ∧ t ≤ i)
    (P := fun r => (A r : ℝ) / 2 + n r - (2 + η) - (G r + S r) / 2 + if r = 0 then q / 8 else 0)
    (N := fun r => (Bν r : ℝ) - n r - (2 + η) - G r / 2 + q / 4 *
      ((if r = i then 1 else 0) - if r = o then 1 else 0))
    (le_max_right _ _) (max_le_max h12 le_rfl) (max_le_max h01 le_rfl) (min_le_right _ _)
    (min_le_min h01 le_rfl) (min_le_min h12 le_rfl) ?_ ?_ ?_ ?_
  · have gp : pGap x o i = -∑ r, ((if r = i then (1 : ℝ) else 0) - if r = o then 1 else 0) *
        min (x r) 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      simp [pGap]
    have mm : ∀ r, x r = max (x r) 0 + min (x r) 0 := fun r => by
      rw [max_add_min]; ring
    have ge : (if g then max (x 0) 0 / 8 - pGap x o i / 4 else 0) =
        q * (max (x 0) 0 / 8 - pGap x o i / 4) := by rw [hq]; split_ifs <;> ring
    rw [ge, gp]
    have m0 := mm 0; have m1 := mm 1; have m2 := mm 2
    simp only [Fin.sum_univ_three, Fin.isValue, ite_true, one_ne_zero, ite_false,
      show (2 : Fin 3) ≠ 0 by decide] at key h1 ⊢
    generalize max (x 0) 0 = p0 at *; generalize max (x 1) 0 = p1 at *
    generalize max (x 2) 0 = p2 at *; generalize min (x 0) 0 = m0' at *
    generalize min (x 1) 0 = m1' at *; generalize min (x 2) 0 = m2' at *
    rw [m0, m1, m2]
    linarith
  · have h : A 0 - 4 - G 0 - S 0 ≤ -1 := by simpa using hIR 0
    have h' : (A 0 : ℝ) - 4 - G 0 - S 0 ≤ -1 := by exact_mod_cast h
    simp only [ite_true]; linarith [q0.2]
  · have h := hIR 1
    simp [Fin.sum_univ_three] at h
    have h' : (A 0 : ℝ) - 4 - G 0 - S 0 + ((A 1 : ℝ) - 4 - G 1 - S 1) ≤ -1 := by exact_mod_cast h
    simp only [ite_true, Fin.isValue, one_ne_zero, ite_false]; linarith [q0.2]
  · have h := hIR 2
    simp [Fin.sum_univ_three] at h
    have h' : (A 0 : ℝ) - 4 - G 0 - S 0 + ((A 1 : ℝ) - 4 - G 1 - S 1) +
      ((A 2 : ℝ) - 4 - G 2 - S 2) ≤ -1 := by exact_mod_cast h
    simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, show (2 : Fin 3) ≠ 0 by decide]
    linarith [q0.2]
  · have hJ : ∀ t : Fin 3, ![((if (0 : Fin 3) = i then (1 : ℝ) else 0) - if (0 : Fin 3) = o then 1
        else 0) + ((if (1 : Fin 3) = i then 1 else 0) - if (1 : Fin 3) = o then 1 else 0) +
          ((if (2 : Fin 3) = i then 1 else 0) - if (2 : Fin 3) = o then 1 else 0),
        ((if (1 : Fin 3) = i then 1 else 0) - if (1 : Fin 3) = o then 1 else 0) +
          ((if (2 : Fin 3) = i then 1 else 0) - if (2 : Fin 3) = o then 1 else 0),
        (if (2 : Fin 3) = i then 1 else 0) - if (2 : Fin 3) = o then 1 else 0] t =
        if o < t ∧ t ≤ i then 1 else 0 := by
      intro t
      fin_cases o <;> fin_cases i <;> simp at hoi <;> fin_cases t <;> simp
    have hu : ∀ t : Fin 3, ∃ u : ℤ, PRay x g o i t u ∧
        ∃ z : ℝ, |z| ≤ 1 / 20 ∧ ![(Bν 0 : ℝ) - n 0 - (2 + η) - G 0 / 2 +
          ((Bν 1 : ℝ) - n 1 - (2 + η) - G 1 / 2) + ((Bν 2 : ℝ) - n 2 - (2 + η) - G 2 / 2),
          ((Bν 1 : ℝ) - n 1 - (2 + η) - G 1 / 2) + ((Bν 2 : ℝ) - n 2 - (2 + η) - G 2 / 2),
          (Bν 2 : ℝ) - n 2 - (2 + η) - G 2 / 2] t = u / 2 + z := by
      intro t
      refine ⟨_, hUV t, ?_⟩
      fin_cases t
      · refine ⟨-(n 0 + n 1 + n 2) - 3 * η, by rw [abs_le]; constructor <;> linarith, ?_⟩
        simp [Fin.sum_univ_three]; ring
      · refine ⟨-(n 1 + n 2) - 2 * η, by rw [abs_le]; constructor <;> linarith, ?_⟩
        simp [Fin.sum_univ_three]; ring
      · refine ⟨-n 2 - η, by rw [abs_le]; constructor <;> linarith, ?_⟩
        simp [Fin.sum_univ_three]; ring
    intro t
    obtain ⟨u, hr, z, hz, e⟩ := hu t
    have hz1 := (abs_le.1 hz).1
    have eN : ∀ (a b c a' b' c' : ℝ), ![a + q / 4 * a' + (b + q / 4 * b') + (c + q / 4 * c'),
        b + q / 4 * b' + (c + q / 4 * c'), c + q / 4 * c'] t =
          ![a + b + c, b + c, c] t + q / 4 * ![a' + b' + c', b' + c', c'] t := by
      intros; fin_cases t <;> simp <;> ring
    rw [eN, hJ t, e]
    have gs := gap_sum x hoi
    unfold pStep at gs
    rcases hr with ⟨hD, h0, hg⟩ | ⟨hD, h0⟩ | ⟨hD, h0, hl⟩
    · left; refine ⟨hD, ?_⟩
      rw [ite_eq_left hD]
      have h0' : (0 : ℝ) ≤ u := by exact_mod_cast h0
      rcases hg with hg | hg
      · have : q = 1 := by rw [hq, hg]; simp
        rw [this]; linarith
      · have : (1 : ℝ) ≤ u := by exact_mod_cast hg
        linarith [q0.1]
    · right; left; refine ⟨hD, ?_⟩
      rw [ite_eq_right hD]
      have : (1 : ℝ) ≤ u := by exact_mod_cast h0
      linarith
    · right; right; refine ⟨hD, ?_, ?_⟩
      · rw [ite_eq_right hD]
        have : (0 : ℝ) ≤ u := by exact_mod_cast h0
        linarith
      · rw [gs]; exact hl

end QED.ThreeLoopE.SetEPC
