/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkUp

/-!
# Group IV(c): bounds of the integrand at fixed spatial momenta

The energies are moved up by `h₁`, `h₃`, `hr`. For fixed spatial parts of `q₁`, `q₃` the integrand
is at most a product of a function of the energies, of the loop momentum and of the inner photon.

* `norm_word_le`, `term_le`: a word with propagators is at most the product of its propagators;
* `loopVal_le`: the closed loop, `chords_le`: the eight places of the inner photon;
* `sumAll_le`: **the bound of the integrand**.
-/

@[expose] public section

open Matrix MeasureTheory Complex
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open QED.FourLoop.QuenchedLoop (massOne)
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.LoopC

/-! ### Words -/

/-- The momenta of the propagators of a word, and whether its vertices are indices. -/
def props : List (Factor Mom) → Option (List Mom)
  | [] => some []
  | .prop v :: w => (props w).map (v :: ·)
  | .site (.idx _) :: w => props w
  | .site (.vec _) :: _ => none

/-- The momentum of a line of a fermion. -/
def propMom (n : ℕ) : Mom := [0, 0, 0, 0, ext + k₁, ext + k₃, ext + rU, ext + (k₁ + rU),
  ext + (k₃ + rU), lU, lU + k₁, lU + k₃, rU].getD n 0

/-- The size of the propagator with the number `n`, for the mass `μ` in the numerator. -/
noncomputable def propS (M μ : ℂ) (m : Fin 5 → Fin 4 → ℂ) (n : ℕ) : ℝ :=
  ‖μ • (1 : Mat) - slashE (vecAt m (propMom n))‖ * ‖lineVal M m n‖⁻¹

theorem propS_nonneg (M μ : ℂ) (m : Fin 5 → Fin 4 → ℂ) (n : ℕ) : 0 ≤ propS M μ m n := by
  unfold propS; positivity

theorem norm_word_le (μ : ℂ) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (w : List (Factor Mom)) :
    ∀ L, props w = some L → ‖wordMat μ m i w‖ ≤ gamS ^ (w.length + 1) *
      (L.map fun v => ‖μ • (1 : Mat) - slashE (vecAt m v)‖).prod := by
  obtain ⟨g1, h1, -, hg⟩ := gamS_parts
  have g0 : 0 ≤ gamS := zero_le_one.trans g1
  induction w with
  | nil =>
    intro L h
    obtain rfl : [] = L := Option.some.inj h
    simpa [wordMat] using h1
  | cons z w ih =>
    intro L h
    rcases z with (v | q) | v
    · simp [props] at h
    · have := ih L h
      rw [wordMat, List.map_cons, List.prod_cons]
      refine (norm_mul_le _ _).trans ((mul_le_mul (hg (i q)) this (norm_nonneg _) g0).trans
        (le_of_eq ?_))
      rw [List.length_cons]; ring
    · obtain ⟨L', h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have := ih L' h2
      have hp : 0 ≤ (L'.map fun v => ‖μ • (1 : Mat) - slashE (vecAt m v)‖).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
      rw [wordMat, List.map_cons, List.prod_cons]
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans ?_)
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have e : ‖factorMat gammaE μ (vecAt m) i (.prop v)‖ =
          ‖μ • (1 : Mat) - slashE (vecAt m v)‖ := rfl
      rw [e, pow_succ gamS (w.length + 1)]
      have := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (pow_nonneg g0 (w.length + 1))
        (norm_nonneg (μ • (1 : Mat) - slashE (vecAt m v)))) hp) g1
      linarith

/-- **A trace with its lines** is at most the product of its propagators. -/
theorem term_le (M μ : ℂ) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (P : Mat)
    {w : List (Factor Mom)} {d : List ℕ} (h : props w = some (d.map propMom)) :
    ‖(wordMat μ m i w * P).trace * (d.map fun n => (lineVal M m n)⁻¹).prod‖ ≤
      4 * ‖P‖ * gamS ^ (w.length + 1) * (d.map (propS M μ m)).prod := by
  have h1 := norm_word_le μ m i w _ h
  have h2 : ‖(d.map fun n => (lineVal M m n)⁻¹).prod‖ =
      (d.map fun n => ‖lineVal M m n‖⁻¹).prod := by
    clear h h1
    induction d with
    | nil => simp
    | cons n d ih => simp only [List.map_cons, List.prod_cons, norm_mul, norm_inv, ih]
  have h3 : (d.map (propS M μ m)).prod = ((d.map propMom).map fun v =>
      ‖μ • (1 : Mat) - slashE (vecAt m v)‖).prod * (d.map fun n => ‖lineVal M m n‖⁻¹).prod := by
    rw [List.map_map, ← List.prod_map_mul]; rfl
  have h4 : 0 ≤ (d.map fun n => ‖lineVal M m n‖⁻¹).prod := List.prod_nonneg fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; positivity
  rw [norm_mul, h2, h3]
  calc _ ≤ 4 * (gamS ^ (w.length + 1) * ((d.map propMom).map fun v =>
        ‖μ • (1 : Mat) - slashE (vecAt m v)‖).prod * ‖P‖) *
          (d.map fun n => ‖lineVal M m n‖⁻¹).prod := by
        refine mul_le_mul_of_nonneg_right ?_ h4
        refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    _ = _ := by ring

theorem norm_sum_map_le {α : Type*} (L : List α) (F : α → ℂ) (B : ℝ) (h : ∀ a ∈ L, ‖F a‖ ≤ B) :
    ‖(L.map F).sum‖ ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a (by simp)
    push_cast
    exact (norm_add_le _ _).trans (by linarith)

/-! ### The closed loop -/

/-- The falling factor of the loop momentum. -/
noncomputable def fall (k : E4) : ℝ := (1 + ‖k‖)⁻¹ ^ 5

theorem fall_nonneg (k : E4) : 0 ≤ fall k := by unfold fall; positivity

private theorem five_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    y * y * y * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧ y * z * z * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧
      y * y * z * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧ y * z * x * x * x ≤ x ^ 5 + y ^ 5 + z ^ 5 := by
  have hm (t : ℝ) (h1 : x ≤ t) (h2 : y ≤ t) (h3 : z ≤ t) (ht : t ^ 5 ≤ x ^ 5 + y ^ 5 + z ^ 5) :
      y * y * y * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧ y * z * z * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧
      y * y * z * z * x ≤ x ^ 5 + y ^ 5 + z ^ 5 ∧ y * z * x * x * x ≤ x ^ 5 + y ^ 5 + z ^ 5 := by
    have h0 : 0 ≤ t := hx.trans h1
    have e : t * t * t * t * t = t ^ 5 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine le_trans (le_trans ?_ e.le) ht <;> gcongr
  have a := pow_nonneg hx 5
  have b := pow_nonneg hy 5
  have c := pow_nonneg hz 5
  rcases le_total x y with h | h <;> rcases le_total y z with h' | h' <;>
    rcases le_total x z with h'' | h''
  · exact hm z h'' h' le_rfl (by linarith)
  · exact hm z (h.trans h') h' le_rfl (by linarith)
  · exact hm y h le_rfl h' (by linarith)
  · exact hm y h le_rfl h' (by linarith)
  · exact hm z h'' h' le_rfl (by linarith)
  · exact hm x le_rfl h h'' (by linarith)
  · exact hm x le_rfl h (h'.trans h) (by linarith)
  · exact hm x le_rfl h h'' (by linarith)

theorem loops_props : ∀ a ∈ loops lU, props a.word = some (a.den.map propMom) := by
  intro a ha
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> rfl

/-- **The closed loop** falls with the fifth power of the loop momentum. -/
theorem loopVal_le {M : ℝ} (hM : 1 / 2 < M) : ∃ C, 0 ≤ C ∧ ∀ (h₁ h₃ : ℝ) (q₁ q₃ l : E4)
    (r : Fin 4 → ℂ) (i : ℕ → Fin 4), 0 ≤ h₁ → h₁ ≤ 1 / 2 → 0 ≤ h₃ → h₃ ≤ 1 / 2 →
      ‖loopVal M (moms (up h₁ q₁) (up h₃ q₃) (castE l) r) i‖ ≤
        C * (fall l + fall (l + q₁) + fall (l + q₃)) := by
  obtain ⟨C, hC, hp⟩ := loopProp_le hM
  have g0 : 0 ≤ gamS := zero_le_one.trans gamS_parts.1
  refine ⟨4 * (4 * ‖(1 : Mat)‖ * gamS ^ 11 * C ^ 5), by positivity,
    fun h₁ h₃ q₁ q₃ l r i a0 a1 b0 b1 => ?_⟩
  set m := moms (up h₁ q₁) (up h₃ q₃) (castE l) r with hm
  have v0 : vecAt m lU = up 0 l := by
    rw [up_zero, hm, vecAt_moms]; funext μ; simp [lU]
  have v1 : vecAt m (lU + k₁) = up h₁ (l + q₁) := by
    rw [← zero_add h₁, ← up_add, up_zero, hm, vecAt_moms]; funext μ; simp [lU, k₁]; ring
  have v3 : vecAt m (lU + k₃) = up h₃ (l + q₃) := by
    rw [← zero_add h₃, ← up_add, up_zero, hm, vecAt_moms]; funext μ; simp [lU, k₃]; ring
  have s0 : propS M M m 9 ≤ C * (1 + ‖l‖)⁻¹ := by
    have := (hp 0 l le_rfl (by norm_num)).1
    rw [← v0] at this; exact this
  have s1 : propS M M m 10 ≤ C * (1 + ‖l + q₁‖)⁻¹ := by
    have := (hp h₁ (l + q₁) a0 a1).1
    rw [← v1] at this; exact this
  have s3 : propS M M m 11 ≤ C * (1 + ‖l + q₃‖)⁻¹ := by
    have := (hp h₃ (l + q₃) b0 b1).1
    rw [← v3] at this; exact this
  have n (j : ℕ) := propS_nonneg M M m j
  set x := (1 + ‖l‖)⁻¹
  set y := (1 + ‖l + q₁‖)⁻¹
  set z := (1 + ‖l + q₃‖)⁻¹
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hz : 0 ≤ z := by positivity
  obtain ⟨f1, f2, f3, f4⟩ := five_le hx hy hz
  set T := fall l + fall (l + q₁) + fall (l + q₃) with hT
  have key : ∀ a ∈ loops lU, ‖(a.coef : ℂ) * (wordMat M m i a.word).trace *
      (a.den.map fun n => (lineVal M m n)⁻¹).prod‖ ≤ 4 * ‖(1 : Mat)‖ * gamS ^ 11 * C ^ 5 * T := by
    intro a ha
    have h1 := term_le M M m i 1 (loops_props a ha)
    rw [mul_one] at h1
    have h2 : a.word.length = 10 ∧ ‖(a.coef : ℂ)‖ = 1 ∧
        (a.den.map (propS M M m)).prod ≤ C ^ 5 * T := by
      simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
      have n9 := n 9
      have n10 := n 10
      have n11 := n 11
      rcases ha with rfl | rfl | rfl | rfl
      · refine ⟨rfl, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc _ ≤ C * y * (C * y * (C * y * (C * z * (C * x)))) := by gcongr
          _ = C ^ 5 * (y * y * y * z * x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left f1 (by positivity)
      · refine ⟨rfl, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc _ ≤ C * y * (C * z * (C * z * (C * z * (C * x)))) := by gcongr
          _ = C ^ 5 * (y * z * z * z * x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left f2 (by positivity)
      · refine ⟨rfl, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc _ ≤ C * y * (C * y * (C * z * (C * z * (C * x)))) := by gcongr
          _ = C ^ 5 * (y * y * z * z * x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left f3 (by positivity)
      · refine ⟨rfl, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc _ ≤ C * y * (C * z * (C * x * (C * x * (C * x)))) := by gcongr
          _ = C ^ 5 * (y * z * x * x * x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left f4 (by positivity)
    obtain ⟨h3, h4, h5⟩ := h2
    rw [h3] at h1
    rw [mul_assoc, norm_mul, h4, one_mul]
    refine h1.trans ?_
    rw [mul_assoc _ (C ^ 5)]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine (norm_sum_map_le _ _ _ key).trans (le_of_eq ?_)
  simp only [loops, List.length_cons, List.length_nil]
  push_cast; ring

/-! ### The open line -/

/-- The spatial part of a momentum. -/
def tl (k : E4) : Fin 3 → ℝ := fun j => k j.succ

/-- The square of a spatial vector. -/
def nS (p : Fin 3 → ℝ) : ℝ := ∑ j, p j ^ 2

theorem nS_nonneg (p : Fin 3 → ℝ) : 0 ≤ nS p := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqE_eq (k : E4) : sqE k = k 0 ^ 2 + nS (tl k) := by
  simp [sqE, nS, tl, Fin.sum_univ_succ]

/-- The square of the inverse line at real energies. It is integrable. -/
noncomputable def pole (k : E4) : ℝ := ‖shellAt (castE k)‖⁻¹ ^ 2

theorem pole_nonneg (k : E4) : 0 ≤ pole k := by unfold pole; positivity

/-- **The conditions on the momenta and the shifts**: the spatial parts of the three photons are
longer than the shifts of their energies, and no line of the electron vanishes. -/
structure Apart (a c h₁ h₃ hr : ℝ) (q₁ q₃ r : E4) : Prop where
  pos₁ : 0 ≤ h₁
  pos₃ : 0 ≤ h₃
  posr : 0 ≤ hr
  le₁ : h₁ + hr ≤ 1 - c
  le₃ : h₃ + hr ≤ 1 - c
  one : a + h₁ ^ 2 ≤ nS (tl q₁)
  three : a + h₃ ^ 2 ≤ nS (tl q₃)
  two : a + (h₃ - h₁) ^ 2 ≤ nS (tl (q₃ - q₁))
  ner : hr ^ 2 < nS (tl r)
  ne₁ : 0 < nS (tl (q₁ + r))
  ne₃ : 0 < nS (tl (q₃ + r))

section Line

variable {a c h₁ h₃ hr : ℝ} {q₁ q₃ r : E4}

/-- The inverse line, with one added. -/
noncomputable def invL (h : ℝ) (k : E4) : ℝ := 1 + ‖shellAt (up h k)‖⁻¹

theorem one_le_invL (h : ℝ) (k : E4) : 1 ≤ invL h k := by
  unfold invL; have := norm_nonneg (shellAt (up h k)); linarith [inv_nonneg.2 this]

theorem invL_le {h b : ℝ} (hb : 0 < b) (h0 : 0 ≤ h) (h1 : h ≤ 1) {k : E4} (hk : b ≤ nS (tl k)) :
    invL h k ≤ 1 + b⁻¹ := by
  have h2 := sqE_le_shell h0 h1 k
  rw [sqE_eq] at h2
  have : b ≤ ‖shellAt (up h k)‖ := by nlinarith [sq_nonneg (k 0)]
  unfold invL
  linarith [inv_anti₀ hb this]

theorem invL_sq_le (hc : 0 < c) (hc1 : c ≤ 1) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 - c) {k : E4}
    (hk : 0 < nS (tl k)) : invL h k ^ 2 ≤ 8 / c ^ 2 * (1 + pole k) := by
  have h2 := shell_compare h0 (by linarith : h < 1) k
  have h3 := sqE_le_shell le_rfl zero_le_one k
  rw [up_zero, sqE_eq] at h3
  have h4 : 0 < ‖shellAt (castE k)‖ := by nlinarith [sq_nonneg (k 0)]
  have h5 : c * ‖shellAt (castE k)‖ ≤ 2 * ‖shellAt (up h k)‖ :=
    (mul_le_mul_of_nonneg_right (by linarith) h4.le).trans h2
  have h6 : 0 < ‖shellAt (up h k)‖ := by nlinarith [mul_pos hc h4]
  have h7 : ‖shellAt (up h k)‖⁻¹ ≤ 2 / c * ‖shellAt (castE k)‖⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_div, div_le_div_iff₀ h6 (by positivity)]
    linarith
  have h8 : ‖shellAt (up h k)‖⁻¹ ^ 2 ≤ 4 / c ^ 2 * pole k := by
    refine (pow_le_pow_left₀ (by positivity) h7 2).trans (le_of_eq ?_)
    rw [pole]; ring
  have h9 : 1 ≤ 4 / c ^ 2 := by
    rw [one_le_div (by positivity)]; nlinarith
  have : 8 / c ^ 2 * (1 + pole k) = 2 * (4 / c ^ 2) + 2 * (4 / c ^ 2 * pole k) := by ring
  rw [this, invL]
  nlinarith [sq_nonneg (1 - ‖shellAt (up h k)‖⁻¹)]

theorem nS_add_le (p q : Fin 3 → ℝ) : nS (p - q) ≤ 2 * nS p + 2 * nS q := by
  simp only [nS, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (p j + q j)]

private theorem three_le {B x y z : ℝ} (hB : 1 ≤ B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h1 : x ≤ B ∨ y ≤ B) (h2 : x ≤ B ∨ z ≤ B) (h3 : y ≤ B ∨ z ≤ B) :
    x * x * y * z ≤ B ^ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have b0 : 0 ≤ B := by linarith
  have b2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have x2 := sq_nonneg x
  have y2 := sq_nonneg y
  have z2 := sq_nonneg z
  have b3 : 0 ≤ B ^ 3 := by positivity
  by_cases hxB : x ≤ B
  · rcases h3 with h | h
    · calc _ ≤ B * B * B * z := by gcongr
        _ ≤ B ^ 3 * z ^ 2 := by
          rw [show B * B * B = B ^ 3 by ring]
          exact mul_le_mul_of_nonneg_left (by nlinarith) b3
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) b3
    · calc _ ≤ B * B * y * B := by gcongr
        _ = B ^ 3 * y := by ring
        _ ≤ B ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) b3
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) b3
  · have hy' := h1.resolve_left hxB
    have hz' := h2.resolve_left hxB
    calc _ ≤ x * x * B * B := by gcongr
      _ = B ^ 2 * x ^ 2 := by ring
      _ ≤ B ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_right b2 x2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) b3

/-- The numbers of the lines of the eight places. -/
def places : List (List ℕ) := [[6, 7, 4, 5], [6, 7, 8, 5], [6, 7, 8, 6], [4, 7, 4, 5],
  [4, 7, 8, 5], [4, 7, 8, 6], [4, 5, 8, 5], [4, 5, 8, 6]]

theorem chords_props : ∀ b ∈ List.ofFn (chord rU), ∃ d, b.den = 3 :: d ∧ b.coef = 1 ∧
    props b.word = some (d.map propMom) ∧ b.word.length = 9 ∧
    d ∈ places := by
  have e : List.ofFn (chord rU) = [chord rU 0, chord rU 1, chord rU 2, chord rU 3, chord rU 4,
    chord rU 5, chord rU 6, chord rU 7] := by simp [List.ofFn_succ]
  intro b hb
  rw [e] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, rfl, rfl, rfl, by decide⟩

/-- The propagators of the electron at the moved energies. -/
theorem propS_electron (M : ℂ) (l : Fin 4 → ℂ) (hc : 0 ≤ c) (H : Apart a c h₁ h₃ hr q₁ q₃ r) :
    let S := propS M 1 (moms (up h₁ q₁) (up h₃ q₃) l (up hr r))
    S 4 ≤ 5 * gamS * invL h₁ q₁ ∧ S 5 ≤ 5 * gamS * invL h₃ q₃ ∧ S 6 ≤ 5 * gamS * invL hr r ∧
      S 7 ≤ 5 * gamS * invL (h₁ + hr) (q₁ + r) ∧ S 8 ≤ 5 * gamS * invL (h₃ + hr) (q₃ + r) := by
  intro S
  obtain ⟨p1, p3, pr, l1, l3, -, -, -, -, -, -⟩ := H
  have key (n : ℕ) (h : ℝ) (k : E4) (h0 : 0 ≤ h) (h1 : h ≤ 1)
      (hv : vecAt (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) (propMom n) = restE 1 + up h k)
      (hl : lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n = shellAt (up h k)) :
      S n ≤ 5 * gamS * invL h k := by
    have := prop_le h0 h1 k
    simp only [S, propS, hv, hl]
    simpa only [numE, ofReal_one, invL] using this
  refine ⟨key 4 h₁ q₁ p1 (by linarith) ?_ (lineVal_four _ _ _ _ _),
    key 5 h₃ q₃ p3 (by linarith) ?_ (lineVal_five _ _ _ _ _),
    key 6 hr r pr (by linarith) ?_ (lineVal_six _ _ _ _ _),
    key 7 (h₁ + hr) (q₁ + r) (by linarith) (by linarith) ?_ (by rw [lineVal_seven, up_add]),
    key 8 (h₃ + hr) (q₃ + r) (by linarith) (by linarith) ?_ (by rw [lineVal_eight, up_add])⟩
  all_goals
    try rw [← up_add]
    rw [vecAt_moms]
    funext μ
    simp [propMom, ext, k₁, k₃, rU]
    try ring

/-- The products of the propagators for the eight places. -/
private theorem places_le {S : ℕ → ℝ} {K B t4 t5 t6 t7 t8 : ℝ} (n : ∀ j, 0 ≤ S j) (K0 : 0 ≤ K)
    (hB1 : 1 ≤ B) (T4 : 1 ≤ t4) (T5 : 1 ≤ t5) (T6 : 1 ≤ t6) (T7 : 1 ≤ t7) (T8 : 1 ≤ t8)
    (b4 : t4 ≤ B) (b5 : t5 ≤ B) (s4 : S 4 ≤ K * t4) (s5 : S 5 ≤ K * t5) (s6 : S 6 ≤ K * t6)
    (s7 : S 7 ≤ K * t7) (s8 : S 8 ≤ K * t8) :
    ∀ d ∈ places, (d.map S).prod ≤ K ^ 4 * (B ^ 4 * (t6 * t6 * t7 * t8)) := by
  have n4 := n 4
  have n5 := n 5
  have n6 := n 6
  have n7 := n 7
  have n8 := n 8
  intro d hd
  simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · calc _ ≤ K * t6 * (K * t7 * (K * t4 * (K * t5))) := by gcongr
      _ = K ^ 4 * (1 * 1 * t4 * t5 * (1 * t6 * t7 * 1)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t6 * (K * t7 * (K * t8 * (K * t5))) := by gcongr
      _ = K ^ 4 * (1 * 1 * 1 * t5 * (1 * t6 * t7 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t6 * (K * t7 * (K * t8 * (K * t6))) := by gcongr
      _ = K ^ 4 * (1 * 1 * 1 * 1 * (t6 * t6 * t7 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t4 * (K * t7 * (K * t4 * (K * t5))) := by gcongr
      _ = K ^ 4 * (1 * t4 * t4 * t5 * (1 * 1 * t7 * 1)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t4 * (K * t7 * (K * t8 * (K * t5))) := by gcongr
      _ = K ^ 4 * (1 * 1 * t4 * t5 * (1 * 1 * t7 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t4 * (K * t7 * (K * t8 * (K * t6))) := by gcongr
      _ = K ^ 4 * (1 * 1 * 1 * t4 * (1 * t6 * t7 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t4 * (K * t5 * (K * t8 * (K * t5))) := by gcongr
      _ = K ^ 4 * (1 * t4 * t5 * t5 * (1 * 1 * 1 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * t4 * (K * t5 * (K * t8 * (K * t6))) := by gcongr
      _ = K ^ 4 * (1 * 1 * t4 * t5 * (1 * t6 * 1 * t8)) := by ring
      _ ≤ K ^ 4 * (B * B * B * B * (t6 * t6 * t7 * t8)) := by gcongr
      _ = _ := by ring

/-- The factors of the inner lines: at most one of them is large at a time. -/
theorem poles_le (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) (H : Apart a c h₁ h₃ hr q₁ q₃ r) {B : ℝ}
    (hB : B = 1 + (a / 4)⁻¹) : 1 ≤ B ∧ invL h₁ q₁ ≤ B ∧ invL h₃ q₃ ≤ B ∧
      invL hr r * invL hr r * invL (h₁ + hr) (q₁ + r) * invL (h₃ + hr) (q₃ + r) ≤
        B ^ 3 * (3 * (8 / c ^ 2)) * (1 + pole r + pole (q₁ + r) + pole (q₃ + r)) := by
  obtain ⟨p1, p3, pr, l1, l3, o1, o3, o2, nr, n1, n3⟩ := H
  have hB1 : 1 ≤ B := by
    rw [hB]
    have : 0 < (a / 4)⁻¹ := by positivity
    linarith
  have nr' : 0 < nS (tl r) := (sq_nonneg hr).trans_lt nr
  set t4 := invL h₁ q₁
  set t5 := invL h₃ q₃
  set t6 := invL hr r
  set t7 := invL (h₁ + hr) (q₁ + r)
  set t8 := invL (h₃ + hr) (q₃ + r)
  have T6 : 1 ≤ t6 := one_le_invL _ _
  have T7 : 1 ≤ t7 := one_le_invL _ _
  have T8 : 1 ≤ t8 := one_le_invL _ _
  have ha4 : 0 < a / 4 := by linarith
  have b4 : t4 ≤ B := hB ▸ invL_le ha4 p1 (by linarith) (by nlinarith [sq_nonneg h₁])
  have b5 : t5 ≤ B := hB ▸ invL_le ha4 p3 (by linarith) (by nlinarith [sq_nonneg h₃])
  have T4 : 1 ≤ t4 := one_le_invL _ _
  have T5 : 1 ≤ t5 := one_le_invL _ _
  have far {h h' : ℝ} {k k' : E4} (i0 : 0 ≤ h) (i1 : h ≤ 1) (j0 : 0 ≤ h') (j1 : h' ≤ 1)
      (hk : a ≤ nS (tl k - tl k')) : invL h k ≤ B ∨ invL h' k' ≤ B := by
    have := nS_add_le (tl k) (tl k')
    rcases le_total (nS (tl k)) (nS (tl k')) with h | h
    · exact .inr (hB ▸ invL_le ha4 j0 j1 (by linarith))
    · exact .inl (hB ▸ invL_le ha4 i0 i1 (by linarith))
  have e (k k' : E4) : tl (k + k') = tl k + tl k' := rfl
  have neg (p : Fin 3 → ℝ) : nS (-p) = nS p := by simp [nS]
  have f1 : t6 ≤ B ∨ t7 ≤ B := far pr (by linarith) (by linarith) (by linarith) (by
    rw [e, show tl r - (tl q₁ + tl r) = -tl q₁ by abel, neg]; nlinarith [sq_nonneg h₁])
  have f2 : t6 ≤ B ∨ t8 ≤ B := far pr (by linarith) (by linarith) (by linarith) (by
    rw [e, show tl r - (tl q₃ + tl r) = -tl q₃ by abel, neg]; nlinarith [sq_nonneg h₃])
  have f3 : t7 ≤ B ∨ t8 ≤ B := far (by linarith) (by linarith) (by linarith) (by linarith) (by
    rw [e, e, show tl q₁ + tl r - (tl q₃ + tl r) = -(tl (q₃ - q₁)) by
      funext j; simp [tl], neg]
    nlinarith [sq_nonneg (h₃ - h₁)])
  set Z := 1 + pole r + pole (q₁ + r) + pole (q₃ + r) with hZ
  have hs : t6 * t6 * t7 * t8 ≤ B ^ 3 * (3 * (8 / c ^ 2)) * Z := by
    refine (three_le hB1 T6 T7 T8 f1 f2 f3).trans ?_
    have a1 := invL_sq_le hc hc1 pr (by linarith) nr'
    have a2 := invL_sq_le hc hc1 (by linarith : 0 ≤ h₁ + hr) l1 n1
    have a3 := invL_sq_le hc hc1 (by linarith : 0 ≤ h₃ + hr) l3 n3
    have z0 := pole_nonneg r
    have z1 := pole_nonneg (q₁ + r)
    have z3 := pole_nonneg (q₃ + r)
    have c0 : 0 ≤ 8 / c ^ 2 := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 3 * (8 / c ^ 2) * Z = 8 / c ^ 2 * (1 + pole r) + 8 / c ^ 2 * (1 + pole (q₁ + r)) +
        8 / c ^ 2 * (1 + pole (q₃ + r)) + 8 / c ^ 2 * (2 * (pole r + pole (q₁ + r) +
          pole (q₃ + r))) := by rw [hZ]; ring
    rw [this]
    have : 0 ≤ 8 / c ^ 2 * (2 * (pole r + pole (q₁ + r) + pole (q₃ + r))) := by positivity
    linarith
  exact ⟨hB1, b4, b5, hs⟩

/-- **The eight places of the inner photon** have at most a double pole. -/
theorem chords_le {a c : ℝ} (M : ℂ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ C, 0 ≤ C ∧
    ∀ (h₁ h₃ hr : ℝ) (q₁ q₃ r : E4) (l : Fin 4 → ℂ) (i : ℕ → Fin 4),
      Apart a c h₁ h₃ hr q₁ q₃ r →
        ‖lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) 3 *
          openVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) (List.ofFn (chord rU)) i‖ ≤
            C * (1 + pole r + pole (q₁ + r) + pole (q₃ + r)) := by
  have g0 : 0 ≤ gamS := zero_le_one.trans gamS_parts.1
  set Q := ∑ u, ∑ ρ, ‖pauliE 1 u ρ‖ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 (u ρ : Fin 4) : ‖pauliE 1 u ρ‖ ≤ Q :=
    (Finset.single_le_sum (f := fun ρ => ‖pauliE 1 u ρ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)).trans (Finset.single_le_sum (f := fun u => ∑ ρ, ‖pauliE 1 u ρ‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  set B := 1 + (a / 4)⁻¹ with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨8 * (4 * Q * gamS ^ 10 * ((5 * gamS) ^ 4 * (B ^ 4 * (B ^ 3 * (3 * (8 / c ^ 2)))))),
    by positivity, fun h₁ h₃ hr q₁ q₃ r l i H => ?_⟩
  set m := moms (up h₁ q₁) (up h₃ q₃) l (up hr r) with hm
  obtain ⟨s4, s5, s6, s7, s8⟩ := propS_electron M l hc.le H
  obtain ⟨hB1, b4, b5, hs⟩ := poles_le ha hc hc1 H hB
  have nr := H.ner
  have hL3 : lineVal M m 3 ≠ 0 := by
    rw [hm, lineVal_three]
    intro h
    have := congrArg re h
    rw [dotC_up_re, sqE_eq, zero_re] at this
    nlinarith [sq_nonneg (r 0)]
  set K := 5 * gamS with hK
  have K0 : 0 ≤ K := by positivity
  have n (j : ℕ) := propS_nonneg M 1 m j
  have hd := places_le n K0 hB1 (one_le_invL _ _) (one_le_invL _ _) (one_le_invL _ _)
    (one_le_invL _ _) (one_le_invL _ _) b4 b5 s4 s5 s6 s7 s8
  set Z := 1 + pole r + pole (q₁ + r) + pole (q₃ + r) with hZ
  rw [openVal, ← List.sum_map_mul_left]
  refine (norm_sum_map_le _ _ (4 * Q * gamS ^ 10 * (K ^ 4 * (B ^ 4 *
    (B ^ 3 * (3 * (8 / c ^ 2)) * Z)))) fun b hb => ?_).trans (le_of_eq ?_)
  · obtain ⟨d, h1, h2, h3, h4, h5⟩ := chords_props b hb
    have h6 : lineVal M m 3 * (b.coef * (wordMat 1 m i b.word * pauliE 1 (i 3) (i 4)).trace *
        (b.den.map fun n => (lineVal M m n)⁻¹).prod) =
          (wordMat 1 m i b.word * pauliE 1 (i 3) (i 4)).trace *
            (d.map fun n => (lineVal M m n)⁻¹).prod := by
      rw [h1, h2, List.map_cons, List.prod_cons]
      field_simp
      simp
    have h7 := term_le M 1 m i (pauliE 1 (i 3) (i 4)) h3
    rw [h4] at h7
    rw [h6]
    refine h7.trans ?_
    have h8 := (hd d h5).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ B ^ 4)) (by positivity : 0 ≤ K ^ 4))
    have h9 : 0 ≤ (d.map (propS M 1 m)).prod := List.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact n v
    have := hQ1 (i 3) (i 4)
    gcongr
  · rw [List.length_ofFn]; push_cast; ring

/-- The whole line with its counterterms. -/
theorem lineAll_le {a c : ℝ} (s : ℝ) (M : ℂ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ C, 0 ≤ C ∧
    ∀ (h₁ h₃ hr : ℝ) (q₁ q₃ r : E4) (l : Fin 4 → ℂ) (v : Fin 3 → Fin 4) (u ρ : Fin 4),
      Apart a c h₁ h₃ hr q₁ q₃ r →
        ‖lineAll s M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) v u ρ‖ ≤
          C * (1 + pole r + pole (q₁ + r) + pole (q₃ + r)) := by
  obtain ⟨C, hC, hin⟩ := chords_le M ha hc hc1
  have g0 : 0 ≤ gamS := zero_le_one.trans gamS_parts.1
  set B := 1 + (a / 4)⁻¹ with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set K := 5 * gamS * B with hK
  have K0 : 0 ≤ K := by positivity
  set Q := ∑ u, ∑ ρ, ‖pauliE 1 u ρ‖ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set T := 4 * Q * gamS ^ 6 * (K * K) with hT
  set U := 2 * (4 * Q * gamS ^ 7 * (K * (K * K))) with hU
  set D := ‖4 * (s : ℂ) ^ 2‖ * (‖(waveOne s : ℂ)‖ * T + ‖(massOne s : ℂ)‖ * U) with hD
  have T0 : 0 ≤ T := by positivity
  have U0 : 0 ≤ U := by positivity
  have D0 : 0 ≤ D := by positivity
  refine ⟨4 * C + D, by positivity, fun h₁ h₃ hr q₁ q₃ r l v u ρ H => ?_⟩
  have hQ1 : ‖pauliE 1 u ρ‖ ≤ Q :=
    (Finset.single_le_sum (f := fun ρ => ‖pauliE 1 u ρ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)).trans (Finset.single_le_sum (f := fun u => ∑ ρ, ‖pauliE 1 u ρ‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  obtain ⟨-, b4, b5, -⟩ := poles_le ha hc hc1 H hB
  obtain ⟨s4, s5, -, -, -⟩ := propS_electron M l hc.le H
  set m := moms (up h₁ q₁) (up h₃ q₃) l (up hr r) with hm
  have s4' : propS M 1 m 4 ≤ K := s4.trans (mul_le_mul_of_nonneg_left b4 (by positivity))
  have s5' : propS M 1 m 5 ≤ K := s5.trans (mul_le_mul_of_nonneg_left b5 (by positivity))
  have n4 := propS_nonneg M 1 m 4
  have n5 := propS_nonneg M 1 m 5
  have z0 := pole_nonneg r
  have z1 := pole_nonneg (q₁ + r)
  have z3 := pole_nonneg (q₃ + r)
  set Z := 1 + pole r + pole (q₁ + r) + pole (q₃ + r) with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith
  have t1 : ‖openVal M m [treeTerm []] (idxAt v u ρ)‖ ≤ T := by
    have h := term_le M 1 m (idxAt v u ρ) (pauliE 1 u ρ) (w := (treeTerm []).word) (d := [4, 5])
      rfl
    have e : openVal M m [treeTerm []] (idxAt v u ρ) =
        (wordMat 1 m (idxAt v u ρ) (treeTerm []).word * pauliE 1 u ρ).trace *
          ([4, 5].map fun n => (lineVal M m n)⁻¹).prod := by
      simp only [openVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        treeTerm, Int.cast_one, one_mul]
      rfl
    rw [e]
    refine h.trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hT, show (treeTerm []).word.length + 1 = 6 from rfl]
    gcongr
  have t2 : ‖openVal M m (massTerms []) (idxAt v u ρ)‖ ≤ U := by
    have e : openVal M m (massTerms []) (idxAt v u ρ) =
        (wordMat 1 m (idxAt v u ρ) [ix 0, el k₁, el k₁, ix 1, el k₃, ix 2] *
          pauliE 1 u ρ).trace * ([4, 4, 5].map fun n => (lineVal M m n)⁻¹).prod +
        (wordMat 1 m (idxAt v u ρ) [ix 0, el k₁, ix 1, el k₃, el k₃, ix 2] *
          pauliE 1 u ρ).trace * ([4, 5, 5].map fun n => (lineVal M m n)⁻¹).prod := by
      simp only [openVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        massTerms, Int.cast_one, one_mul]
      rfl
    have h := term_le M 1 m (idxAt v u ρ) (pauliE 1 u ρ)
      (w := [ix 0, el k₁, el k₁, ix 1, el k₃, ix 2]) (d := [4, 4, 5]) rfl
    have h' := term_le M 1 m (idxAt v u ρ) (pauliE 1 u ρ)
      (w := [ix 0, el k₁, ix 1, el k₃, el k₃, ix 2]) (d := [4, 5, 5]) rfl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h h'
    have b : 4 * ‖pauliE 1 u ρ‖ * gamS ^ 7 * (propS M 1 m 4 * (propS M 1 m 4 * propS M 1 m 5)) ≤
        4 * Q * gamS ^ 7 * (K * (K * K)) := by gcongr
    have b' : 4 * ‖pauliE 1 u ρ‖ * gamS ^ 7 * (propS M 1 m 4 * (propS M 1 m 5 * propS M 1 m 5)) ≤
        4 * Q * gamS ^ 7 * (K * (K * K)) := by gcongr
    rw [e]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [hU, two_mul]
    exact add_le_add (h.trans b) (h'.trans b')
  have t3 : ‖4 * (s : ℂ) ^ 2 * (waveOne s * openVal M m [treeTerm []] (idxAt v u ρ) -
      massOne s * openVal M m (massTerms []) (idxAt v u ρ))‖ ≤ D := by
    rw [norm_mul, hD]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left t1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left t2 (norm_nonneg _))
  have t4 : ‖lineVal M m 3 * ∑ ν, openVal M m (List.ofFn (chord rU)) (idxIn v u ρ ν)‖ ≤
      4 * (C * Z) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ =>
      hin h₁ h₃ hr q₁ q₃ r l (idxIn v u ρ ν) H).trans (le_of_eq ?_))
    simp [hZ]
  refine (norm_add_le _ _).trans ((add_le_add t4 t3).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hZ1 D0]

/-- The three photons between the line and the loop. -/
theorem photV_le (M : ℂ) (l r : Fin 4 → ℂ) (ha : 0 < a) (o1 : a + h₁ ^ 2 ≤ nS (tl q₁))
    (o3 : a + h₃ ^ 2 ≤ nS (tl q₃)) (o2 : a + (h₃ - h₁) ^ 2 ≤ nS (tl (q₃ - q₁))) :
    ‖photV M (moms (up h₁ q₁) (up h₃ q₃) l r)‖ ≤
      a⁻¹ * ((q₁ 0 ^ 2 + a)⁻¹ * (q₃ 0 ^ 2 + a)⁻¹) := by
  have key (h : ℝ) (q : E4) (o : a + h ^ 2 ≤ nS (tl q)) :
      ‖dotC (up h q) (up h q)‖⁻¹ ≤ (q 0 ^ 2 + a)⁻¹ := by
    refine inv_anti₀ (by positivity) (le_trans ?_ (re_le_norm _))
    rw [dotC_up_re, sqE_eq]; linarith
  have e0 : lineVal M (moms (up h₁ q₁) (up h₃ q₃) l r) 0 = dotC (up h₁ q₁) (up h₁ q₁) := by
    simp [lineVal, sqAt, vecAt_moms, k₁]
  have e2 : lineVal M (moms (up h₁ q₁) (up h₃ q₃) l r) 2 = dotC (up h₃ q₃) (up h₃ q₃) := by
    simp [lineVal, sqAt, vecAt_moms, k₃]
  have e1 : lineVal M (moms (up h₁ q₁) (up h₃ q₃) l r) 1 =
      dotC (up (h₃ - h₁) (q₃ - q₁)) (up (h₃ - h₁) (q₃ - q₁)) := by
    have : vecAt (moms (up h₁ q₁) (up h₃ q₃) l r) (k₃ - k₁) = up (h₃ - h₁) (q₃ - q₁) := by
      rw [vecAt_moms]; funext μ
      simp only [k₁, k₃, up, Pi.sub_apply]
      split_ifs <;> simp <;> ring
    change sqAt _ (k₃ - k₁) = _
    rw [sqAt, this]
  rw [photV, e0, e1, e2, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv]
  have i1 := (key _ _ o2).trans (inv_anti₀ ha (le_add_of_nonneg_left (sq_nonneg ((q₃ - q₁) 0))))
  calc _ ≤ (q₁ 0 ^ 2 + a)⁻¹ * a⁻¹ * (q₃ 0 ^ 2 + a)⁻¹ := by
        have := key _ _ o1
        have := key _ _ o3
        gcongr
    _ = _ := by ring

/-- **The bound of the integrand** at fixed spatial parts of `q₁`, `q₃`: a product of a function of
the energies, of the loop momentum and of the inner photon. -/
theorem sumAll_le {a c : ℝ} {M : ℝ} (hM : 1 / 2 < M) (s : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hc1 : c ≤ 1) : ∃ C, 0 ≤ C ∧ ∀ (h₁ h₃ hr : ℝ) (q₁ q₃ l r : E4), Apart a c h₁ h₃ hr q₁ q₃ r →
      h₁ ≤ 1 / 2 → h₃ ≤ 1 / 2 →
        ‖sumAll s M (moms (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r))‖ ≤
          C * ((q₁ 0 ^ 2 + a)⁻¹ * (q₃ 0 ^ 2 + a)⁻¹) *
            ((fall l + fall (l + q₁) + fall (l + q₃)) *
              (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by
  obtain ⟨C₁, c1, l1⟩ := loopVal_le hM
  obtain ⟨C₂, c2, l2⟩ := lineAll_le s (M : ℂ) ha hc hc1
  refine ⟨1024 * (a⁻¹ * (C₁ * C₂)), by positivity, fun h₁ h₃ hr q₁ q₃ l r H i1 i3 => ?_⟩
  have z0 := pole_nonneg r
  have z1 := pole_nonneg (q₁ + r)
  have z3 := pole_nonneg (q₃ + r)
  have f0 := fall_nonneg l
  have f1 := fall_nonneg (l + q₁)
  have f3 := fall_nonneg (l + q₃)
  set Z := 1 + pole r + pole (q₁ + r) + pole (q₃ + r)
  set W := fall l + fall (l + q₁) + fall (l + q₃)
  have hW : 0 ≤ W := by positivity
  have hZ : 0 ≤ Z := by positivity
  rw [sumAll_eq s M rfl, norm_mul]
  have h1 := photV_le M (castE l) (up hr r) ha H.one H.three H.two
  have h2 : ‖∑ v, ∑ u, ∑ ρ, loopVal M (moms (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r))
      (idxAt v u ρ) * lineAll s M (moms (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r)) v u ρ‖ ≤
        ∑ _v : Fin 3 → Fin 4, ∑ _u : Fin 4, ∑ _ρ : Fin 4, C₁ * W * (C₂ * Z) := by
    refine norm_sum_le_of_le _ fun v _ => norm_sum_le_of_le _ fun u _ => norm_sum_le_of_le _
      fun ρ _ => ?_
    rw [norm_mul]
    exact mul_le_mul (l1 h₁ h₃ q₁ q₃ l _ _ H.pos₁ i1 H.pos₃ i3) (l2 h₁ h₃ hr q₁ q₃ r _ v u ρ H)
      (norm_nonneg _) (by positivity)
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  simp
  ring

end Line

end QED.FourLoop.LoopC

end
