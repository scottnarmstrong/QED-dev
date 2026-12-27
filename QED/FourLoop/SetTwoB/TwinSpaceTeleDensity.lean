/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTele
public import QED.FourLoop.SetTwoB.TwinSpaceTeleTotal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The integrand as a combination of the forty forms

For `0 < s < t` the spectral density of the two photon squares, multiplied by the closed form of the
photon with one vacuum polarization, is a combination of the forty forms with coefficients which
depend only on `s`, plus the derivative in `t` of an explicit function.
-/

@[expose] public section

open Real
namespace QED.ChainPilot.Twin.Space.Tele
noncomputable section
open Rows

variable {s t d x y : ℝ}

/-! ### The rational coefficients of the density -/

/-- One monomial of a coefficient over its denominator, in the variables `x, t`. -/
def monomial (q : Ratio) (r : ℤ × ℕ × ℕ) : Frac :=
  ⟨[[r.1]] :: (List.replicate (2 * r.2.1) [[1], [-1]] ++ (List.replicate r.2.2 [[0, 1]] ++
    (List.replicate (q.pows 0 + q.pows 2 + q.pows 4 + q.pows 5 + q.pows 6) [[], [1]] ++
      List.replicate (q.pows 5) [[-1]]))), q.den,
    [r.2.1, 2 * q.pows 0, 2 * q.pows 2, q.pows 6, 0, 0, q.pows 1, q.pows 3, q.pows 5, q.pows 4]⟩

/-- A coefficient of the density as a list of fractions. -/
def ofRatio (q : Ratio) : List Frac := q.top.map (monomial q)

theorem prodVal_replicate (f : Poly₂) : ∀ n, prodVal x y (List.replicate n f) = val₂ x y f ^ n
  | 0 => by simp [prodVal]
  | n + 1 => by rw [List.replicate_succ, prodVal, prodVal_replicate f n, pow_succ']

theorem monomial_val (hs : 0 < s) (h : s < t) (q : Ratio) (r : ℤ × ℕ × ℕ) :
    (monomial q r).val (root s) t = (r.1 : ℝ) * s ^ r.2.1 * t ^ r.2.2 /
      ((q.den : ℝ) * (s ^ q.pows 0 * t ^ q.pows 1 * (s + 4) ^ q.pows 2 * (t + 4) ^ q.pows 3 *
        (s + t + 4) ^ q.pows 4 * (s - t) ^ q.pows 5 * (s + 2) ^ q.pows 6)) := by
  obtain ⟨w, p, z, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have f₃ : val₂ (root s) t [[1], [], [1]] = 1 + root s ^ 2 := by simp [val₂, val₁]; ring
  have g : val₂ (root s) t [[-1]] = -1 := by simp [val₂, val₁]
  have g' : val₂ (root s) t [[r.1]] = r.1 := by simp [val₂, val₁]
  have e₂ : s + 2 = (1 + root s ^ 2) / root s := by
    have := l.es
    generalize root s = x at *
    rw [this]; field_simp; ring
  have m : ((-1 : ℝ) ^ q.pows 5)⁻¹ = (-1) ^ q.pows 5 := by rw [← inv_pow]; norm_num
  simp only [Frac.val, monomial, prodVal, prodVal_append, prodVal_replicate, low, factors, f₀, f₁,
    f₂, f₃, f₆, f₇, f₈, f₉, g, g', l.sf, l.sp, l.st, e₂, pow_zero, inv_one, one_mul, mul_one]
  have e : s ^ r.2.1 = (1 - root s) ^ (2 * r.2.1) / root s ^ r.2.1 := by
    nth_rw 1 [l.es]; rw [div_pow, ← pow_mul]
  have e' : s ^ q.pows 0 = (1 - root s) ^ (2 * q.pows 0) / root s ^ q.pows 0 := by
    nth_rw 1 [l.es]; rw [div_pow, ← pow_mul]
  rw [e, e']
  generalize root s = x at *
  rw [neg_eq_neg_one_mul w]
  simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow, inv_inv, m, pow_add, pow_mul]
  ring

theorem ofRatio_val (hs : 0 < s) (h : s < t) (q : Ratio) :
    sumVal (root s) t (ofRatio q) = q.eval s t := by
  have e : ∀ l : List (ℤ × ℕ × ℕ), sumVal (root s) t (l.map (monomial q)) =
      (l.map fun r => (r.1 : ℝ) * s ^ r.2.1 * t ^ r.2.2).sum /
      ((q.den : ℝ) * (s ^ q.pows 0 * t ^ q.pows 1 * (s + 4) ^ q.pows 2 * (t + 4) ^ q.pows 3 *
        (s + t + 4) ^ q.pows 4 * (s - t) ^ q.pows 5 * (s + 2) ^ q.pows 6)) := by
    intro l
    induction l with
    | nil => simp [sumVal]
    | cons r l ih => rw [List.map_cons, sumVal, ih, monomial_val hs h, List.map_cons,
        List.sum_cons, add_div]
  exact e q.top

/-! ### The functions which multiply the coefficients -/

/-- The eleven functions `readings` as combinations of the sixteen functions. -/
def readingCombs : List Comb := [
  [(0, ⟨[], 1, []⟩)],
  [(0, ⟨[], 1, [0, 0, 0, 0, 0, 0, 1]⟩)],
  [(0, ⟨[[[], [1]]], 1, [0, 1]⟩)],
  [(1, ⟨[], 2, [0, 0, 0, 0, 0, 0, 1]⟩), (0, ⟨[[[-1]]], 2, []⟩)],
  [(1, ⟨[[[], [1]]], 2, [0, 1, 0, 0, 0, 0, 1]⟩), (0, ⟨[[[], [-1]]], 2, [0, 1]⟩)],
  [(0, ⟨[[[-1], [2, 2], [-1]]], 1, [1, 0, 0, 0, 0, 0, 1]⟩), (6, ⟨[[[-2]]], 1, []⟩)],
  [(4, ⟨[], 1, []⟩)], [(5, ⟨[], 1, []⟩)], [(7, ⟨[], 1, []⟩)], [(8, ⟨[], 1, []⟩)],
  [(9, ⟨[], 1, []⟩)]]

/-- The product of a sum of fractions and a combination. -/
def spread : List Frac → Comb → Comb
  | [], _ => []
  | f :: l, c => Comb.times f c ++ spread l c

/-- The combination for the part of the density with both photons on the open line. -/
def openComb : List Ratio → List Comb → Comb
  | q :: l, c :: m => spread (ofRatio q) c ++ openComb l m
  | _, _ => []

/-- The four local densities of the first photon. -/
def localFirst : Fin 4 → Frac := ![
  ⟨[[[], [], [], [-4]]], 1, [0, 1, 1]⟩,
  ⟨[[[], [-1], [-1], [9], [-3]]], 1, [0, 2, 1]⟩,
  ⟨[[[], [-3], [1]]], 1, [0, 1]⟩,
  ⟨[[[], [], [], [-16], [-8]]], 1, [0, 1, 3]⟩]

/-- The four local densities of the second photon. -/
def localSecond : Fin 4 → Comb := ![
  [(0, ⟨[[[4, 2]]], 1, []⟩), (1, ⟨[[[-4, -8, -2]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩)],
  [(0, ⟨[[[4, 0, -3]]], 2, [0, 0, 0, 0, 0, 0, 1]⟩),
    (1, ⟨[[[-12, 6, 3]]], 2, [0, 0, 0, 0, 0, 0, 1, 1]⟩)],
  [(0, ⟨[[[0, -1]]], 2, []⟩), (1, ⟨[[[-2, 1]]], 2, [0, 0, 0, 0, 0, 0, 1]⟩)],
  [(0, ⟨[[[4]]], 1, []⟩), (1, ⟨[[[-24, -24, -4]]], 1, [0, 0, 0, 0, 0, 0, 1, 2]⟩)]]

/-- The local part of the density. -/
def localComb : Comb :=
  Comb.times (localFirst 0) (localSecond 1) ++ (Comb.times (localFirst 1) (localSecond 0) ++
    (Comb.times (localFirst 3) (localSecond 2) ++ Comb.times (localFirst 2) (localSecond 3)))

/-- The density. -/
def rhoComb : Comb := Comb.times ⟨[[[1], [-2], [1]], [[0, 1]]], 1, [1]⟩
  (openComb totalCoefs readingCombs ++ Comb.times ⟨[[[-1]]], 4, []⟩ localComb)

/-- The product of a combination with the function `arc`. -/
def arcComb : Comb → Comb
  | [] => []
  | r :: l => (match r.1 with
      | 0 => (3, r.2)
      | 1 => (2, r.2.mul ⟨[[[0, 1]], [[4, 1]]], 1, []⟩)
      | 4 => (10, r.2)
      | 5 => (11, r.2)
      | 6 => (12, r.2)
      | 7 => (13, r.2)
      | 8 => (14, r.2)
      | 9 => (15, r.2)
      | _ => r) :: arcComb l

/-- Only the constant, the root and the averages occur. -/
def plain (l : Comb) : Bool := l.all fun r => [0, 1, 4, 5, 6, 7, 8, 9].any fun i => i == r.1

/-- The dressed density minus the two parts of its reduction. -/
def residualTotal : Comb :=
  Comb.times ⟨[[[12, -5]]], 9, [0, 0, 0, 0, 0, 0, 2]⟩ rhoComb ++
    (Comb.times ⟨[[[-2, 1]]], 3, [0, 0, 0, 0, 0, 0, 3]⟩ (arcComb rhoComb) ++
      (lessRow rowTotal ++ lessCert certTotal))

theorem plain_rho : plain rhoComb = true := by decide +kernel

theorem residualTotal_zero : residualTotal.zero = true := by decide +kernel

/-! ### Their values -/

theorem spread_val {v : Fin 16 → ℝ} (c : Comb) : ∀ l,
    Comb.val x y v (spread l c) = sumVal x y l * Comb.val x y v c
  | [] => by simp [spread, Comb.val, sumVal]
  | f :: l => by rw [spread, Comb.val_append, Comb.val_times, spread_val c l, sumVal]; ring

theorem openComb_val (hs : 0 < s) (h : s < t) {v : Fin 16 → ℝ} : ∀ (l : List Ratio) (m : List Comb),
    Comb.val (root s) t v (openComb l m) =
      (List.zipWith (fun q u => q.eval s t * u) l (m.map (Comb.val (root s) t v))).sum
  | [], _ => by simp [openComb, Comb.val]
  | _ :: _, [] => by simp [openComb, Comb.val]
  | q :: l, c :: m => by
    rw [openComb, Comb.val_append, spread_val, ofRatio_val hs h, openComb_val hs h l m]
    simp

theorem tilted_eq (hs : 0 < s) (h : s < t) :
    tilted s t = 1 - (s - t) / t - 2 * average 0 (-1) 1 s t := by
  rw [averages.right s t hs (hs.trans h) h.ne, max_eq_right h.le]; ring

theorem readingCombs_val (hs : 0 < s) (h : s < t) :
    readingCombs.map (Comb.val (root s) t fun i => comp i s t) = readings s t := by
  have ht := hs.trans h
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have hm := l.hm
  have h₀ := l.ht
  simp only [readingCombs, readings, List.map, Comb.val, Frac.val, prodVal, low, factors, f₀, f₁,
    f₂, f₆, comp, Flow.entry, Flow.label, Fin.isValue, Matrix.cons_val, pow_zero, pow_one, inv_one,
    one_mul, mul_one, add_zero, tilted_eq hs h, phi_root hs, phi_disc ht, max_eq_right h.le, l.st]
  simp only [val₂, val₁, l.ew]
  push_cast
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
    (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
    (congrArg₂ _ ?_ rfl))))))))))
  all_goals field_simp
  all_goals try ring

theorem localFirst_val (hs : 0 < s) (h : s < t) :
    (localFirst 0).val (root s) t = locF s ∧ (localFirst 1).val (root s) t = locX s ∧
    (localFirst 2).val (root s) t = locM s ∧ (localFirst 3).val (root s) t = locN s := by
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have hm := l.hm
  have hl := l.hl
  have hr : 1 - root s ^ 2 ≠ 0 := by
    rw [show 1 - root s ^ 2 = (1 - root s) * (1 + root s) by ring]; exact mul_ne_zero hm hl
  have e₂ : phi₂ s = root s ^ 2 / ((1 - root s) ^ 2 * (1 + root s)) := by
    rw [phi₂, phi_root hs, disc_root hs]; field_simp; ring
  have e₃ : phi₃ s = root s ^ 3 / ((1 - root s) ^ 3 * (1 + root s) ^ 3) := by
    rw [phi₃, disc_root hs]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [localFirst, Frac.val, prodVal, low, factors, f₀, f₁, f₂, locF, locX, locM, locN, e₂,
      e₃, phi_root hs, Fin.isValue, Matrix.cons_val, pow_zero, pow_one, inv_one, one_mul, mul_one]
  all_goals
    simp only [val₂, val₁]
    push_cast
    generalize root s = x at l hx hm hl ⊢
    rw [l.es]
    field_simp
    ring

theorem localSecond_val (ht : 0 < t) (x : ℝ) (s : ℝ) :
    Comb.val x t (fun i => comp i s t) (localSecond 0) = locF t ∧
    Comb.val x t (fun i => comp i s t) (localSecond 1) = locX t ∧
    Comb.val x t (fun i => comp i s t) (localSecond 2) = locM t ∧
    Comb.val x t (fun i => comp i s t) (localSecond 3) = locN t := by
  have hD := (AverageMean.disc_pos ht).ne'
  have q := disc_sq ht
  have h₄ : t + 4 ≠ 0 := by positivity
  have f₆ : val₂ x t [[0, 1]] = t := by simp [val₂, val₁]
  have f₇ : val₂ x t [[4, 1]] = t + 4 := by simp [val₂, val₁]; ring
  have e₂ : phi₂ t = 1 / (2 * t) - disc t / (2 * (t * (t + 4))) := by
    rw [phi₂, phi_disc ht]; field_simp; linear_combination q
  have e₃ : phi₃ t = disc t / (t * (t + 4)) ^ 2 := by
    rw [phi₃, div_eq_div_iff (pow_ne_zero 3 hD) (by positivity)]
    linear_combination (-(disc t ^ 2) - t ^ 2 - 4 * t) * q
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [localSecond, Comb.val, Frac.val, prodVal, low, factors, f₆, f₇, locF, locX, locM,
      locN, e₂, e₃, phi_disc ht, comp, Fin.isValue, Matrix.cons_val, pow_zero, pow_one, inv_one,
      one_mul, mul_one, add_zero]
  all_goals
    simp only [val₂, val₁]
    push_cast
    generalize disc t = D
    field_simp
    ring

/-- **The density** as a combination of the sixteen functions. -/
theorem rhoComb_val (hs : 0 < s) (h : s < t) :
    Comb.val (root s) t (fun i => comp i s t) rhoComb = rho s t := by
  have ht := hs.trans h
  obtain ⟨a₀, a₁, a₂, a₃⟩ := localFirst_val hs h
  obtain ⟨b₀, b₁, b₂, b₃⟩ := localSecond_val ht (root s) s
  have hx := (root_pos hs).ne'
  have e : (⟨[[[1], [-2], [1]], [[0, 1]]], 1, [1]⟩ : Frac).val (root s) t = s * t := by
    have f₀ : val₂ (root s) t [[], [1]] = root s := by simp [val₂, val₁]
    have es := eq_root hs
    simp only [Frac.val, prodVal, low, factors, f₀]
    simp only [val₂, val₁]
    generalize root s = x at *
    rw [es]; push_cast; field_simp; ring
  have e' : (⟨[[[-1]]], 4, []⟩ : Frac).val (root s) t = -1 / 4 := by
    simp [Frac.val, prodVal, low, factors, val₂, val₁]; norm_num
  simp only [rhoComb, localComb, Comb.val_times, Comb.val_append, openComb_val hs h,
    readingCombs_val hs h, a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, e, e']
  rw [rho, openDensity, local₂]; ring

theorem arcComb_val (ht : 0 < t) : ∀ l, plain l = true →
    Comb.val x t (fun i => comp i s t) (arcComb l) =
      arc t * Comb.val x t (fun i => comp i s t) l
  | [], _ => by simp [arcComb, Comb.val]
  | r :: l, h => by
    have h' : (([0, 1, 4, 5, 6, 7, 8, 9] : List (Fin 16)).any fun i => i == r.1) = true ∧
        plain l = true := by simpa only [plain, List.all_cons, Bool.and_eq_true] using h
    have ih := arcComb_val ht l h'.2
    have hf : (⟨[[[0, 1]], [[4, 1]]], 1, []⟩ : Frac).val x t = t ^ 2 + 4 * t := by
      simp [Frac.val, prodVal, low, factors, val₂, val₁]; ring
    have q := disc_sq ht
    obtain ⟨i, f⟩ := r
    have hi : ∀ i : Fin 16, (([0, 1, 4, 5, 6, 7, 8, 9] : List (Fin 16)).any fun j => j == i) =
        true → i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide
    have e₁ : (t ^ 2 + 4 * t) * angle t = arc t * disc t := by
      rw [arc]; linear_combination (-angle t) * q
    rcases hi i h'.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [arcComb, Comb.val, ih, Frac.val_mul, hf] <;>
      generalize Comb.val x t (fun i => comp i s t) l = X <;>
      simp only [comp, Fin.isValue, Matrix.cons_val]
    case inr.inl => linear_combination f.val x t * e₁
    all_goals ring

/-! ### The integrand -/

/-- The closed form of the photon with one vacuum polarization in terms of `arc`. -/
theorem dressing_arc (ht : 0 < t) :
    dressing t = (12 - 5 * t) / (9 * t ^ 2) + (t - 2) / (3 * t ^ 3) * arc t := by
  have e : loopLog t = arc t / t := by
    have hq := sqrt_pos.mpr ht
    have h : disc t = t * loopRoot t := by
      rw [disc, loopRoot, show t ^ 2 + 4 * t = t ^ 2 * (1 + 4 / t) by field_simp,
        sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
    rw [loopLog, arc, angle, h]; field_simp
  rw [dressing_closed ht, e]; field_simp; ring

/-- **The coefficients of the integrand.** -/
def total (l : Fin 40) (s : ℝ) : ℝ := entryAt rowTotal l (root s)

/-- **The certificate of the integrand.** -/
def tailTotal (s t : ℝ) : ℝ := tailVal s t certTotal

/-- The integrand as a combination of forms and of a derivative in `t`. -/
theorem dressed_rho (hs : 0 < s) (h : s < t) : dressing t * rho s t =
    ∑ l, total l s * form l s t + tailSecond s t certTotal := by
  have ht := hs.trans h
  have z := Comb.val_zero (v := fun i => comp i s t) (good hs h) residualTotal_zero
  have e : (⟨[[[12, -5]]], 9, [0, 0, 0, 0, 0, 0, 2]⟩ : Frac).val (root s) t =
      (12 - 5 * t) / (9 * t ^ 2) := by
    simp [Frac.val, prodVal, low, factors, val₂, val₁]; field_simp; ring
  have e' : (⟨[[[-2, 1]]], 3, [0, 0, 0, 0, 0, 0, 3]⟩ : Frac).val (root s) t =
      (t - 2) / (3 * t ^ 3) := by
    simp [Frac.val, prodVal, low, factors, val₂, val₁]; field_simp; ring
  simp only [residualTotal, Comb.val_append, Comb.val_times, lessRow_val hs h, lessCert_val hs h,
    arcComb_val ht _ plain_rho, rhoComb_val hs h, e, e'] at z
  simp only [total, ← rowVal_eq, dressing_arc ht]
  linear_combination z

/-- **The reduction of the integrand.** The dressed density minus a combination of the forty forms
is the derivative in `t` of the certificate. -/
theorem telescope_total (hs : 0 < s) (h : s < t) :
    HasDerivAt (fun t => tailTotal s t)
      (dressing t * rho s t - ∑ l, total l s * form l s t) t :=
  (tail_second hs h _).congr_deriv (by rw [dressed_rho hs h]; ring)

/-- The same in the variable `d = t - s`. -/
theorem telescope_total_line (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (fun d => tailTotal s (s + d))
      (dressing (s + d) * rho s (s + d) - ∑ l, total l s * form l s (s + d)) d :=
  (telescope_total hs (lt_add_of_pos_right s hd)).comp_const_add s d

end
end QED.ChainPilot.Twin.Space.Tele
end
