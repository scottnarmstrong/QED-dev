/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualCode
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A finite test for the residual of linear differential equations

For packed polynomials `D`, `N i j`, `P j`, `F i` with integer coefficients the test bounds every
coefficient of `D P_i' - ∑ j, N i j P_j - F i`. The second test does the same for
`2 ^ m D J' - ∑ i, ∑ j, C i j P_i Q_j`, where `J` approximates the integral of a bilinear form.
Both are meant for `decide +kernel`. They imply bounds of the residuals on `[-1, 1]`.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset

/-- The polynomial zero. -/
def nil : Code := ⟨0, 0⟩

/-- One equation: the coefficients of the residual are at most `2 ^ e`; the inhomogeneous term and
the row of the matrix. -/
structure Row where
  e : ℕ
  f : Code
  terms : List Code

/-- A long number given by pieces of `s` binary digits, the lowest piece first. -/
def join (s : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun x y => Nat.add x (Nat.shiftLeft y s)) 0

noncomputable section

/-- The positive (`true`) or negative part of the value of `∑ j, N_j P_j` at `2 ^ w`. -/
def cross (b a w : ℕ) (s : Bool) (N P : List Code) : ℕ :=
  List.rec (fun _ => 0) (fun c _ ih P => List.rec 0 (fun p P _ => Nat.add (Nat.add
    (Nat.mul (up b w c) (cond s (up a w p) (dn a w p)))
    (Nat.mul (dn b w c) (cond s (dn a w p) (up a w p)))) (ih P)) P) N P

/-- The positive (`true`) or negative part of the value of `∑ i, P_i ∑ j, C_ij Q_j`. -/
def pairing (b a a' w : ℕ) (s : Bool) (C : List (List Code)) (P Q : List Code) : ℕ :=
  List.rec (fun _ => 0) (fun c _ ih P => List.rec 0 (fun p P _ => Nat.add (Nat.add
    (Nat.mul (up a w p) (cross b a' w s c Q))
    (Nat.mul (dn a w p) (cross b a' w (not s) c Q))) (ih P)) P) C P

/-- The number of all coefficients. -/
def size (l : List Code) : ℕ := List.rec 0 (fun c _ ih => Nat.add c.len ih) l

/-- A bound of the coefficients of `∑ i, P_i ∑ j, C_ij Q_j`. -/
def weight (b a a' : ℕ) (C : List (List Code)) (P : List Code) : ℕ :=
  List.rec (fun _ => 0) (fun c _ ih P => List.rec 0 (fun p P _ => Nat.add
    (Nat.mul p.len (Nat.mul (Nat.pow 2 a)
      (Nat.mul (size c) (Nat.mul (Nat.pow 2 b) (Nat.pow 2 a'))))) (ih P)) P) C P

/-- The common part of both tests: the coefficients of `2 ^ m D c' - S` with indices from `q` to
`q + n - 1` are at most `2 ^ e` and the others vanish, if `S` has the value `sp - sn` at `2 ^ w`
and coefficients at most `t`. -/
def close (b a w q n e m : ℕ) (D c : Code) (sp sn t : ℕ) : Bool :=
  and (Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.pow 2 m) (Nat.mul D.len (Nat.mul (Nat.pow 2 b)
      (Nat.mul c.len (Nat.pow 2 a))))) t) (Nat.pow 2 (Nat.add e 1))) (Nat.pow 2 w))
    (test w (Nat.add q 1) n e
      (Nat.add (Nat.mul (Nat.pow 2 m) (Nat.add (Nat.mul (up b w D) (upS a w c))
        (Nat.mul (dn b w D) (dnS a w c)))) (Nat.mul (Nat.pow 2 w) sn))
      (Nat.add (Nat.mul (Nat.pow 2 m) (Nat.add (Nat.mul (up b w D) (dnS a w c))
        (Nat.mul (dn b w D) (upS a w c)))) (Nat.mul (Nat.pow 2 w) sp)))

/-- The test of one linear equation. -/
def row (b a w q n : ℕ) (D : Code) (P : List Code) (c : Code) (r : Row) : Bool :=
  close b a w q n r.e 0 D c (Nat.add (cross b a w true r.terms P) (up a w r.f))
    (Nat.add (cross b a w false r.terms P) (dn a w r.f))
    (Nat.add (Nat.mul (size r.terms) (Nat.mul (Nat.pow 2 b) (Nat.pow 2 a))) (Nat.pow 2 a))

/-- **The test of a linear system.** The width of the coefficients of `D` and of the matrix is
`b`, that of `P` and of the inhomogeneous terms is `a`; products are formed with the width `w`. -/
def rows (b a w q n : ℕ) (D : Code) (P C : List Code) (R : List Row) : Bool :=
  List.rec (fun _ => true) (fun c _ ih R => List.rec false
    (fun r R _ => and (row b a w q n D P c r) (ih R)) R) C R

/-- **The test of the integral of a bilinear form.** The width of `J` is `a₀`. -/
def bilinear (b a a' a₀ w q n e m : ℕ) (D J : Code) (C : List (List Code)) (P Q : List Code) :
    Bool :=
  close b a₀ w q n e m D J (pairing b a a' w true C P Q) (pairing b a a' w false C P Q)
    (weight b a a' C P)

/-- The polynomial `∑ j, N_j P_j`. -/
def crossPoly (b a : ℕ) : List Code → List Code → ℤ[X]
  | c :: N, p :: P => poly b c * poly a p + crossPoly b a N P
  | _, _ => 0

/-- The polynomial `∑ i, P_i ∑ j, C_ij Q_j`. -/
def pairPoly (b a a' : ℕ) (Q : List Code) : List (List Code) → List Code → ℤ[X]
  | c :: C, p :: P => poly a p * crossPoly b a' c Q + pairPoly b a a' Q C P
  | _, _ => 0

/-! ### Values and bounds of the sums -/

theorem cross_cons (b a w : ℕ) (s : Bool) (c p : Code) (N P : List Code) :
    cross b a w s (c :: N) (p :: P) =
      up b w c * cond s (up a w p) (dn a w p) + dn b w c * cond s (dn a w p) (up a w p) +
        cross b a w s N P := rfl

theorem cross_value {w : ℕ} (hw : 0 < w) (b a : ℕ) : ∀ N P : List Code,
    (cross b a w true N P : ℤ) - cross b a w false N P = (crossPoly b a N P).eval (2 ^ w)
  | [], _ => by simp [cross, crossPoly]
  | _ :: _, [] => by simp [cross, crossPoly]
  | c :: N, p :: P => by
    rw [cross_cons, cross_cons, crossPoly, eval_add, eval_mul, ← cross_value hw b a N P,
      ← value hw, ← value hw]
    simp only [cond_true, cond_false]
    push_cast; ring

theorem size_cons (c : Code) (N : List Code) : size (c :: N) = c.len + size N := rfl

theorem cross_le (b a : ℕ) : ∀ (N P : List Code) (k : ℕ),
    |(crossPoly b a N P).coeff k| ≤ (size N * (2 ^ b * 2 ^ a) : ℕ)
  | [], _, k => by simp only [crossPoly, coeff_zero, abs_zero]; positivity
  | _ :: _, [], k => by simp only [crossPoly, coeff_zero, abs_zero]; positivity
  | c :: N, p :: P, k => by
    rw [crossPoly, coeff_add, size_cons]
    have h1 := coeff_mul_le b c (coeff_poly_le a p) k
    have h2 := cross_le b a N P k
    push_cast at h2 ⊢
    linarith [abs_add_le ((poly b c * poly a p).coeff k) ((crossPoly b a N P).coeff k)]

theorem pairing_cons (b a a' w : ℕ) (s : Bool) (c : List Code) (p : Code) (C : List (List Code))
    (P Q : List Code) : pairing b a a' w s (c :: C) (p :: P) Q =
      up a w p * cross b a' w s c Q + dn a w p * cross b a' w (!s) c Q +
        pairing b a a' w s C P Q := rfl

theorem pairing_value {w : ℕ} (hw : 0 < w) (b a a' : ℕ) (Q : List Code) :
    ∀ (C : List (List Code)) (P : List Code),
    (pairing b a a' w true C P Q : ℤ) - pairing b a a' w false C P Q =
      (pairPoly b a a' Q C P).eval (2 ^ w)
  | [], _ => by simp [pairing, pairPoly]
  | _ :: _, [] => by simp [pairing, pairPoly]
  | c :: C, p :: P => by
    rw [pairing_cons, pairing_cons, pairPoly, eval_add, eval_mul,
      ← pairing_value hw b a a' Q C P, ← value hw, ← cross_value hw]
    simp only [Bool.not_true, Bool.not_false]
    push_cast; ring

theorem weight_cons (b a a' : ℕ) (c : List Code) (p : Code) (C : List (List Code))
    (P : List Code) : weight b a a' (c :: C) (p :: P) =
      p.len * (2 ^ a * (size c * (2 ^ b * 2 ^ a'))) + weight b a a' C P := rfl

theorem pairing_le (b a a' : ℕ) (Q : List Code) : ∀ (C : List (List Code)) (P : List Code) (k : ℕ),
    |(pairPoly b a a' Q C P).coeff k| ≤ (weight b a a' C P : ℕ)
  | [], _, k => by simp [pairPoly]
  | _ :: _, [], k => by simp [pairPoly]
  | c :: C, p :: P, k => by
    rw [pairPoly, coeff_add, weight_cons]
    have h1 := coeff_mul_le a p (cross_le b a' c Q) k
    have h2 := pairing_le b a a' Q C P k
    push_cast at h1 h2 ⊢
    linarith [abs_add_le ((poly a p * crossPoly b a' c Q).coeff k)
      ((pairPoly b a a' Q C P).coeff k)]

/-! ### The tests bound the coefficients -/

theorem close_sound {b a w q n e m : ℕ} {D c : Code} {sp sn t : ℕ} {S : ℤ[X]}
    (hv : 0 < w → (sp : ℤ) - sn = S.eval (2 ^ w)) (ht : ∀ k, |S.coeff k| ≤ (t : ℕ))
    (h : close b a w q n e m D c sp sn t = true) (k : ℕ) :
    let r := C (2 ^ m) * (poly b D * derivative (poly a c)) - S
    |r.coeff k| ≤ 2 ^ e ∧ (k < q ∨ q + n ≤ k → r.coeff k = 0) := by
  intro r
  rw [close, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  replace h1 : 2 ^ m * (D.len * (2 ^ b * (c.len * 2 ^ a))) + t + 2 ^ (e + 1) ≤ 2 ^ w :=
    Nat.le_of_ble_eq_true h1
  have hew : e + 1 ≤ w := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hw : 0 < w := by omega
  have hX : X * r = C (2 ^ m) * (poly b D * (X * derivative (poly a c))) - X * S := by
    simp only [r]; ring
  have key := test_sound (r := X * r) hw ?_ ?_ h1 h2 (k + 1)
  · rw [coeff_X_mul] at key
    refine ⟨key.1, fun hk => key.2 ?_⟩
    change k + 1 < q + 1 ∨ q + 1 + n ≤ k + 1
    omega
  · have h3 : (X * S).eval ((2 : ℤ) ^ w) = 2 ^ w * S.eval (2 ^ w) := by rw [eval_mul, eval_X]
    rw [hX, eval_sub, h3, eval_mul, eval_mul, ← value hw, ← valueS, ← hv hw]
    simp only [eval_C, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    push_cast; ring
  · intro j
    rw [hX, coeff_sub, coeff_C_mul]
    have h3 := coeff_mul_le b D (coeff_slope_le a c) j
    have h4 : |(X * S).coeff j| ≤ (t : ℤ) := by
      rcases j with _ | j
      · simp
      · rw [coeff_X_mul]; exact ht j
    have h5 : |2 ^ m * (poly b D * (X * derivative (poly a c))).coeff j| ≤
        2 ^ m * ((D.len : ℤ) * (2 ^ b * ((c.len : ℤ) * 2 ^ a))) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ m)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    push_cast
    exact (abs_sub _ _).trans (add_le_add h5 h4)

theorem rows_get {b a w q n : ℕ} {D : Code} {P : List Code} : ∀ {C : List Code} {R : List Row},
    rows b a w q n D P C R = true → ∀ i (hi : i < C.length) (hR : i < R.length),
      row b a w q n D P C[i] R[i] = true
  | [], _, _, _, hi, _ => absurd hi (by simp)
  | _ :: _, [], _, _, _, hR => absurd hR (by simp)
  | c :: C, r :: R, h, i, hi, hR => by
    have h' : (row b a w q n D P c r && rows b a w q n D P C R) = true := h
    rw [Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact h'.1
    · exact rows_get h'.2 i (by simpa using hi) (by simpa using hR)

theorem rows_length {b a w q n : ℕ} {D : Code} {P : List Code} : ∀ {C : List Code} {R : List Row},
    rows b a w q n D P C R = true → C.length ≤ R.length
  | [], _, _ => by simp
  | _ :: _, [], h => absurd (show false = true from h) (by simp)
  | c :: C, r :: R, h => by
    have h' : (row b a w q n D P c r && rows b a w q n D P C R) = true := h
    rw [Bool.and_eq_true] at h'
    simpa using rows_length h'.2

/-! ### Real functions -/

/-- The real function of a packed polynomial with the scale `2 ^ p`. -/
def val (a p : ℕ) (c : Code) (x : ℝ) : ℝ := aeval x (poly a c) / 2 ^ p

/-- Its derivative. -/
def der (a p : ℕ) (c : Code) (x : ℝ) : ℝ := aeval x (derivative (poly a c)) / 2 ^ p

theorem hasDerivAt_val (a p : ℕ) (c : Code) (x : ℝ) :
    HasDerivAt (val a p c) (der a p c x) x :=
  HasDerivAt.div_const (Polynomial.hasDerivAt_aeval (poly a c) x) _

theorem val_nil (a p : ℕ) (x : ℝ) : val a p nil x = 0 := by simp [val, poly, nil]

/-- A polynomial with bounded coefficients of indices from `q` to `q + n - 1`. -/
theorem aeval_le {r : ℤ[X]} {q n e : ℕ}
    (h : ∀ k, |r.coeff k| ≤ 2 ^ e ∧ (k < q ∨ q + n ≤ k → r.coeff k = 0)) {x : ℝ} (hx : |x| ≤ 1) :
    |aeval x r| ≤ n * 2 ^ e * |x| ^ q := by
  have hd : r.natDegree < q + n + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => (h k).2 (Or.inr hk.le))
  rw [aeval_eq_sum_range' hd, sum_range_succ, (h (q + n)).2 (Or.inr le_rfl), zero_smul, add_zero,
    sum_range_add, sum_eq_zero fun k hk => by
      rw [(h k).2 (Or.inl (mem_range.mp hk)), zero_smul], zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht : ∀ k ∈ range n, |r.coeff (q + k) • x ^ (q + k)| ≤ 2 ^ e * |x| ^ q := by
    intro k _
    rw [zsmul_eq_mul, abs_mul, abs_pow, pow_add]
    have h1 : |((r.coeff (q + k) : ℤ) : ℝ)| ≤ 2 ^ e := by exact_mod_cast (h (q + k)).1
    have h2 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    exact mul_le_mul h1 (mul_le_of_le_one_right (by positivity) h2) (by positivity) (by positivity)
  refine (sum_le_sum ht).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem aeval_cross (b a : ℕ) (x : ℝ) : ∀ N P : List Code, aeval x (crossPoly b a N P) =
    ∑ j ∈ range P.length, aeval x (poly b (N.getD j nil)) * aeval x (poly a (P.getD j nil))
  | [], P => by simp [crossPoly, poly, nil]
  | _ :: _, [] => by simp [crossPoly]
  | c :: N, p :: P => by
    rw [crossPoly, map_add, map_mul, aeval_cross b a x N P, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem aeval_pair (b a a' : ℕ) (Q : List Code) (x : ℝ) : ∀ (C : List (List Code)) (P : List Code),
    aeval x (pairPoly b a a' Q C P) = ∑ i ∈ range P.length, aeval x (poly a (P.getD i nil)) *
      ∑ j ∈ range Q.length, aeval x (poly b ((C.getD i []).getD j nil)) *
        aeval x (poly a' (Q.getD j nil))
  | [], P => by simp [pairPoly, poly, nil]
  | _ :: _, [] => by simp [pairPoly]
  | c :: C, p :: P => by
    rw [pairPoly, map_add, map_mul, aeval_pair b a a' Q x C P, aeval_cross, List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

/-- **The residual of a linear system.** -/
theorem linear_sound {b a w q n p N : ℕ} {D : Code} {P : List Code} {R : List Row}
    (hN : P.length = N) (h : rows b a w q n D P P R = true) (i : Fin N) {x : ℝ} (hx : |x| ≤ 1) :
    |val b 0 D x * der a p (P.getD i nil) x -
        ∑ j : Fin N, val b 0 ((R.getD i ⟨0, nil, []⟩).terms.getD j nil) x *
          val a p (P.getD j nil) x - val a p (R.getD i ⟨0, nil, []⟩).f x| ≤
      n * 2 ^ (R.getD i ⟨0, nil, []⟩).e / 2 ^ p * |x| ^ q := by
  have hi : (i : ℕ) < P.length := hN ▸ i.2
  have hR : (i : ℕ) < R.length := hi.trans_le (rows_length h)
  have hr := rows_get h i hi hR
  rw [List.getD_eq_getElem _ _ hR, List.getD_eq_getElem _ _ hi]
  set r := R[(i : ℕ)]
  set c := P[(i : ℕ)]
  have hs := aeval_le (close_sound (S := crossPoly b a r.terms P + poly a r.f) (fun hw => ?_)
    (fun k => ?_) hr) hx
  · rw [map_sub, map_mul, map_mul, map_add, aeval_cross, hN, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval x (poly b (r.terms.getD j nil)) * aeval x (poly a (P.getD j nil)))] at hs
    have hp : (0 : ℝ) < 2 ^ p := by positivity
    rw [show (n : ℝ) * 2 ^ r.e / 2 ^ p * |x| ^ q = n * 2 ^ r.e * |x| ^ q / 2 ^ p by ring,
      le_div_iff₀ hp]
    refine le_trans (le_of_eq ?_) hs
    rw [← abs_of_pos hp, ← abs_mul]
    congr 1
    simp only [val, der, pow_zero, div_one, map_one, one_mul, sub_mul, sum_mul]
    have hsum : ∀ j : Fin N, aeval x (poly b (r.terms.getD j nil)) *
        (aeval x (poly a (P.getD j nil)) / 2 ^ p) * 2 ^ p =
        aeval x (poly b (r.terms.getD j nil)) * aeval x (poly a (P.getD j nil)) := by
      intro j; field_simp
    rw [sum_congr rfl fun j _ => hsum j]
    field_simp
    ring
  · have h1 := cross_value hw b a r.terms P
    have h2 := value hw a r.f
    rw [eval_add, ← h1, ← h2]
    simp only [Nat.add_eq]; push_cast; ring
  · rw [coeff_add]
    have h1 := cross_le b a r.terms P k
    have h2 := coeff_poly_le a r.f k
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    push_cast at h1 ⊢
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **The residual of the integral of a bilinear form.** The scales of the two factors are
`2 ^ p` and `2 ^ p'`, that of the integral is `2 ^ s` with `s + m = p + p'`. -/
theorem bilinear_sound {b a a' a₀ w q n e m p p' s : ℕ} {D J : Code} {C : List (List Code)}
    {P Q : List Code} (hs : s + m = p + p') (h : bilinear b a a' a₀ w q n e m D J C P Q = true)
    {x : ℝ} (hx : |x| ≤ 1) :
    |val b 0 D x * der a₀ s J x - ∑ i : Fin P.length, ∑ j : Fin Q.length,
        val b 0 ((C.getD i []).getD j nil) x * val a p (P.getD i nil) x *
          val a' p' (Q.getD j nil) x| ≤ n * 2 ^ e / 2 ^ (p + p') * |x| ^ q := by
  have hb := aeval_le (close_sound (S := pairPoly b a a' Q C P)
    (fun hw => pairing_value hw b a a' Q C P) (pairing_le b a a' Q C P) h) hx
  rw [map_sub, map_mul, map_mul, aeval_pair, aeval_C] at hb
  have hp : (0 : ℝ) < 2 ^ (p + p') := by positivity
  rw [show (n : ℝ) * 2 ^ e / 2 ^ (p + p') * |x| ^ q = n * 2 ^ e * |x| ^ q / 2 ^ (p + p') by ring,
    le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) hb
  rw [← abs_of_pos hp, ← abs_mul]
  congr 1
  rw [sub_mul]
  congr 1
  · simp only [val, der, pow_zero, div_one]
    rw [← hs, pow_add]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    field_simp
  · rw [← Fin.sum_univ_eq_sum_range (fun i => aeval x (poly a (P.getD i nil)) *
      ∑ j ∈ range Q.length, aeval x (poly b ((C.getD i []).getD j nil)) *
        aeval x (poly a' (Q.getD j nil))), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => aeval x (poly b ((C.getD i []).getD j nil)) *
        aeval x (poly a' (Q.getD j nil))), sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [val, pow_zero, div_one, pow_add]
    field_simp

end
end QED.Quadrature.Residual
end
