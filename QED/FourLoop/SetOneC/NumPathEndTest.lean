/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumPathEnd
public import QED.Quadrature.ResidualRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The last panel: finite tests

The system `Y' = G Y`, `G i j = N i j / D`, is given by lists of integers, with a simple zero of
`D` at `t = 0`. The approximate solution on `(0, b]` is
`∑ k < 4, log (t / b) ^ k * p k (t / b)` with packed polynomials `p k`; the levels are functions of
one larger system (`levels`). `end_panel` bounds the error of the value at `t = 0` of a function
without a pole in its equation. All hypotheses except the system and the error at `t = b` are
finite tests, meant for `decide +kernel`.
-/

@[expose] public section

open MeasureTheory Set Real Finset

namespace QED.FourLoop.DressedLoop.Num.PathEnd

open QED.Quadrature.Residual

noncomputable section

/-! ### Operations on lists of coefficients -/

/-- The coefficients of `u l + v l'`. -/
def lin (u v : ℤ) : List ℤ → List ℤ → List ℤ
  | [], l' => l'.map (v * ·)
  | c :: l, [] => (u * c) :: lin u v l []
  | c :: l, c' :: l' => (u * c + v * c') :: lin u v l l'

theorem lval_map (v : ℤ) (t : ℝ) : ∀ l : List ℤ, lval (l.map (v * ·)) t = v * lval l t
  | [] => by simp
  | c :: l => by
    rw [List.map_cons, lval_cons, lval_cons, lval_map v t l]
    push_cast
    ring

theorem lval_lin (u v : ℤ) (t : ℝ) : ∀ l l' : List ℤ,
    lval (lin u v l l') t = u * lval l t + v * lval l' t
  | [], l' => by rw [lin, lval_map, lval_nil, mul_zero, zero_add]
  | c :: l, [] => by
    rw [lin, lval_cons, lval_cons, lval_lin u v t l [], lval_nil]
    push_cast
    ring
  | c :: l, c' :: l' => by
    rw [lin, lval_cons, lval_cons, lval_cons, lval_lin u v t l l']
    push_cast
    ring

/-- The constant coefficient. -/
def first (l : List ℤ) : ℤ := l.getD 0 0

theorem lval_first (l : List ℤ) (t : ℝ) : lval l t = first l + t * lval l.tail t := by
  cases l <;> simp [first]

theorem getD_table {α : Type*} (f : ℕ → α) (x : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i x = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- A packed polynomial without constant coefficient vanishes at zero. The empty code is a separate
case, because `coef` is meaningful only below the length. -/
theorem val_zero (a p : ℕ) (c : Code) (h : c.len = 0 ∨ coef a c 0 = 0) : val a p c 0 = 0 := by
  rw [QED.Quadrature.Residual.val, poly, map_sum, sum_eq_zero, zero_div]
  intro k hk
  rcases k with _ | k
  · have h0 : c.len ≠ 0 := (Finset.mem_range.mp hk).ne'
    simp [h.resolve_left h0]
  · simp

/-! ### The regular part of the matrix -/

/-- The entry of the numerators. -/
def entry (G : List (List (List ℤ))) (i j : ℕ) : List ℤ := (G.getD i []).getD j []

/-- The numerators of the regular part: `(D₀ G i j - G i j (0) D₁) / t`, where the denominator is
`t D₁` and `D₀ = D₁ 0`. -/
def regNum (N : ℕ) (d₁ : List ℤ) (G : List (List (List ℤ))) : List (List (List ℤ)) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    lin (first d₁) (-first (entry G i j)) (entry G i j).tail d₁.tail

/-- The denominator `D₀ D₁` of the regular part. -/
def regDen (d₁ : List ℤ) : List ℤ := d₁.map (first d₁ * ·)

/-- The residue matrix. -/
def res {N : ℕ} (d₁ : List ℤ) (G : List (List (List ℤ))) (i j : Fin N) : ℝ :=
  first (entry G i j) / first d₁

theorem gmat_split {N : ℕ} {d₁ : List ℤ} {G : List (List (List ℤ))} {t : ℝ} (ht : t ≠ 0)
    (h0 : first d₁ ≠ 0) (h1 : lval d₁ t ≠ 0) (i j : Fin N) :
    gmat (0 :: d₁) G t i j =
      res d₁ G i j / t + gmat (regDen d₁) (regNum N d₁ G) t i j := by
  have h0' : (first d₁ : ℝ) ≠ 0 := by exact_mod_cast h0
  have e1 := lval_first (entry G i j) t
  have e2 := lval_first d₁ t
  rw [gmat, gmat, regNum, regDen, getD_table _ _ i.2, getD_table _ _ j.2, lval_lin, lval_map,
    lval_cons, res, ← entry, Int.cast_zero, zero_add]
  push_cast
  have h2 : (first d₁ : ℝ) + t * lval d₁.tail t ≠ 0 := e2 ▸ h1
  rw [e1, e2]
  field_simp
  ring

/-! ### The levels as one system -/

/-- The numerators of the system of the levels: the matrix `G` in every level, and the term
`-(k + 1) / t` which couples the level `k` to the level `k + 1`. -/
def level (N : ℕ) (d₁ : List ℤ) (G : List (List (List ℤ))) (I J : ℕ) : List ℤ :=
  cond (Nat.beq (I / N) (J / N)) (entry G (I % N) (J % N))
    (cond (Nat.beq (I / N + 1) (J / N) && Nat.beq (I % N) (J % N))
      (d₁.map (-((I / N : ℕ) + 1 : ℤ) * ·)) [])

/-- The table of the entries `level`. -/
def levels (m N : ℕ) (d₁ : List ℤ) (G : List (List (List ℤ))) : List (List (List ℤ)) :=
  (List.range (m * N)).map fun I => (List.range (m * N)).map (level N d₁ G I)

theorem index_lt {m N k i : ℕ} (hk : k < m) (hi : i < N) : i + N * k < m * N := by
  calc i + N * k < N + N * k := by omega
    _ = (k + 1) * N := by ring
    _ ≤ m * N := Nat.mul_le_mul_right N hk

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem gmat_levels {m N : ℕ} {d₁ : List ℤ} {G : List (List (List ℤ))} {t : ℝ} (ht : t ≠ 0)
    (h1 : lval d₁ t ≠ 0) (k l : Fin m) (i j : Fin N) :
    gmat (0 :: d₁) (levels m N d₁ G) t (finProdFinEquiv (k, i)) (finProdFinEquiv (l, j)) =
      (if k = l then gmat (0 :: d₁) G t i j else 0) +
        (if (k : ℕ) + 1 = l then (if i = j then -((k : ℝ) + 1) / t else 0) else 0) := by
  have hN : 0 < N := i.pos
  have d (a : Fin m) (c : Fin N) : ((c : ℕ) + N * a) / N = a ∧ ((c : ℕ) + N * a) % N = c := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt c.2]
    exact ⟨rfl, rfl⟩
  have e : ((levels m N d₁ G).getD ((i : ℕ) + N * k) []).getD ((j : ℕ) + N * l) [] =
      level N d₁ G ((i : ℕ) + N * k) ((j : ℕ) + N * l) := by
    rw [levels, getD_table _ _ (index_lt k.2 i.2), getD_table _ _ (index_lt l.2 j.2)]
  rw [gmat, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, e, level, (d k i).1, (d k i).2,
    (d l j).1, (d l j).2]
  by_cases hkl : k = l
  · subst hkl
    have : Nat.beq (k : ℕ) k = true := Nat.beq_refl _
    rw [this, Bool.cond_true, ite_eq_left rfl, ite_eq_right (by omega), add_zero, gmat, entry]
  · have h2 : Nat.beq (k : ℕ) l = false := beq_false fun h => hkl (Fin.ext h)
    rw [h2, Bool.cond_false, ite_eq_right hkl, zero_add]
    by_cases hs : (k : ℕ) + 1 = l
    · rw [ite_eq_left hs]
      have h3 : Nat.beq ((k : ℕ) + 1) l = true := by
        rw [hs]
        exact Nat.beq_refl _
      by_cases hij : i = j
      · subst hij
        have h4 : Nat.beq (i : ℕ) i = true := Nat.beq_refl _
        rw [h3, h4, ite_eq_left rfl, Bool.true_and, Bool.cond_true, lval_map, lval_cons]
        push_cast
        field_simp
        ring
      · have h4 : Nat.beq (i : ℕ) j = false := beq_false fun h => hij (Fin.ext h)
        rw [h3, h4, ite_eq_right hij, Bool.true_and, Bool.cond_false, lval_nil, zero_div]
    · have h3 : Nat.beq ((k : ℕ) + 1) l = false := beq_false hs
      rw [h3, ite_eq_right hs, Bool.false_and, Bool.cond_false, lval_nil, zero_div]

/-- The weights of the levels: those of the functions, repeated. -/
def levelWeights (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (m * w.length)).map fun I => w.getD (I % w.length) 0

theorem levelWeights_get {m : ℕ} {w : List ℕ} (k : Fin m) (i : Fin w.length) :
    (levelWeights m w).getD (finProdFinEquiv (k, i) : Fin (m * w.length)) 0 = w.getD i 0 := by
  rw [finProdFinEquiv_apply_val, levelWeights, getD_table _ _ (index_lt k.2 i.2),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]

/-! ### The panel -/

/-- **The last panel** `(0, b]`, `b = 2 H s / m`. The functions `Y` solve the system with the
denominator `0 :: d₁` and the numerators `G`. The list `P` contains the packed levels
`p 0, ..., p 3`, one after the other, as functions of `t / b`. The function `i` has no pole in its
equation; `Y b i - ∫ Y' i` over `(0, b]` is its value at the end point `t = 0`. -/
theorem end_panel {b a wd n p g δ δ' x y dn dd s : ℕ} {H : ℤ} {m : ℕ} {D : Code} {P : List Code}
    {R : List Row} {w : List ℕ} {d₁ : List ℤ} {G : List (List (List ℤ))}
    {Y : ℝ → Fin w.length → ℝ} {e : ℝ}
    (hY : ∀ t ∈ Set.Ioc 0 (2 * H * s / m : ℝ), HasDerivWithinAt Y
      (fun i => ∑ j, gmat (0 :: d₁) G t i j * Y t j) (Set.Ioc 0 (2 * H * s / m : ℝ)) t)
    (h0 : 0 < m ∧ 0 < y ∧ 0 < δ ∧ 0 < δ' ∧ 0 < s ∧ 0 < g ∧ 0 < dd ∧ 0 < H ∧ 0 < first d₁ ∧
      P.length = 4 * w.length ∧ noInh R = true)
    (h1 : rows b a wd 1 n D P P R = true)
    (h2 : matchAll b g 0 (2 * H * s) m D R (0 :: d₁) (levels 4 w.length d₁ G) = true)
    (h3 : rateAll 0 H m δ x y w (regDen d₁) (regNum w.length d₁ G) s = true)
    (h4 : lower b 1 δ' D = true)
    (h5 : errAll (n * m * dd) (dn * (2 ^ p * (2 * H.toNat * s * δ'))) R (levelWeights 4 w) = true)
    (h6 : ∀ i : Fin w.length, 2 * ∑ j : Fin w.length, |first (entry G i j)| * (w.getD j 0 : ℤ) ≤
      (first d₁ + 2 * first (entry G i i) + 2 * |first (entry G i i)|) * (w.getD i 0 : ℤ))
    (he : ∀ i : Fin w.length, |Y (2 * H * s / m) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) * e)
    (i : Fin w.length) (h7 : ∀ j : Fin w.length, first (entry G i j) = 0)
    (h8 : ∀ k ∈ Finset.range 4, k ≠ 0 → (P.getD (i + w.length * k) nil).len = 0 ∨
      coef a (P.getD (i + w.length * k) nil) 0 = 0) :
    IntegrableOn (fun t => ∑ j, gmat (0 :: d₁) G t i j * Y t j)
        (Set.Ioc 0 (2 * H * s / m : ℝ)) ∧
      |Y (2 * H * s / m) i -
          (∫ t in Set.Ioc 0 (2 * H * s / m : ℝ), ∑ j, gmat (0 :: d₁) G t i j * Y t j) -
          val a p (P.getD i nil) 0| ≤
        (w.getD i 0 : ℝ) * (e + (x / y * (exp (x / y * (2 * H * s / m)) *
          (e + 59 * (dn / dd) * (2 * H * s / m))) + 59 * (dn / dd)) * (2 * (2 * H * s / m))) := by
  obtain ⟨hm, hy, hδ, hδ', hs, hg, hdd, hH, hd1, hN, hf⟩ := h0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hδ'' : (0 : ℝ) < δ' := by exact_mod_cast hδ'
  have hdd' : (0 : ℝ) < dd := by exact_mod_cast hdd
  have hd1' : (0 : ℝ) < first d₁ := by exact_mod_cast hd1
  set r : ℝ := 2 * H * s / m with hr
  have hr0 : 0 < r := by positivity
  have hHs : 0 < 2 * H * (s : ℤ) := by positivity
  -- the weights
  have hw4 : ∀ (k : Fin 4) (i : Fin w.length), 0 < w.getD i 0 ∧
      2 ^ (eqn R (finProdFinEquiv (k, i) : Fin (4 * w.length))).e * (n * m * dd) ≤
        w.getD i 0 * (dn * (2 ^ p * (2 * H.toNat * s * δ'))) := fun k i => by
    have := errAll_get h5 (finProdFinEquiv (k, i) : Fin (4 * w.length))
      (by simp only [levelWeights, List.length_map, List.length_range]; exact Fin.is_lt _)
    rwa [levelWeights_get] at this
  have hw : ∀ i : Fin w.length, (0 : ℝ) < w.getD i 0 := fun i => by
    exact_mod_cast (hw4 0 i).1
  -- the regular part
  have key : ∀ t ∈ Set.Ioc 0 r, lval d₁ t ≠ 0 ∧ ∀ i : Fin w.length, ∑ j : Fin w.length,
      |gmat (regDen d₁) (regNum w.length d₁ G) t i j| * (w.getD j 0 : ℝ) ≤
        x / y * (w.getD i 0 : ℝ) := fun t ht => by
    have h := rateAll_sound hm hy hδ hH hs h3 t (by
      constructor
      · simpa using ht.1.le
      · simpa [hr] using ht.2)
    refine ⟨fun h' => ?_, h.2⟩
    have h9 := h.1
    rw [regDen, lval_map, h', mul_zero, abs_zero, mul_zero] at h9
    have : (0 : ℝ) < m * δ := mul_pos hm' (by exact_mod_cast hδ)
    linarith
  have split : ∀ t ∈ Set.Ioc 0 r, ∀ i j : Fin w.length, gmat (0 :: d₁) G t i j =
      res d₁ G i j / t + gmat (regDen d₁) (regNum w.length d₁ G) t i j := fun t ht i j =>
    gmat_split ht.1.ne' hd1.ne' (key t ht).1 i j
  have hz : ∀ j : Fin w.length, res d₁ G i j = 0 := fun j => by
    rw [res, h7 j, Int.cast_zero, zero_div]
  -- the levels
  set q : ℕ → ℝ → Fin w.length → ℝ :=
    fun k t i => val a p (P.getD (i + w.length * k) nil) (t / r) with hq
  set q' : ℕ → ℝ → Fin w.length → ℝ :=
    fun k t i => der a p (P.getD (i + w.length * k) nil) (t / r) / r with hq'
  have hdq : ∀ k i t, HasDerivAt (fun t => q k t i) (q' k t i) t := fun k i t => by
    have h1 : HasDerivAt (fun t : ℝ => t / r) (1 / r) t := (hasDerivAt_id t).div_const r
    exact ((hasDerivAt_val a p _ (t / r)).comp t h1).congr_deriv (by rw [mul_one_div])
  have hq4 : ∀ t i, q 4 t i = 0 := fun t i => by
    rw [hq]
    simp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hN]; omega), Option.getD_none,
      val_nil]
  -- the residuals
  have hres : ∀ t ∈ Set.Ioc 0 r, ∀ k < 4, ∀ i : Fin w.length,
      |q' k t i + (k + 1) / t * q (k + 1) t i -
        ∑ j, (res d₁ G i j / t + gmat (regDen d₁) (regNum w.length d₁ G) t i j) * q k t j| ≤
        w.getD i 0 * (dn / dd) := by
    intro t ht k hk i
    have h9 := singular_le (p := p) (q := 0) hN h1 h4 hδ' hr0 ht (finProdFinEquiv (⟨k, hk⟩, i))
    have e1 : inh b a p D R 0 r t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) = 0 := by
      rw [inh, noInh_get _ hf, zero_div]
    have e2 (J : Fin (4 * w.length)) :
        mat b D R 0 r t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) J =
          gmat (0 :: d₁) (levels 4 w.length d₁ G) t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) J := by
      have := mat_eq hm hg hHs h2 t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) J
      rw [← this, hr]
      push_cast
      rw [zero_div]
    have e3 (l : ℕ) (j : Fin w.length) (hl : l < 4) :
        fn a p P 0 r t (finProdFinEquiv ((⟨l, hl⟩ : Fin 4), j)) = q l t j := by
      rw [fn, finProdFinEquiv_apply_val, sub_zero]
    have e4 : fn' a p P 0 r t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) = q' k t i := by
      rw [fn', finProdFinEquiv_apply_val, sub_zero]
    have e5 : ∑ J, mat b D R 0 r t (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i)) J *
        fn a p P 0 r t J = ∑ j, gmat (0 :: d₁) G t i j * q k t j -
          (k + 1) / t * q (k + 1) t i := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [e2, gmat_levels ht.1.ne' (key t ht).1, add_mul, sum_add_distrib, ite_mul,
        zero_mul]
      have f1 : ∑ l : Fin 4, ∑ j : Fin w.length, (if (⟨k, hk⟩ : Fin 4) = l then
          gmat (0 :: d₁) G t i j * fn a p P 0 r t (finProdFinEquiv (l, j)) else 0) =
          ∑ j, gmat (0 :: d₁) G t i j * q k t j := by
        rw [sum_eq_single_of_mem (⟨k, hk⟩ : Fin 4) (mem_univ _) fun l _ hl =>
          sum_eq_zero fun j _ => ite_eq_right (Ne.symm hl)]
        exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl, e3]
      have f2 : ∑ l : Fin 4, ∑ j : Fin w.length, (if k + 1 = (l : ℕ) then
          (if i = j then -((k : ℝ) + 1) / t * fn a p P 0 r t (finProdFinEquiv (l, j)) else 0)
          else 0) = -((k + 1) / t * q (k + 1) t i) := by
        by_cases hk' : k + 1 < 4
        · rw [sum_eq_single_of_mem (⟨k + 1, hk'⟩ : Fin 4) (mem_univ _) fun l _ hl =>
            sum_eq_zero fun j _ => ite_eq_right fun h => hl (Fin.ext h.symm)]
          simp only [ite_true]
          rw [sum_ite_eq univ i, ite_eq_left (Finset.mem_univ i), e3]
          ring
        · have : k + 1 = 4 := by omega
          rw [this, hq4, mul_zero, neg_zero]
          exact sum_eq_zero fun l _ => sum_eq_zero fun j _ => ite_eq_right (by omega)
      rw [sub_eq_add_neg, ← f1, ← f2]
    rw [e1, e4, e5, sub_zero, pow_zero, mul_one] at h9
    have e6 : q' k t i + (k + 1) / t * q (k + 1) t i -
        ∑ j, (res d₁ G i j / t + gmat (regDen d₁) (regNum w.length d₁ G) t i j) * q k t j =
        q' k t i - (∑ j, gmat (0 :: d₁) G t i j * q k t j - (k + 1) / t * q (k + 1) t i) := by
      simp only [← split t ht]
      ring
    rw [e6]
    refine h9.trans ?_
    have h10 : (2 : ℝ) ^ (eqn R (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i) :
        Fin (4 * w.length))).e * (n * m * dd) ≤
        w.getD i 0 * (dn * (2 ^ p * (2 * H * s * δ'))) := by
      have h11 : ((H.toNat : ℕ) : ℝ) = H := by exact_mod_cast Int.toNat_of_nonneg hH.le
      rw [← h11]
      exact_mod_cast (hw4 ⟨k, hk⟩ i).2
    rw [div_div, div_le_iff₀ (by positivity)]
    calc (n : ℝ) * 2 ^ (eqn R (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i) :
          Fin (4 * w.length))).e
        = 2 ^ (eqn R (finProdFinEquiv ((⟨k, hk⟩ : Fin 4), i) :
          Fin (4 * w.length))).e * (n * m * dd) / (m * dd) := by field_simp
      _ ≤ w.getD i 0 * (dn * (2 ^ p * (2 * H * s * δ'))) / (m * dd) := by gcongr
      _ = _ := by rw [hr]; field_simp
  have H := end_log (N := res d₁ G) (M := gmat (regDen d₁) (regNum w.length d₁ G))
    (w := fun i => (w.getD i 0 : ℝ)) (X := Y) (p := q) (p' := q') (b := r) (h := 1 / 2)
    (L := x / y) (Λ := x / y * (w.getD i 0 : ℝ)) (d := 59 * (dn / dd)) (e := e) (m := 4)
    (ρ := fun _ => (dn / dd : ℝ)) hr0 (by norm_num) (by norm_num) hw
    (fun t ht => (hY t ht).congr_deriv (by
      funext i
      exact sum_congr rfl fun j _ => by rw [split t ht]))
    (fun i => ?_) (fun t ht => (key t ht).2) (fun k _ => hdq k) hq4 (by norm_num) hres
    (le_of_eq (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num; ring))
    (fun i => by
      simp only [hq, mul_zero, add_zero, div_self hr0.ne']
      exact he i) hz (fun t ht => (key t ht).2 i)
    (fun k hk hne => by
      simp only [hq, zero_div]
      exact val_zero a p _ (h8 k (Finset.mem_range.mpr hk) hne))
  · have e1 : ∀ t ∈ Set.Ioc 0 r, ∑ j, gmat (regDen d₁) (regNum w.length d₁ G) t i j * Y t j =
        ∑ j, gmat (0 :: d₁) G t i j * Y t j := fun t ht =>
      sum_congr rfl fun j _ => by rw [split t ht i j, hz j, zero_div, zero_add]
    rw [setIntegral_congr_fun measurableSet_Ioc e1] at H
    refine ⟨H.1.congr_fun e1 measurableSet_Ioc, H.2.trans_eq' ?_ |>.trans (le_of_eq ?_)⟩
    · simp only [hq, mul_zero, add_zero, zero_div]
    · ring
  · -- the test of the residue matrix
    have h9 := h6 i
    have h10 : (2 : ℝ) * ∑ j : Fin w.length, |(first (entry G i j) : ℝ)| * (w.getD j 0 : ℝ) ≤
        (first d₁ + 2 * first (entry G i i) + 2 * |(first (entry G i i) : ℝ)|) *
          (w.getD i 0 : ℝ) := by exact_mod_cast h9
    rw [← add_sum_erase _ _ (mem_univ i)] at h10
    have e1 : ∑ j ∈ univ.erase i, |res d₁ G i j| * (w.getD j 0 : ℝ) =
        (∑ j ∈ univ.erase i, |(first (entry G i j) : ℝ)| * (w.getD j 0 : ℝ)) / first d₁ := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [res, abs_div, abs_of_pos hd1']
      ring
    rw [e1, res, neg_mul, div_mul_eq_mul_div, ← neg_div, ← add_div, div_le_iff₀ hd1']
    linarith

end

end QED.FourLoop.DressedLoop.Num.PathEnd

end
