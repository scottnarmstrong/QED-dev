/-
Released under Apache 2.0.
-/
module
public import QED.Quadrature.ResidualFrom
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The finite test for the integral of a bilinear form in the exact functions

The exact functions of a panel are known up to the weights times `E`. `sizeAll` bounds the
approximate functions by natural numbers over `2 ^ h`, and `formAll` bounds the weighted sum of
the coefficients of the form on every piece of the panel. Together they bound the difference
between the form in the exact and in the approximate functions by `E * x / (y * 2 ^ h)`, and
`panel_form` is the integral of the form in the exact functions.
-/

@[expose] public section

open Set Finset MeasureTheory

namespace QED.Quadrature.Residual

noncomputable section

/-- The bounds of the approximate functions: `|P i| ≤ B i / 2 ^ h`. -/
def sizeAll (a p h N : ℕ) (P : List Code) (B : List ℕ) : Bool :=
  (List.range N).all fun i => Nat.ble
    (Nat.mul (Nat.pow 2 h) (norm1 (coefs a (P.getD i nil).code (P.getD i nil).len 0)))
      (Nat.mul (B.getD i 0) (Nat.pow 2 p))

/-- The weights of the entries of one row of the form. -/
def comb (N : ℕ) (β ω : ℕ) (B w : List ℕ) : List ℕ :=
  (List.range N).map fun j => Nat.add (Nat.add (Nat.mul β (w.getD j 0)) (Nat.mul ω (B.getD j 0)))
    (Nat.mul ω (w.getD j 0))

/-- The weighted sum of the norms of the shifted coefficients of the first `N` rows. -/
def formSum (n N' : ℕ) (A H : ℤ) (m : ℕ) (B w B' w' : List ℕ) (G : List (List (List ℤ))) :
    ℕ → ℕ :=
  Nat.rec 0 fun i ih => Nat.add ih
    (rowSum n A H m (G.getD i []) (comb N' (B.getD i 0) (w.getD i 0) B' w'))

/-- The test on the piece `t = (A + H X) / m`, `|X| ≤ 1`. -/
def formOne (N N' : ℕ) (A H : ℤ) (m δ x y : ℕ) (B w B' w' : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (Nat.ble δ (lead (shift A H m d))) (Nat.ble
    (Nat.mul y (formSum d.length N' A H m B w B' w' G N)) (Nat.mul x (lead (shift A H m d))))

/-- **The test of the weighted sum of the coefficients** on `[A / m, (A + 2 H s) / m]`, cut into
`s` pieces, with the lower bound `δ` of the shifted denominator. -/
def formAll (N N' : ℕ) (A H : ℤ) (m δ x y s : ℕ) (B w B' w' : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and ((List.range N).all fun i => short d.length (G.getD i [])) ((List.range s).all fun k =>
    formOne N N' (Int.add A (Int.mul H (Int.ofNat (Nat.add (Nat.mul 2 k) 1)))) H m δ x y B w B'
      w' d G)

theorem sizeAll_get {a p h N : ℕ} {P : List Code} {B : List ℕ} (H : sizeAll a p h N P B = true)
    {i : ℕ} (hi : i < N) {X : ℝ} (hX : |X| ≤ 1) :
    |val a p (P.getD i nil) X| ≤ (B.getD i 0 : ℝ) / 2 ^ h := by
  have h1 : 2 ^ h * norm1 (coefs a (P.getD i nil).code (P.getD i nil).len 0) ≤
      B.getD i 0 * 2 ^ p := Nat.le_of_ble_eq_true (List.all_eq_true.mp H i (List.mem_range.mpr hi))
  have h2 : (2 : ℝ) ^ h * norm1 (coefs a (P.getD i nil).code (P.getD i nil).len 0) ≤
      B.getD i 0 * 2 ^ p := by exact_mod_cast h1
  have e : val a p (P.getD i nil) X = val a 0 (P.getD i nil) X / 2 ^ p := by
    rw [val, val, pow_zero, div_one]
  rw [e, val_eq_lval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left
    (abs_lval_le (coefs a (P.getD i nil).code (P.getD i nil).len 0) hX)
    (by positivity : (0 : ℝ) ≤ 2 ^ h)
  linarith

theorem comb_get {N β ω : ℕ} {B w : List ℕ} {j : ℕ} (hj : j < N) :
    (comb N β ω B w).getD j 0 = β * w.getD j 0 + ω * B.getD j 0 + ω * w.getD j 0 := by
  rw [comb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Every point of the interval lies in one of the pieces. -/
theorem piece {A H : ℤ} {m : ℕ} (hm : 0 < m) (hH : 0 < H) {t : ℝ} (h0 : (A : ℝ) / m ≤ t) :
    ∀ {s : ℕ}, 0 < s → t ≤ (A + 2 * H * s) / m → ∃ k < s, ∃ X : ℝ, |X| ≤ 1 ∧
      (((A + H * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + H * X) / m = t
  | 0, hs, _ => absurd hs (lt_irrefl 0)
  | s + 1, _, h1 => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨0, by omega, (m * t - (A + H)) / H, ?_, by push_cast; field_simp; ring⟩
      rw [div_le_iff₀ hm'] at h0
      rw [le_div_iff₀ hm'] at h1
      push_cast at h1
      rw [abs_div, abs_of_pos hH', div_le_one hH', abs_le]
      constructor <;> linarith
    · rcases le_total t ((A + 2 * H * s : ℝ) / m) with h2 | h2
      · obtain ⟨k, hk, h⟩ := piece hm hH h0 hs h2
        exact ⟨k, by omega, h⟩
      · refine ⟨s, by omega, (m * t - (A + H * (2 * s + 1))) / H, ?_, by
          push_cast; field_simp; ring⟩
        rw [div_le_iff₀ hm'] at h2
        rw [le_div_iff₀ hm'] at h1
        push_cast at h1
        rw [abs_div, abs_of_pos hH', div_le_one hH', abs_le]
        constructor <;> linarith

theorem formSum_le {n N' : ℕ} {A H : ℤ} {m : ℕ} (hm : 0 < m) {B w B' w' : List ℕ}
    {G : List (List (List ℤ))} {X : ℝ} (hX : |X| ≤ 1) : ∀ {N : ℕ},
    (∀ i < N, short n (G.getD i []) = true) →
    ∑ i ∈ range N, ∑ j ∈ range N', m ^ n * |lval ((G.getD i []).getD j []) ((A + H * X) / m)| *
      ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 + w.getD i 0 * w'.getD j 0 : ℕ) : ℝ) ≤
        m * formSum n N' A H m B w B' w' G N
  | 0, _ => by simp [formSum]
  | N + 1, h => by
    have e : formSum n N' A H m B w B' w' G (N + 1) = formSum n N' A H m B w B' w' G N +
        rowSum n A H m (G.getD N []) (comb N' (B.getD N 0) (w.getD N 0) B' w') := rfl
    rw [sum_range_succ, e, Nat.cast_add, mul_add]
    refine add_le_add (formSum_le hm hX fun i hi => h i (by omega)) ?_
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (rowSum_le (A := A) (H := H) hm hX
      (h N (by omega)) (comb N' (B.getD N 0) (w.getD N 0) B' w') N')
    rw [comb_get (Finset.mem_range.mp hj)]

/-- The coefficients of the form at a point of the interval. -/
theorem formAll_sound {N N' : ℕ} {A H : ℤ} {m δ x y s : ℕ} {B w B' w' : List ℕ} {d : List ℤ}
    {G : List (List (List ℤ))} (hm : 0 < m) (hH : 0 < H) (hs : 0 < s) (hy : 0 < y) (hδ : 0 < δ)
    (h : formAll N N' A H m δ x y s B w B' w' d G = true) {t : ℝ}
    (ht : t ∈ Icc ((A : ℝ) / m) ((A + 2 * H * s) / m)) :
    m * δ ≤ m ^ d.length * |lval d t| ∧
      ∑ i : Fin N, ∑ j : Fin N', |lval ((G.getD i []).getD j []) t / lval d t| *
      ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 + w.getD i 0 * w'.getD j 0 : ℕ) : ℝ) ≤
        x / y := by
  rw [formAll, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk, X, hX, rfl⟩ := piece hm hH ht.1 hs ht.2
  have h1 : (Nat.ble δ (lead (shift (A + H * ((2 * k + 1 : ℕ) : ℤ)) H m d)) && Nat.ble
      (y * formSum d.length N' (A + H * ((2 * k + 1 : ℕ) : ℤ)) H m B w B' w' G N)
        (x * lead (shift (A + H * ((2 * k + 1 : ℕ) : ℤ)) H m d))) = true :=
    h.2 k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at h1
  set A' : ℤ := A + H * ((2 * k + 1 : ℕ) : ℤ)
  set t : ℝ := ((A' : ℝ) + H * X) / m with ht'
  set l := lead (shift A' H m d)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hδl : (δ : ℝ) ≤ l := by exact_mod_cast Nat.le_of_ble_eq_true h1.1
  have hl : (0 : ℝ) < l := lt_of_lt_of_le (by exact_mod_cast hδ) hδl
  have h2 := congrArg abs (lval_shift (A := A') (H := H) hm X d)
  rw [abs_mul, abs_mul, abs_of_pos hm', abs_of_pos (pow_pos hm' _)] at h2
  have h3 : m * (l : ℝ) ≤ m ^ d.length * |lval d t| := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left (lead_le _ hX) hm'.le
  have h4 : 0 < |lval d t| := pos_of_mul_pos_right ((mul_pos hm' hl).trans_le h3) (by positivity)
  refine ⟨(mul_le_mul_of_nonneg_left hδl hm'.le).trans h3, ?_⟩
  have h5 := formSum_le (n := d.length) (N' := N') (A := A') (H := H) (B := B) (w := w) (B' := B')
    (w' := w') (G := G) hm hX (N := N) (fun i hi => h.1 i (List.mem_range.mpr hi))
  have h6 : (y : ℝ) * formSum d.length N' A' H m B w B' w' G N ≤ x * l := by
    exact_mod_cast Nat.le_of_ble_eq_true h1.2
  have e : ∑ i : Fin N, ∑ j : Fin N', |lval ((G.getD i []).getD j []) t / lval d t| *
      ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 + w.getD i 0 * w'.getD j 0 : ℕ) : ℝ) =
      (∑ i ∈ range N, ∑ j ∈ range N', m ^ d.length * |lval ((G.getD i []).getD j []) t| *
        ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 + w.getD i 0 * w'.getD j 0 : ℕ) :
          ℝ)) / (m ^ d.length * |lval d t|) := by
    rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun i => (∑ j ∈ range N', m ^ d.length *
      |lval ((G.getD i []).getD j []) t| * ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 +
        w.getD i 0 * w'.getD j 0 : ℕ) : ℝ)) / (m ^ d.length * |lval d t|)) N]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun j => m ^ d.length *
      |lval ((G.getD i []).getD j []) t| * ((B.getD i 0 * w'.getD j 0 + w.getD i 0 * B'.getD j 0 +
        w.getD i 0 * w'.getD j 0 : ℕ) : ℝ) / (m ^ d.length * |lval d t|)) N']
    refine sum_congr rfl fun j _ => ?_
    rw [abs_div]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  calc _ ≤ m * (formSum d.length N' A' H m B w B' w' G N : ℝ) := h5
    _ = m * (y * formSum d.length N' A' H m B w B' w' G N) / y := by field_simp
    _ ≤ m * (x * l) / y := by gcongr
    _ = x / y * (m * l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Zeros at the end of a list, which only fix a common length. -/
theorem lval_append (l : List ℤ) (k : ℕ) (t : ℝ) :
    lval (l ++ List.replicate k 0) t = lval l t := by
  have h0 : lval (List.replicate k 0) t = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, lval_cons, ih]; simp
  induction l with
  | nil => rw [List.nil_append, h0, lval_nil]
  | cons c l ih => rw [List.cons_append, lval_cons, lval_cons, ih]

theorem continuous_lval (l : List ℤ) : Continuous (lval l) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

/-- **The integral of a bilinear form in the exact functions** between two points of a regular
panel. The hypotheses `hY` and `hZ` are the conclusion of `panel_from`; `t1` to `t6` are finite
tests, and the bound is a rational number. The denominator is bounded from below on the pieces. -/
theorem panel_form {b a a' a₀ wd q n e o p p' σ δ g h x y s m N N' : ℕ} {A H : ℤ} {D J : Code}
    {C : List (List Code)} {P Q : List Code} {B w B' w' : List ℕ} {d : List ℤ}
    {G : List (List (List ℤ))} (hP : P.length = N) (hQ : Q.length = N')
    (t1 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      decide (0 < H) && Nat.beq (Nat.add σ o) (Nat.add p p')) = true)
    (t2 : bilinear b a a' a₀ wd q n e o D J C P Q = true)
    (t3 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D (C.map fun l => ⟨0, nil, l⟩) d G = true)
    (t4 : formAll N N' A H m δ x y s B w B' w' d G = true)
    (t5 : sizeAll a p h N P B = true) (t6 : sizeAll a' p' h N' Q B' = true)
    {Y : ℝ → Fin N → ℝ} {Z : ℝ → Fin N' → ℝ} {E : ℝ} (hE0 : 0 ≤ E) (hE : E * 2 ^ h ≤ 1)
    (cY : ContinuousOn Y (Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m)))
    (cZ : ContinuousOn Z (Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m)))
    (hY : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m), ∀ i,
      |Y t i - fn a p P (mid A H s m) (rad H s m) t i| ≤ (w.getD i 0 : ℝ) * E)
    (hZ : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m), ∀ j,
      |Z t j - fn a' p' Q (mid A H s m) (rad H s m) t j| ≤ (w'.getD j 0 : ℝ) * E)
    {u v : ℝ} (hu : u ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m))
    (hv : v ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m)) :
    |(∫ t in u..v, ∑ i : Fin N, ∑ j : Fin N',
        lval ((G.getD i []).getD j []) t / lval d t * Y t i * Z t j) -
      (val a₀ σ J ((v - mid A H s m) / rad H s m) - val a₀ σ J ((u - mid A H s m) / rad H s m))| ≤
      (E * (x / y / 2 ^ h) + n * 2 ^ e / 2 ^ (p + p') / (rad H s m * (m * δ / g))) * |v - u| := by
  subst hP hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t1
  obtain ⟨⟨⟨⟨⟨⟨hm, hy⟩, hδ⟩, hs⟩, hg⟩, hH⟩, hσ⟩ := t1
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hy : 0 < y := Nat.le_of_ble_eq_true hy
  replace hδ : 0 < δ := Nat.le_of_ble_eq_true hδ
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hg : 0 < g := Nat.le_of_ble_eq_true hg
  replace hσ : σ + o = p + p' := Nat.eq_of_beq_eq_true hσ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hHs : 0 < H * (s : ℕ) := mul_pos hH (by exact_mod_cast hs)
  have hr0 : 0 < rad H s m := div_pos (by exact_mod_cast hHs) hm'
  have ea : mid A H s m - rad H s m = A / m := by rw [mid, rad]; push_cast; ring
  have eb : mid A H s m + rad H s m = (A + 2 * H * s) / m := by rw [mid, rad]; push_cast; ring
  have key {t : ℝ} (ht : t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m)) :=
    formAll_sound hm hH hs hy hδ t4 (t := t) (by rwa [ea, eb] at ht)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have low : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m),
      (m : ℝ) * δ / g ≤ |val b 0 D ((t - mid A H s m) / rad H s m)| := fun t ht => by
    have h' : (matchOne b g (m : ℤ) (A + H * (s : ℕ)) (H * (s : ℕ)) m D d &&
      matchRows b g d.length (A + H * (s : ℕ)) (H * (s : ℕ)) m
        (C.map fun l => ⟨0, nil, l⟩) G) = true := t3
    rw [Bool.and_eq_true] at h'
    have h5 := matchOne_sound hm h'.1 ((t - mid A H s m) / rad H s m)
    have ht' : (((A + H * (s : ℕ) : ℤ) : ℝ) + ((H * (s : ℕ) : ℤ) : ℝ) *
        ((t - mid A H s m) / rad H s m)) / m = t := by
      have : ((H * (s : ℕ) : ℤ) : ℝ) = rad H s m * m := by rw [rad]; field_simp
      rw [this, add_div, ← mid]; field_simp; ring
    rw [ht', Int.cast_natCast] at h5
    have h6 := congrArg abs h5
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm', abs_of_pos hg',
      abs_of_pos (pow_pos hm' _)] at h6
    rw [div_le_iff₀ hg', mul_comm (|_|), mul_left_cancel₀ hm'.ne' h6]
    exact (key ht).1
  have pos : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m), lval d t ≠ 0 :=
    fun t ht => abs_pos.mp (pos_of_mul_pos_right
      ((mul_pos hm' hδ').trans_le (key ht).1) (by positivity))
  refine integral_near hσ t2 (by positivity) hr0 low hu hv (fun t ht => ?_) ?_
  · have hx : |(t - mid A H s m) / rad H s m| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have e1 := form_eq (a := a) (a' := a') (p := p) (p' := p') (P := P) (Q := Q) hm hg hHs t3 t
    rw [← mid, ← rad] at e1
    rw [e1]
    refine (bilinear_near hE0 (fun i => Nat.cast_nonneg (w.getD i 0)) (hY t ht)
      (hZ t ht)).trans (mul_le_mul_of_nonneg_left ?_ hE0)
    refine le_trans ?_ (div_le_div_of_nonneg_right (key ht).2 (by positivity : (0 : ℝ) ≤ 2 ^ h))
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [sum_div]
    refine sum_le_sum fun j _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (sizeAll_get t5 i.2 hx)
      (Nat.cast_nonneg (α := ℝ) (w'.getD j 0))
    have h2 := mul_le_mul_of_nonneg_left (sizeAll_get t6 j.2 hx)
      (Nat.cast_nonneg (α := ℝ) (w.getD i 0))
    have h3 : E ≤ 1 / 2 ^ h := by rwa [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (w.getD i 0)) (Nat.cast_nonneg (α := ℝ) (w'.getD j 0)))
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (add_le_add (add_le_add h1 h2) h4).trans (le_of_eq ?_)
    push_cast
    ring
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((continuous_lval _).continuousOn.div (continuous_lval _).continuousOn
      pos).mul (continuousOn_pi.mp cY i)).mul (continuousOn_pi.mp cZ j)

end

end QED.Quadrature.Residual

end
