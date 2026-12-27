/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualRate
public import QED.Quadrature.BoundarySingular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The panel at a singular end point, out of it

The system `Y' = G Y`, `G i j = N i j / D`, is given by lists of integers, and `D = t E` with
`E 0 ≠ 0`. The residue of `G` at `t = 0` and the regular rest are again given by lists. A bounded
solution is compared with a combination of approximate solutions with real coefficients, so that
the constants of the problem need not be approximated. The hypotheses on the data are finite tests.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset Set Filter Topology

noncomputable section

/-! ### The residue and the regular part -/

/-- The coefficients of `u p + v q`. -/
def lineComb (u v : ℤ) (l : List ℤ) : List ℤ → List ℤ :=
  List.rec (fun k => k.map (Int.mul v)) (fun a _ ih k =>
    List.rec (Int.mul u a :: ih []) (fun c k _ => Int.add (Int.mul u a) (Int.mul v c) :: ih k) k) l

theorem lval_map (v : ℤ) (t : ℝ) (l : List ℤ) : lval (l.map (Int.mul v)) t = v * lval l t := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have h : ((v.mul c : ℤ) : ℝ) = v * c := by exact_mod_cast rfl
    rw [List.map_cons, lval_cons, lval_cons, ih, h]; ring

theorem lval_comb (u v : ℤ) (t : ℝ) : ∀ l k : List ℤ,
    lval (lineComb u v l k) t = u * lval l t + v * lval k t
  | [], k => by
    have h : lineComb u v [] k = k.map (Int.mul v) := rfl
    rw [h, lval_map]; simp
  | a :: l, [] => by
    have h : lineComb u v (a :: l) [] = (u * a) :: lineComb u v l [] := rfl
    rw [h, lval_cons, lval_comb u v t l [], lval_cons, lval_nil]; push_cast; ring
  | a :: l, c :: k => by
    have h : lineComb u v (a :: l) (c :: k) = (u * a + v * c) :: lineComb u v l k := rfl
    rw [h, lval_cons, lval_comb u v t l k, lval_cons, lval_cons]; push_cast; ring

/-- The constant coefficient. -/
def hd (l : List ℤ) : ℤ := List.rec 0 (fun c _ _ => c) l
/-- The list without its first entry. -/
def tl (l : List ℤ) : List ℤ := List.rec [] (fun _ l _ => l) l

theorem lval_eq (l : List ℤ) (t : ℝ) : lval l t = hd l + t * lval (tl l) t := by
  cases l <;> simp [hd, tl]

theorem lval_zero (l : List ℤ) : lval l 0 = hd l := by rw [lval_eq]; simp

/-- The regular part of the entry `l / (t E)`, with the denominator `E 0 * E`. -/
def rest (E l : List ℤ) : List ℤ := tl (lineComb (hd E) (Int.neg (hd l)) l E)

theorem lval_rest (E l : List ℤ) (t : ℝ) :
    t * lval (rest E l) t = hd E * lval l t - hd l * lval E t := by
  have h (s : ℝ) := lval_comb (hd E) (Int.neg (hd l)) s l E
  have e : ((Int.neg (hd l) : ℤ) : ℝ) = -hd l := by exact_mod_cast rfl
  have h0 := h 0
  rw [lval_zero, lval_zero, lval_zero, e] at h0
  have h1 := h t
  rw [lval_eq, h0, e] at h1
  rw [rest]; linear_combination h1

/-- The regular parts of all entries. -/
def rests (E : List ℤ) (G : List (List (List ℤ))) : List (List (List ℤ)) :=
  G.map (List.map (rest E))

theorem lval_rests (E : List ℤ) (G : List (List (List ℤ))) (i j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    lval (((rests E G).getD i []).getD j []) t = lval (rest E ((G.getD i []).getD j [])) t := by
  have h0 : lval (rest E []) t = 0 := by
    have h := lval_rest E [] t
    simp only [lval_nil, show hd [] = 0 from rfl, Int.cast_zero, mul_zero, zero_mul,
      sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ht
  have key : ∀ (l : List (List ℤ)) (j : ℕ),
      lval ((l.map (rest E)).getD j []) t = lval (rest E (l.getD j [])) t := by
    intro l
    induction l with
    | nil => intro j; simp [h0]
    | cons c l ih =>
      intro j
      rcases j with _ | j
      · simp
      · simpa using ih j
  rw [← key]
  congr 2
  rw [rests]
  induction G generalizing i with
  | nil => simp
  | cons l G ih =>
    rcases i with _ | i
    · simp
    · simpa using ih i

/-- **The entries of the system** as a simple pole and a regular part. -/
theorem gmat_split {N : ℕ} {E : List ℤ} {G : List (List (List ℤ))} {t : ℝ} (ht : t ≠ 0)
    (h0 : hd E ≠ 0) (hE : lval E t ≠ 0) (i j : Fin N) : gmat (0 :: E) G t i j =
      (hd ((G.getD i []).getD j []) / hd E : ℝ) / t +
        gmat (E.map (Int.mul (hd E))) (rests E G) t i j := by
  have h0' : (hd E : ℝ) ≠ 0 := by exact_mod_cast h0
  have h := lval_rest E ((G.getD i []).getD j []) t
  rw [gmat, gmat, lval_rests E G i j ht, lval_map, lval_cons, Int.cast_zero, zero_add]
  field_simp
  linear_combination -h

/-! ### The signs of the residue -/

/-- The weighted sum of the absolute values of the constant coefficients. -/
def rowAbsSum (l : List (List ℤ)) : List ℕ → ℤ :=
  List.rec (fun _ => 0) (fun c _ ih w => List.rec 0 (fun v w _ =>
    Int.add (Int.mul (Int.ofNat (hd c).natAbs) (Int.ofNat v)) (ih w)) w) l

theorem rowAbsSum_eq : ∀ (l : List (List ℤ)) (w : List ℕ),
    (rowAbsSum l w : ℝ) = ∑ j ∈ range w.length, |(hd (l.getD j []) : ℝ)| * (w.getD j 0 : ℝ)
  | [], w => by simp [rowAbsSum, hd]
  | c :: l, [] => by simp [rowAbsSum]
  | c :: l, v :: w => by
    have h : rowAbsSum (c :: l) (v :: w) = ((hd c).natAbs : ℤ) * (v : ℤ) + rowAbsSum l w := rfl
    rw [h, List.length_cons, sum_range_succ']
    push_cast
    rw [rowAbsSum_eq l w]
    simp [add_comm]

/-- The constant coefficients of the row vanish. -/
def flat (l : List (List ℤ)) : Bool := l.all fun c => decide (hd c = 0)

theorem flat_get : ∀ {l : List (List ℤ)}, flat l = true → ∀ j, hd (l.getD j []) = 0
  | [], _, j => by simp [hd]
  | c :: l, h, j => by
    have h' : (decide (hd c = 0) && flat l) = true := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases j with _ | j
    · simpa using h'.1
    · simpa using flat_get h'.2 j

/-- **The test of the signs**: a row without residue, or a negative diagonal that dominates by
`x / y` times the weight. -/
def signs (x y : ℕ) (E : List ℤ) (G : List (List (List ℤ))) (w : List ℕ) : Bool :=
  (List.range w.length).all fun i => flat (G.getD i []) || decide ((y : ℤ) *
    ((hd ((G.getD i []).getD i []) - |hd ((G.getD i []).getD i [])|) * (w.getD i 0 : ℤ) +
      rowAbsSum (G.getD i []) w) ≤ -(x * hd E * (w.getD i 0 : ℤ)))

theorem signs_get {x y : ℕ} {E : List ℤ} {G : List (List (List ℤ))} {w : List ℕ}
    (hE : 0 < hd E) (hy : 0 < y) (h : signs x y E G w = true) (i : Fin w.length)
    (hi : flat (G.getD i []) = false) :
    (hd ((G.getD i []).getD i []) / hd E : ℝ) * (w.getD i 0 : ℝ) + ∑ j ∈ univ.erase i,
      |(hd ((G.getD i []).getD j []) / hd E : ℝ)| * (w.getD j 0 : ℝ) ≤
        -(x / y : ℝ) * (w.getD i 0 : ℝ) := by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr i.2)
  rw [hi, Bool.false_or, decide_eq_true_eq] at h1
  have hE' : (0 : ℝ) < hd E := by exact_mod_cast hE
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h2 : (y : ℝ) * (((hd ((G.getD i []).getD i []) : ℝ) - |(hd ((G.getD i []).getD i []) : ℝ)|) *
      (w.getD i 0 : ℝ) + rowAbsSum (G.getD i []) w) ≤ -(x * hd E * (w.getD i 0 : ℝ)) := by
    exact_mod_cast h1
  rw [rowAbsSum_eq, ← Fin.sum_univ_eq_sum_range
    (fun j => |(hd ((G.getD i []).getD j []) : ℝ)| * (w.getD j 0 : ℝ)), ← add_sum_erase _ _
      (mem_univ i)] at h2
  have h3 : ∑ j ∈ univ.erase i, |(hd ((G.getD i []).getD j []) / hd E : ℝ)| * (w.getD j 0 : ℝ) =
      (∑ j ∈ univ.erase i, |(hd ((G.getD i []).getD j []) : ℝ)| * (w.getD j 0 : ℝ)) / hd E := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [abs_div, abs_of_pos hE']; ring
  rw [h3]
  set S := ∑ j ∈ univ.erase i, |(hd ((G.getD i []).getD j []) : ℝ)| * (w.getD j 0 : ℝ)
  rw [div_mul_eq_mul_div, ← add_div, ← neg_div, div_mul_eq_mul_div, div_le_div_iff₀ hE' hy']
  linarith

/-! ### The panel -/

/-- The combination of approximate solutions on `[0, r]`. -/
def mix {S N : ℕ} (a p : ℕ) (P : Fin S → List Code) (κ : Fin S → ℝ) (r t : ℝ) (i : Fin N) : ℝ :=
  ∑ σ, κ σ * fn a p (P σ) 0 r t i

theorem hasDerivAt_mix {S N : ℕ} (a p : ℕ) (P : Fin S → List Code) (κ : Fin S → ℝ) (r t : ℝ) :
    HasDerivAt (mix (N := N) a p P κ r) (fun i => ∑ σ, κ σ * fn' a p (P σ) 0 r t i) t :=
  hasDerivAt_pi.mpr fun i => HasDerivAt.fun_sum fun σ _ =>
    (hasDerivAt_pi.mp (hasDerivAt_fn (N := N) a p (P σ) 0 r t) i).const_mul (κ σ)

theorem mix_bounded {S N : ℕ} (a p : ℕ) (P : Fin S → List Code) (κ : Fin S → ℝ) (r : ℝ) :
    ∃ C, ∀ t ∈ Icc 0 r, ∀ i : Fin N, |mix a p P κ r t i| ≤ C := by
  have hc : Continuous (mix (N := N) a p P κ r) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_mix a p P κ r t).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun t ht i => (norm_le_pi_norm _ i).trans (hC t ht)⟩

/-- The constant of the residual. Here `r = H / m`, and `μ` is the lower bound of `|E|`. -/
def startErr (k n p g T len : ℕ) (r m μ K : ℝ) : ℝ :=
  K * (n * T / 2 ^ p) * g / (r ^ 2 * m ^ len * μ) / r ^ k

/-- **The panel at a singular end point, out of it.** A bounded solution of the system on
`(0, H / m]` is compared with a combination of approximate solutions whose residuals vanish to the
order `k`. In the rows without residue the difference has to tend to zero. -/
theorem panel_start {S b a wd n p g k δ x y x₁ y₁ T s : ℕ} {H H₁ : ℤ} {m m₁ : ℕ} {D : Code}
    {P : Fin S → List Code} {R : List Row} {w : List ℕ} {E : List ℤ} {G : List (List (List ℤ))}
    {Y : ℝ → Fin w.length → ℝ} {κ : Fin S → ℝ} {K : ℝ}
    (hY : ∀ t ∈ Ioc (0 : ℝ) (H / m), HasDerivWithinAt Y
      (fun i => ∑ j, gmat (0 :: E) G t i j * Y t j) (Ioc 0 (H / m : ℝ)) t)
    (h0 : (Nat.ble 1 m && Nat.ble 1 m₁ && Nat.ble 1 y && Nat.ble 1 y₁ && Nat.ble 1 x₁ &&
      Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g && decide (0 < H) && decide (0 < H₁) &&
      decide (0 < hd E) && decide (2 * H₁ * s * m = H * m₁) && noInh R) = true)
    (hP : ∀ σ, (P σ).length = w.length)
    (h1 : ∀ σ, rows b a wd (k + 1) n D (P σ) (P σ) R = true)
    (h2 : matchAll b g 0 H m D R (0 :: E) G = true)
    (h3 : rateAll 0 H₁ m₁ δ x y w (E.map (Int.mul (hd E))) (rests E G) s = true)
    (h4 : errAll 1 T R w = true) (h5 : signs x₁ y₁ E G w = true)
    (hκ : ∑ σ, |κ σ| ≤ K) (hA : ∃ A, ∀ t ∈ Ioc (0 : ℝ) (H / m), ∀ i, |Y t i| ≤ A)
    (hL : ∀ i : Fin w.length, flat (G.getD i []) = true →
      Tendsto (fun t => Y t i - mix a p P κ (H / m) t i) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioc (0 : ℝ) (H / m), ∀ i, |Y t i - mix a p P κ (H / m) t i| ≤
      (w.getD i 0 : ℝ) * (Real.exp (x / y * t) * startErr k n p g T (E.length + 1) (H / m) m
        (m₁ * δ / (m₁ ^ E.length * hd E)) K * t ^ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hm₁⟩, hy⟩, hy₁⟩, hx₁⟩, hδ⟩, hs⟩, hg⟩, hH⟩, hH₁⟩, hE⟩, hr⟩, hf⟩ := h0
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hm₁ : 0 < m₁ := Nat.le_of_ble_eq_true hm₁
  replace hy : 0 < y := Nat.le_of_ble_eq_true hy
  replace hy₁ : 0 < y₁ := Nat.le_of_ble_eq_true hy₁
  replace hx₁ : 0 < x₁ := Nat.le_of_ble_eq_true hx₁
  replace hδ : 0 < δ := Nat.le_of_ble_eq_true hδ
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hg : 0 < g := Nat.le_of_ble_eq_true hg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hE' : (0 : ℝ) < hd E := by exact_mod_cast hE
  have hr' : (((0 : ℤ) : ℝ) + 2 * H₁ * s) / m₁ = H / m := by
    rw [div_eq_div_iff hm₁'.ne' hm'.ne', Int.cast_zero, zero_add]; exact_mod_cast hr
  set r : ℝ := H / m with hrdef
  have hr0 : 0 < r := by positivity
  set μ : ℝ := m₁ * δ / (m₁ ^ E.length * hd E) with hμ
  have hμ0 : 0 < μ := by positivity
  have key := rateAll_sound hm₁ hy hδ hH₁ hs h3
  rw [hr', Int.cast_zero, zero_div] at key
  have hK : 0 ≤ K := (sum_nonneg fun σ _ => abs_nonneg _).trans hκ
  -- the lower bound of the denominator
  have lowE : ∀ t ∈ Ioc (0 : ℝ) r, μ ≤ |lval E t| := by
    intro t ht
    have h := (key t ⟨ht.1.le, ht.2⟩).1
    rw [lval_map, List.length_map, abs_mul, abs_of_pos hE'] at h
    rw [hμ, div_le_iff₀ (by positivity)]
    linarith
  have hw (i : Fin w.length) : (0 : ℝ) < (w.getD i 0 : ℝ) := by
    exact_mod_cast (errAll_get h4 i i.2).1
  have spl : ∀ t ∈ Ioc (0 : ℝ) r, ∀ i j : Fin w.length, gmat (0 :: E) G t i j =
      (hd ((G.getD i []).getD j []) / hd E : ℝ) / t +
        gmat (E.map (Int.mul (hd E))) (rests E G) t i j := fun t ht i j =>
    gmat_split ht.1.ne' hE.ne' (abs_pos.mp (hμ0.trans_le (lowE t ht))) i j
  refine LinearSystem.singular_out_bounded (w := fun i => (w.getD i 0 : ℝ))
    (N := fun i j => (hd ((G.getD i []).getD j []) / hd E : ℝ))
    (M := gmat (E.map (Int.mul (hd E))) (rests E G)) (f := fun _ _ => 0)
    (P' := fun t i => ∑ σ, κ σ * fn' a p (P σ) 0 r t i)
    (Z := univ.filter fun i : Fin w.length => flat (G.getD i []) = true) (c := x₁ / y₁)
    hw (by positivity) (by positivity) (fun t ht => ?_)
    (fun t _ => (hasDerivAt_mix a p P κ r t).hasDerivWithinAt) (fun i hi j => ?_)
    (fun i hi => signs_get hE hy₁ h5 i (by simpa using hi)) (fun t ht => (key t ⟨ht.1.le, ht.2⟩).2)
    ?_ (fun i hi => hL i (by simpa using hi)) (fun t ht i => ?_)
  · simpa only [add_zero, spl t ht] using hY t ht
  · rw [flat_get (by simpa using hi) j]; simp
  · obtain ⟨A, hA⟩ := hA
    obtain ⟨C, hC⟩ := mix_bounded (N := w.length) a p P κ r
    exact ⟨A + C, fun t ht i => (abs_sub _ _).trans
      (add_le_add (hA t ht i) (hC t ⟨ht.1.le, ht.2⟩ i))⟩
  · -- the residual
    have hX0 : 0 < (t - 0) / r := by rw [sub_zero]; exact div_pos ht.1 hr0
    have hX : |(t - 0) / r| ≤ 1 := by
      rw [abs_of_pos hX0, sub_zero]; exact (div_le_one hr0).mpr ht.2
    have hD1 : g * |val b 0 D ((t - 0) / r)| = m ^ (E.length + 1) * (t * |lval E t|) := by
      have h' : (matchOne b g (m : ℤ) 0 H m D (0 :: E) &&
        matchRows b g (0 :: E).length 0 H m R G) = true := h2
      rw [Bool.and_eq_true] at h'
      have h6 := matchOne_sound hm h'.1 ((t - 0) / r)
      have ht' : (((0 : ℤ) : ℝ) + H * ((t - 0) / r)) / m = t := by
        rw [hrdef]; field_simp; simp
      rw [ht', Int.cast_natCast, lval_cons, Int.cast_zero, zero_add, List.length_cons] at h6
      have h7 := congrArg abs (mul_left_cancel₀ hm'.ne' h6)
      rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hg', abs_of_pos ht.1,
        abs_of_pos (pow_pos hm' _)] at h7
    have hD2 : m ^ (E.length + 1) * (t * μ) / g ≤ |val b 0 D ((t - 0) / r)| := by
      rw [div_le_iff₀ hg', mul_comm (|_|), hD1]
      have := lowE t ht
      have := ht.1
      gcongr
    have hD3 : 0 < |val b 0 D ((t - 0) / r)| := by
      have := ht.1
      exact lt_of_lt_of_le (by positivity) hD2
    have hT : (2 : ℝ) ^ (eqn R i).e ≤ (w.getD i 0 : ℝ) * T := by
      have := (errAll_get h4 i i.2).2
      rw [mul_one] at this
      exact_mod_cast this
    have one (σ : Fin S) : |fn' a p (P σ) 0 r t i -
        ∑ j, gmat (0 :: E) G t i j * fn a p (P σ) 0 r t j| ≤
        (w.getD i 0 : ℝ) * ((n * T / 2 ^ p) * g / (r ^ 2 * m ^ (E.length + 1) * μ) / r ^ k *
          t ^ k) := by
      have h7 := residual_le (p := p) (hP σ) (h1 σ) i hr0 hX (abs_pos.mp hD3)
      have e1 : inh b a p D R 0 r t i = 0 := by rw [inh, noInh_get _ hf, zero_div]
      have e2 (j : Fin w.length) : mat b D R 0 r t i j = gmat (0 :: E) G t i j := by
        have := mat_eq hm hg hH h2 t i j
        rwa [Int.cast_zero, zero_div] at this
      simp only [e1, e2, sub_zero] at h7
      rw [abs_of_pos (div_pos ht.1 hr0)] at h7
      refine h7.trans ?_
      rw [sub_zero] at hD2 hD3
      have ht0 := ht.1
      calc (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p * (t / r) ^ (k + 1) / (r * |val b 0 D (t / r)|)
          ≤ n * ((w.getD i 0 : ℝ) * T) / 2 ^ p * (t / r) ^ (k + 1) /
            (r * (m ^ (E.length + 1) * (t * μ) / g)) := by gcongr
        _ = _ := by rw [div_pow, pow_succ, pow_succ]; field_simp
    have hp : t ^ (((k + 1 : ℕ) : ℝ) - 1) = t ^ k := by
      rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
    have e3 : ∑ σ, κ σ * fn' a p (P σ) 0 r t i - ∑ j : Fin w.length,
        ((hd ((G.getD i []).getD j []) / hd E : ℝ) / t +
          gmat (E.map (Int.mul (hd E))) (rests E G) t i j) * mix a p P κ r t j - 0 =
        ∑ σ, κ σ * (fn' a p (P σ) 0 r t i - ∑ j, gmat (0 :: E) G t i j * fn a p (P σ) 0 r t j) := by
      simp only [← spl t ht, mix, mul_sub, sum_sub_distrib, sub_zero, mul_sum]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun σ _ => sum_congr rfl fun j _ => by ring
    rw [hp, e3]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    set B := (w.getD i 0 : ℝ) * ((n * T / 2 ^ p) * g / (r ^ 2 * m ^ (E.length + 1) * μ) / r ^ k *
      t ^ k) with hB
    have hB0 : 0 ≤ B := by
      have := hw i
      have := ht.1
      positivity
    calc ∑ σ, |κ σ * (fn' a p (P σ) 0 r t i - ∑ j, gmat (0 :: E) G t i j * fn a p (P σ) 0 r t j)|
        ≤ ∑ σ, |κ σ| * B := sum_le_sum fun σ _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (one σ) (abs_nonneg _)
      _ = (∑ σ, |κ σ|) * B := (sum_mul _ _ _).symm
      _ ≤ K * B := mul_le_mul_of_nonneg_right hκ hB0
      _ = _ := by rw [hB, startErr]; ring

end
end QED.Quadrature.Residual
end
