/-
Released under Apache 2.0.
-/
module
public import QED.Quadrature.ResidualRate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A regular panel from any of its points, and the integral of a bilinear form

`panel_forward` goes from the left end point of a panel to the right one. With the same finite
tests `panel_from` starts at any point of the panel, in both directions, and bounds the error at
every point. This is what `panel_integral` needs: the integral over a part of the panel of a
bilinear form in the exact functions, from an approximate primitive of the form in the
approximate functions.
-/

@[expose] public section

open Set Finset MeasureTheory

namespace QED.Quadrature.Residual

noncomputable section

/-! ### The panel -/

/-- The centre of the panel `[A / m, (A + 2 H s) / m]`. -/
def mid (A H : ℤ) (s m : ℕ) : ℝ := ((A + H * (s : ℕ) : ℤ) : ℝ) / m

/-- Half of the length of the panel. -/
def rad (H : ℤ) (s m : ℕ) : ℝ := ((H * (s : ℕ) : ℤ) : ℝ) / m

section
variable {b a wd n p g δ x y dn dd s : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
  {P : List Code} {R : List Row} {w : List ℕ} {d : List ℤ} {G : List (List (List ℤ))}

/-- The residual of the approximate solution, from the tests of `panel_forward`. -/
theorem panel_residual
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R d G = true)
    (h3 : rateAll A H m δ x y w d G s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true) :
    0 < rad H s m ∧ ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m),
      ∀ i : Fin w.length, |fn' a p P (mid A H s m) (rad H s m) t i -
        ∑ j, gmat d G t i j * fn a p P (mid A H s m) (rad H s m) t j| ≤
          (w.getD i 0 : ℝ) * (dn / dd) ∧
        ∑ j : Fin w.length, |gmat d G t i j| * (w.getD j 0 : ℝ) ≤
          x / y * (w.getD i 0 : ℝ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hy⟩, hδ⟩, hs⟩, hg⟩, hdd⟩, hH⟩, hN⟩, hf⟩ := h0
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hy : 0 < y := Nat.le_of_ble_eq_true hy
  replace hδ : 0 < δ := Nat.le_of_ble_eq_true hδ
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hg : 0 < g := Nat.le_of_ble_eq_true hg
  replace hdd : 0 < dd := Nat.le_of_ble_eq_true hdd
  replace hN : P.length = w.length := Nat.eq_of_beq_eq_true hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hdd' : (0 : ℝ) < dd := by exact_mod_cast hdd
  have hHs : 0 < H * (s : ℕ) := mul_pos hH (by exact_mod_cast hs)
  set c : ℝ := mid A H s m with hc
  set r : ℝ := rad H s m with hr
  have hr0 : 0 < r := by rw [hr, rad]; push_cast; positivity
  have ea : c - r = A / m := by rw [hc, hr, mid, rad]; push_cast; ring
  have eb : c + r = (A + 2 * H * s) / m := by rw [hc, hr, mid, rad]; push_cast; ring
  have key := rateAll_sound hm hy hδ hH hs h3
  refine ⟨hr0, fun t ht i => ⟨?_, (key t (by rwa [ea, eb] at ht)).2 i⟩⟩
  have hx : |(t - c) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  rw [ea, eb] at ht
  have hD1 : m * (g * |val b 0 D ((t - c) / r)|) = m * (m ^ d.length * |lval d t|) := by
    have h' : (matchOne b g (m : ℤ) (A + H * (s : ℕ)) (H * (s : ℕ)) m D d &&
      matchRows b g d.length (A + H * (s : ℕ)) (H * (s : ℕ)) m R G) = true := h2
    rw [Bool.and_eq_true] at h'
    have h5 := matchOne_sound hm h'.1 ((t - c) / r)
    have ht' : (((A + H * (s : ℕ) : ℤ) : ℝ) + ((H * (s : ℕ) : ℤ) : ℝ) * ((t - c) / r)) / m =
        t := by
      have : ((H * (s : ℕ) : ℤ) : ℝ) = r * m := by rw [hr, rad]; field_simp
      rw [this, add_div, ← mid, ← hc]; field_simp; ring
    rw [ht', Int.cast_natCast] at h5
    have h6 := congrArg abs h5
    rwa [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm', abs_of_pos hg',
      abs_of_pos (pow_pos hm' _)] at h6
  have hD2 : m * δ / g ≤ |val b 0 D ((t - c) / r)| := by
    rw [div_le_iff₀ hg', mul_comm (|_|), mul_left_cancel₀ hm'.ne' hD1]; exact (key t ht).1
  have hD3 : 0 < |val b 0 D ((t - c) / r)| := lt_of_lt_of_le (by positivity) hD2
  have h7 := residual_le (p := p) hN h1 i hr0 hx (abs_pos.mp hD3)
  have e1 : inh b a p D R c r t i = 0 := by
    rw [inh, noInh_get _ hf, zero_div]
  have e2 (j : Fin w.length) : mat b D R c r t i j = gmat d G t i j := mat_eq hm hg hHs h2 t i j
  simp only [e1, e2, sub_zero] at h7
  refine h7.trans ?_
  have h8 : ((2 : ℝ) ^ (eqn R i).e * (n * (g * dd))) ≤
      (w.getD i 0 : ℝ) * (dn * (2 ^ p * (H * s * δ))) := by
    have h9 := (errAll_get h4 i i.2).2
    have h10 : ((H.toNat : ℕ) : ℝ) = H := by exact_mod_cast Int.toNat_of_nonneg hH.le
    rw [← h10]
    exact_mod_cast h9
  rw [pow_zero, mul_one, div_le_iff₀ (mul_pos hr0 hD3)]
  calc (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p
      = (2 ^ (eqn R i).e * (n * (g * dd))) / (2 ^ p * (g * dd)) := by field_simp
    _ ≤ ((w.getD i 0 : ℝ) * (dn * (2 ^ p * (H * s * δ)))) / (2 ^ p * (g * dd)) := by gcongr
    _ = (w.getD i 0 : ℝ) * (dn / dd) * (r * (m * δ / g)) := by
        rw [hr, rad]; push_cast; field_simp
    _ ≤ _ := by gcongr

/-- **A regular panel from any of its points.** The tests are those of `panel_forward`. The error
at the point `τ` of the panel bounds the error at every point, to the right and to the left. -/
theorem panel_from {N : ℕ} (hN : w.length = N) {Y : ℝ → Fin N → ℝ} {e τ : ℝ}
    (hY : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m),
      HasDerivAt Y (fun i => ∑ j, gmat d G t i j * Y t j) t)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R d G = true)
    (h3 : rateAll A H m δ x y w d G s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (hτ : τ ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m))
    (he : ∀ i, |Y τ i - fn a p P (mid A H s m) (rad H s m) τ i| ≤ (w.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m), ∀ i,
      |Y t i - fn a p P (mid A H s m) (rad H s m) t i| ≤ (w.getD i 0 : ℝ) *
        (Real.exp (x / y * (2 * rad H s m)) * (e + dn / dd * (2 * rad H s m))) := by
  subst hN
  obtain ⟨hr0, key⟩ := panel_residual h0 h1 h2 h3 h4
  set c := mid A H s m
  set r := rad H s m
  intro t ht i
  have hw : ∀ i : Fin w.length, (0 : ℝ) < w.getD i 0 := fun i => by
    exact_mod_cast (errAll_get h4 i i.2).1
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have large {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 2 * r) :
      (w.getD i 0 : ℝ) * (Real.exp (x / y * l) * (e + dn / dd * l)) ≤
        (w.getD i 0 : ℝ) * (Real.exp (x / y * (2 * r)) * (e + dn / dd * (2 * r))) := by
    have := hw i
    gcongr
  rcases le_total τ t with h | h
  · have sub : Icc τ t ⊆ Icc (c - r) (c + r) := Icc_subset_Icc hτ.1 ht.2
    refine (LinearSystem.regular_forward (X := Y) (P := fn a p P c r) (P' := fn' a p P c r)
      (M := gmat d G) (f := fun _ _ => 0) (w := fun i => (w.getD i 0 : ℝ)) (L := x / y)
      (d := dn / dd) (e := e) (a := τ) (b := t) hw
      (fun t ht => by simpa only [add_zero] using (hY t (sub ht)).hasDerivWithinAt)
      (fun t _ => (hasDerivAt_fn a p P c r t).hasDerivWithinAt)
      (fun t ht i => by simpa only [sub_zero] using (key t (sub ht) i).1)
      (fun t ht i => (key t (sub ht) i).2) he t ⟨h, le_rfl⟩ i).trans
        (large (sub_nonneg.mpr h) (by linarith [hτ.1, ht.2]))
  · have sub : Icc t τ ⊆ Icc (c - r) (c + r) := Icc_subset_Icc ht.1 hτ.2
    refine (LinearSystem.regular_backward (X := Y) (P := fn a p P c r) (P' := fn' a p P c r)
      (M := gmat d G) (f := fun _ _ => 0) (w := fun i => (w.getD i 0 : ℝ)) (L := x / y)
      (d := dn / dd) (e := e) (a := t) (b := τ) hw
      (fun t ht => by simpa only [add_zero] using (hY t (sub ht)).hasDerivWithinAt)
      (fun t _ => (hasDerivAt_fn a p P c r t).hasDerivWithinAt)
      (fun t ht i => by simpa only [sub_zero] using (key t (sub ht) i).1)
      (fun t ht i => (key t (sub ht) i).2) he t ⟨le_rfl, h⟩ i).trans
        (large (sub_nonneg.mpr h) (by linarith [hτ.2, ht.1]))

end

/-! ### Integrals of bilinear forms in the exact functions -/

/-- A bilinear form in two vectors which are known up to an error. -/
theorem bilinear_near {n₁ n₂ : ℕ} {k : Fin n₁ → Fin n₂ → ℝ} {q q' ω : Fin n₁ → ℝ}
    {z z' w : Fin n₂ → ℝ} {E : ℝ} (hE : 0 ≤ E) (hω : ∀ i, 0 ≤ ω i)
    (hq : ∀ i, |q i - q' i| ≤ ω i * E) (hz : ∀ j, |z j - z' j| ≤ w j * E) :
    |∑ i, ∑ j, k i j * q i * z j - ∑ i, ∑ j, k i j * q' i * z' j| ≤
      E * ∑ i, ∑ j, |k i j| * (|q' i| * w j + ω i * |z' j| + ω i * w j * E) := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have e1 : k i j * q i * z j - k i j * q' i * z' j = k i j * (q' i * (z j - z' j) +
      (q i - q' i) * z' j + (q i - q' i) * (z j - z' j)) := by ring
  have h1 : |q' i * (z j - z' j)| ≤ |q' i| * (w j * E) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
  have h2 : |(q i - q' i) * z' j| ≤ ω i * E * |z' j| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hq i) (abs_nonneg _)
  have h3 : |(q i - q' i) * (z j - z' j)| ≤ ω i * E * (w j * E) := by
    rw [abs_mul]; exact mul_le_mul (hq i) (hz j) (abs_nonneg _) (mul_nonneg (hω i) hE)
  rw [e1, abs_mul]
  calc _ ≤ |k i j| * (|q' i| * (w j * E) + ω i * E * |z' j| + ω i * E * (w j * E)) :=
        mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans (by linarith)) (abs_nonneg _)
    _ = _ := by ring

/-- The form with the entries given by lists of integers. -/
theorem form_eq {b a a' p p' g : ℕ} {A H : ℤ} {m : ℕ} {D : Code} {C : List (List Code)}
    {P Q : List Code} {d : List ℤ} {G : List (List (List ℤ))} (hm : 0 < m) (hg : 0 < g)
    (hH : 0 < H) (h : matchAll b g A H m D (C.map fun l => ⟨0, nil, l⟩) d G = true) (t : ℝ) :
    form b a a' p p' D C P Q (A / m) (H / m) t = ∑ i : Fin P.length, ∑ j : Fin Q.length,
      lval ((G.getD i []).getD j []) t / lval d t * fn a p P (A / m) (H / m) t i *
        fn a' p' Q (A / m) (H / m) t j := by
  rw [form, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h1 := mat_eq (N := max P.length Q.length) hm hg hH h t (i.castLE (le_max_left _ _))
    (j.castLE (le_max_right _ _))
  have h2 : (eqn (C.map fun l => (⟨0, nil, l⟩ : Row)) i).terms = C.getD i [] := by
    rw [eqn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases C[(i : ℕ)]? <;> rfl
  rw [mat, gmat] at h1
  simp only [Fin.val_castLE] at h1
  rw [h2] at h1
  rw [← h1, fn, fn]
  ring

/-- The integral of a function near a bilinear form of the approximate functions, with a lower
bound `l` of the denominator on the panel. -/
theorem integral_near {b a a' a₀ wd q n e o p p' σ : ℕ} {D J : Code} {C : List (List Code)}
    {P Q : List Code} (hs : σ + o = p + p') (h : bilinear b a a' a₀ wd q n e o D J C P Q = true)
    {l : ℝ} (h0 : 0 < l) {c r u v κ : ℝ} (hr : 0 < r)
    (hl : ∀ t ∈ Icc (c - r) (c + r), l ≤ |val b 0 D ((t - c) / r)|)
    (hu : u ∈ Icc (c - r) (c + r)) (hv : v ∈ Icc (c - r) (c + r)) {F : ℝ → ℝ}
    (hF : ∀ t ∈ Icc (c - r) (c + r), |F t - form b a a' p p' D C P Q c r t| ≤ κ)
    (hc : ContinuousOn F (Icc (c - r) (c + r))) :
    |(∫ t in u..v, F t) - (val a₀ σ J ((v - c) / r) - val a₀ σ J ((u - c) / r))| ≤
      (κ + n * 2 ^ e / 2 ^ (p + p') / (r * l)) * |v - u| := by
  have hx : ∀ t ∈ Icc (c - r) (c + r), |(t - c) / r| ≤ 1 := by
    intro t ht
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hsub : uIcc u v ⊆ Icc (c - r) (c + r) := ordConnected_Icc.uIcc_subset hu hv
  have hg : Continuous fun t => der a₀ σ J ((t - c) / r) / r := by
    have : Continuous (der a₀ σ J) := (Polynomial.continuous_aeval _).div_const _
    exact (this.comp (by fun_prop : Continuous fun t : ℝ => (t - c) / r)).div_const _
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun t _ => hasDerivAt_scaled a₀ σ J c r t) (hg.intervalIntegrable _ _)
  rw [← hG, ← intervalIntegral.integral_sub (hc.mono hsub).intervalIntegrable
    (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have ht' := hsub (uIoc_subset_uIcc ht)
  have hD : 0 < |val b 0 D ((t - c) / r)| := h0.trans_le (hl t ht')
  have h1 := form_le hs h hr (hx t ht') (abs_pos.mp hD)
  have h2 : |(t - c) / r| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) (hx t ht')
  have h3 : (n : ℝ) * 2 ^ e / 2 ^ (p + p') * |(t - c) / r| ^ q /
      (r * |val b 0 D ((t - c) / r)|) ≤ n * 2 ^ e / 2 ^ (p + p') / (r * l) := by
    have := hl t ht'
    calc _ ≤ (n : ℝ) * 2 ^ e / 2 ^ (p + p') * 1 / (r * l) := by gcongr
      _ = _ := by rw [mul_one]
  rw [Real.norm_eq_abs]
  have h4 := abs_sub_le (F t) (form b a a' p p' D C P Q c r t) (der a₀ σ J ((t - c) / r) / r)
  rw [abs_sub_comm (form b a a' p p' D C P Q c r t)] at h4
  linarith [hF t ht']

/-- **The integral of a function near a bilinear form of the approximate functions**, over any part
of a panel and in both directions, with the test `bilinear` for the primitive `J`. -/
theorem panel_integral {b a a' a₀ wd q n e o p p' σ : ℕ} {D J : Code} {C : List (List Code)}
    {P Q : List Code} (hs : σ + o = p + p') (h : bilinear b a a' a₀ wd q n e o D J C P Q = true)
    {δ : ℕ} (hδ : lower b 0 δ D = true) (h0 : 0 < δ) {c r u v κ : ℝ} (hr : 0 < r)
    (hu : u ∈ Icc (c - r) (c + r)) (hv : v ∈ Icc (c - r) (c + r)) {F : ℝ → ℝ}
    (hF : ∀ t ∈ Icc (c - r) (c + r), |F t - form b a a' p p' D C P Q c r t| ≤ κ)
    (hc : ContinuousOn F (Icc (c - r) (c + r))) :
    |(∫ t in u..v, F t) - (val a₀ σ J ((v - c) / r) - val a₀ σ J ((u - c) / r))| ≤
      (κ + n * 2 ^ e / 2 ^ (p + p') / (r * δ)) * |v - u| := by
  refine integral_near hs h (by exact_mod_cast h0 : (0 : ℝ) < δ) hr (fun t ht => ?_) hu hv hF hc
  have hx : |(t - c) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  simpa using lower_sound hδ hx

end

end QED.Quadrature.Residual

end
