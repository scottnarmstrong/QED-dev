/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetTwoB.TwinSpacePath
public import QED.FourLoop.SetTwoB.TwinSpaceReadOut
public import QED.FourLoop.SetOneC.NumFinalCode
public import QED.Quadrature.ResidualForm
import QED.FourLoop.SetTwoB.TwinSpaceSystemProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficient of group II(b) from the results of the panels

In the variable `u` the coefficient is an integral over `(0, 1)`. From the values at `u = 1 / 3` the
fifty-four functions are followed over regular panels in both directions, and the integral over
each panel is taken from an approximate primitive of a bilinear form. The two ends are integrals
over `(0, 1]` in the variables `u / b` and `(1 - u) / b`.

* `Passage`: the result of a part of the path, with the errors at both points and the integral.
* `panel_passage`: a passage inside one regular panel, from finite tests.
* `Passage.trans`: two passages one after the other.
* `low_deriv`, `low_integral`, `low_row` and the same for `high`: the two ends.
* `value_enclosure`: the enclosure of the coefficient.

The value, the approximate solutions and the errors are parameters.
-/

@[expose] public section

open Real Set MeasureTheory
open QED.Quadrature.Residual (Code nil val coef fn mid rad lval gmat rows matchAll rateAll errAll
  noInh bilinear formAll sizeAll panel_from panel_form lval_append gmat_append)
namespace QED.ChainPilot.Twin.Space.Value
noncomputable section
open scoped Matrix
open Space.Path (square slope order pathFun pathDen pathNum readDen readNum readPart)
open FourLoop.DressedLoop.Num (Final.val_eq Final.exp_step)

/-! ### The integral over `u` -/

/-- The integrand in the variable `u`, with the derivative of `s`, which is negative. -/
def density (u : ℝ) : ℝ := Sys.integrand (square u) * slope u

theorem density_integrable : IntegrableOn density (Ioo 0 1) :=
  (Path.integrable_square Sys.integrand).mp Sys.endStatement

theorem density_interval {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable density volume u v :=
  intervalIntegrable_iff.mpr (density_integrable.mono_set
    (uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hu hv)))

/-- **The coefficient as an integral over `(0, 1)`.** -/
theorem half_eq_density : half dressing = -(∫ u in Ioo (0 : ℝ) 1, density u) / 4 := by
  have h := Sys.readOutStatement
  rw [Sys.ReadOutStatement, Decay.coefficient_exact.2, Path.integral_square] at h
  exact h

/-- The integral in three parts. -/
theorem density_split {l r : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (h : l ≤ r) :
    ∫ u in Ioo (0 : ℝ) 1, density u =
      (∫ u in Ioc 0 l, density u) + (∫ u in l..r, density u) + ∫ u in Ioo r 1, density u := by
  have e1 : Ioo (0 : ℝ) 1 = Ioc 0 r ∪ Ioo r 1 := (Ioc_union_Ioo_eq_Ioo hr.1.le hr.2).symm
  have e2 : Ioc (0 : ℝ) r = Ioc 0 l ∪ Ioc l r := (Ioc_union_Ioc_eq_Ioc hl.1.le h).symm
  have i1 : IntegrableOn density (Ioc 0 r) :=
    density_integrable.mono_set fun x hx => ⟨hx.1, hx.2.trans_lt hr.2⟩
  rw [e1, setIntegral_union (Set.disjoint_left.mpr fun x hx hx' => hx.2.not_gt hx'.1)
    measurableSet_Ioo i1 (density_integrable.mono_set fun x hx => ⟨hr.1.trans hx.1, hx.2⟩), e2,
    setIntegral_union (Set.disjoint_left.mpr fun x hx hx' => hx.2.not_gt hx'.1) measurableSet_Ioc
      (i1.mono_set fun x hx => ⟨hx.1, hx.2.trans h⟩)
      (i1.mono_set fun x hx => ⟨hl.1.trans hx.1, hx.2⟩), intervalIntegral.integral_of_le h]

/-! ### Passages -/

/-- At the point `u` the functions are `A` up to `w e`. -/
def Near (u : ℚ) (A w : Fin 54 → ℚ) (e : ℚ) : Prop :=
  ∀ i, |pathFun u i - A i| ≤ (w i : ℝ) * e

/-- The values are replaced by others, with new weights. -/
theorem Near.change {u : ℚ} {A w A' w' : Fin 54 → ℚ} {e e' : ℚ} (h : Near u A w e)
    (t : ∀ i, w i * e + |A i - A' i| ≤ w' i * e') : Near u A' w' e' := fun i => by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (t i)
  push_cast at h1
  exact (abs_sub_le _ (A i : ℝ) _).trans ((add_le_add_left (h i) _).trans h1)

/-- **A passage** from the point `u` to the point `v`: the errors at `u` give those at `v`, and the
integral between the points is `J` up to `ε`. -/
def Passage (u v : ℚ) (A w : Fin 54 → ℚ) (e : ℚ) (A' w' : Fin 54 → ℚ) (e' J ε : ℚ) : Prop :=
  Near u A w e → Near v A' w' e' ∧ |(∫ t in (u : ℝ)..v, density t) - J| ≤ ε

/-- **Two passages one after the other.** The values at the common point are compared. -/
theorem Passage.trans {u v x : ℚ} {A w A₁ w₁ A₂ w₂ A' w' : Fin 54 → ℚ} {e e₁ e₂ e' J J' ε ε' : ℚ}
    (h : Passage u v A w e A₁ w₁ e₁ J ε) (h' : Passage v x A₂ w₂ e₂ A' w' e' J' ε')
    (t : ∀ i, w₁ i * e₁ + |A₁ i - A₂ i| ≤ w₂ i * e₂) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hx : 0 < x ∧ x < 1) : Passage u x A w e A' w' e' (J + J') (ε + ε') := fun h0 => by
  obtain ⟨h1, h2⟩ := h h0
  obtain ⟨h3, h4⟩ := h' (h1.change t)
  refine ⟨h3, ?_⟩
  have m {q : ℚ} (hq : 0 < q ∧ q < 1) : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (density_interval (m hu) (m hv))
    (density_interval (m hv) (m hx))]
  push_cast
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h2 h4)

/-! ### One regular panel -/

/-- The value of a packed polynomial at a rational point. -/
def valueAt (a p : ℕ) (c : Code) (x : ℚ) : ℚ :=
  Nat.rec (motive := fun _ => ℚ) 0 (fun k s => s + coef a c k * x ^ k) c.len / 2 ^ p

theorem valueAt_cast (a p : ℕ) (c : Code) (x : ℚ) : (valueAt a p c x : ℝ) = val a p c x := by
  have h (n : ℕ) : ((Nat.rec (motive := fun _ => ℚ) 0 (fun k s => s + coef a c k * x ^ k) n : ℚ) :
      ℝ) = ∑ k ∈ Finset.range n, (coef a c k : ℝ) * (x : ℝ) ^ k := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; push_cast; rfl
  rw [Final.val_eq, ← h, valueAt]
  push_cast
  rfl

/-- The point `X` of the panel `[A / m, (A + 2 H s) / m]`, for `|X| ≤ 1`. -/
def place (A H : ℤ) (s m : ℕ) (X : ℚ) : ℚ := (A + H * s + H * s * X) / m

theorem place_cast (A H : ℤ) (s m : ℕ) (X : ℚ) :
    (place A H s m X : ℝ) = mid A H s m + rad H s m * X := by
  rw [place, mid, rad]; push_cast; ring

theorem getD_two {α : Type} (l : List α) (z : α) (j : Fin 2) :
    (l.take 2).getD j z = l.getD j z := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.2]

/-- The integrand as the form of the panels, with zeros at the end of the denominator. -/
theorem density_form {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    density u = ∑ i : Fin 54, ∑ j : Fin 2, lval ((readNum.getD i []).getD j []) u /
      lval (readDen ++ List.replicate k 0) u * pathFun u i *
        pathFun u (j.castLE (by norm_num)) := by
  rw [density, Path.integrand_bilinear hu, lval_append]
  rfl

/-- **A passage inside one regular panel**, from the point `X = Xu` to the point `X = Xv`, in any
direction. The hypotheses `s0` to `s4` are the tests of the system, `q1` to `q6` those of the
integral, and the others are inequalities between rational numbers. The numbers `k`, `k'` of zeros
give the denominators the length of the longest numerator. -/
theorem panel_passage {k k' b a wd n p g δ x y dn dd s c : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Quadrature.Residual.Row} {w : List ℕ}
    (hw : w.length = 54) (hA : 0 < A) (hB : A + 2 * H * (s : ℤ) < m)
    -- the system
    (s0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (s1 : rows b a wd 0 n D P P R = true)
    (s2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R (pathDen ++ List.replicate k 0)
      pathNum = true)
    (s3 : rateAll A H m δ x y w (pathDen ++ List.replicate k 0) pathNum s = true)
    (s4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    -- the integral
    {b' a' wd' q n' e' o σ δ' g' h x' y' : ℕ} {D' J : Code} {C : List (List Code)} {B : List ℕ}
    (q1 : (Nat.ble 1 m && Nat.ble 1 y' && Nat.ble 1 δ' && Nat.ble 1 s && Nat.ble 1 g' &&
      decide (0 < H) && Nat.beq (Nat.add σ o) (Nat.add p p)) = true)
    (q2 : bilinear b' a a a' wd' q n' e' o D' J C P (P.take 2) = true)
    (q3 : matchAll b' g' (A + H * (s : ℕ)) (H * (s : ℕ)) m D' (C.map fun l => ⟨0, nil, l⟩)
      (readDen ++ List.replicate k' 0) readNum = true)
    (q4 : formAll 54 2 A H m δ' x' y' s B w (B.take 2) (w.take 2)
      (readDen ++ List.replicate k' 0) readNum = true)
    (q5 : sizeAll a p h 54 P B = true) (q6 : sizeAll a p h 2 (P.take 2) (B.take 2) = true)
    -- the errors
    {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hc : (x / y * (2 * H * s / m) : ℚ) ≤ c)
    (hE : 3 ^ c * (e + dn / dd * (2 * H * s / m)) ≤ E) (hE' : E * 2 ^ h ≤ 1)
    (hε : (E * (x' / y' / 2 ^ h) + n' * 2 ^ e' / 2 ^ (p + p) / (H * s / m * (m * δ' / g'))) *
      (H * s / m * |Xv - Xu|) ≤ ε) :
    Passage (place A H s m Xu) (place A H s m Xv) (fun i => valueAt a p (P.getD i nil) Xu)
      (fun i => (w.getD i 0 : ℚ)) e (fun i => valueAt a p (P.getD i nil) Xv)
      (fun i => (w.getD i 0 : ℚ)) E (valueAt a' σ J Xv - valueAt a' σ J Xu) ε := by
  intro hn
  have s0' := s0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s0'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, -⟩, -⟩, hs⟩, -⟩, -⟩, hH⟩, hN⟩, -⟩ := s0'
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hN : P.length = 54 := (Nat.eq_of_beq_eq_true hN).trans hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hHs : 0 < H * (s : ℕ) := mul_pos hH (by exact_mod_cast hs)
  have hHq : (0 : ℚ) < H := by exact_mod_cast hH
  have hr0 : 0 < rad H s m := div_pos (by exact_mod_cast hHs) hm'
  have er : rad H s m = H * s / m := by rw [rad]; push_cast; rfl
  have ea : mid A H s m - rad H s m = A / m := by rw [mid, rad]; push_cast; ring
  have eb : mid A H s m + rad H s m = (A + 2 * H * s) / m := by rw [mid, rad]; push_cast; ring
  have inside : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m),
      t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rw [ea, eb] at ht
    refine ⟨(div_pos (by exact_mod_cast hA) hm').trans_le ht.1, ht.2.trans_lt ?_⟩
    rw [div_lt_one hm']
    exact_mod_cast hB
  have there {X : ℚ} (hX : |X| ≤ 1) : (place A H s m X : ℝ) ∈
      Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m) := by
    have h : |(X : ℝ)| ≤ 1 := by exact_mod_cast hX
    obtain ⟨h5, h6⟩ := abs_le.mp h
    rw [place_cast]
    constructor <;> nlinarith
  have back (X : ℚ) : ((place A H s m X : ℝ) - mid A H s m) / rad H s m = X := by
    rw [place_cast, add_sub_cancel_left, mul_div_cancel_left₀ _ hr0.ne']
  have key := panel_from (p := p) hw (Y := pathFun) (e := (e : ℝ)) (fun t ht =>
      (Path.hasDerivAt_pathFun (inside t ht)).congr_deriv (by
        funext i; exact Finset.sum_congr rfl fun j _ => by rw [gmat_append]))
    s0 s1 s2 s3 s4 (there hu) (fun i => by
      rw [fn, back, ← valueAt_cast]
      exact_mod_cast hn i)
  have e0 : 0 ≤ e + dn / dd * (2 * H * s / m) := by positivity
  have grow : exp (x / y * (2 * rad H s m)) * (e + dn / dd * (2 * rad H s m)) ≤ (E : ℝ) := by
    have h6 : 2 * rad H s m = 2 * H * s / m := by rw [er]; ring
    rw [h6]
    refine Final.exp_step (c := c) ?_ ?_ ?_
    · have := (Rat.cast_le (K := ℝ)).mpr hc
      push_cast at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).mpr e0
      push_cast at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).mpr hE
      push_cast at this
      exact this
  have near : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m), ∀ i : Fin 54,
      |pathFun t i - fn a p P (mid A H s m) (rad H s m) t i| ≤ (w.getD i 0 : ℝ) * E :=
    fun t ht i => (key t ht i).trans (mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg _))
  have hE0 : (0 : ℝ) ≤ E := by
    have h1 : (0 : ℚ) ≤ E := le_trans (by positivity) hE
    exact_mod_cast h1
  have cont : ContinuousOn pathFun (Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m)) :=
    fun t ht => (Path.hasDerivAt_pathFun (inside t ht)).continuousAt.continuousWithinAt
  constructor
  · intro i
    have := near _ (there hv) i
    rw [fn, back, ← valueAt_cast] at this
    exact_mod_cast this
  · have hint := panel_form (Q := P.take 2) (w' := w.take 2) (B' := B.take 2) (E := (E : ℝ))
      (Z := fun t j => pathFun t (Fin.castLE (by norm_num : 2 ≤ 54) j)) hN
      (by rw [List.length_take, hN]; rfl) q1 q2 q3 q4 q5 q6 hE0 (by exact_mod_cast hE') cont
      (continuousOn_pi.mpr fun j => continuousOn_pi.mp cont _) near (fun t ht j => by
        have h1 := near t ht (Fin.castLE (by norm_num : 2 ≤ 54) j)
        rw [fn, Fin.val_castLE] at h1
        rwa [fn, getD_two, getD_two]) (there hu) (there hv)
    rw [back, back, ← valueAt_cast, ← valueAt_cast] at hint
    have e1 : ∫ t in (place A H s m Xu : ℝ)..place A H s m Xv, density t =
        ∫ t in (place A H s m Xu : ℝ)..place A H s m Xv, ∑ i : Fin 54, ∑ j : Fin 2,
          lval ((readNum.getD i []).getD j []) t / lval (readDen ++ List.replicate k' 0) t *
            pathFun t i * pathFun t (Fin.castLE (by norm_num : 2 ≤ 54) j) :=
      intervalIntegral.integral_congr fun t ht =>
        density_form (inside t (ordConnected_Icc.uIcc_subset (there hu) (there hv) ht)) k'
    rw [e1]
    push_cast
    refine hint.trans ?_
    have h5 : (place A H s m Xv : ℝ) - place A H s m Xu = rad H s m * (Xv - Xu) := by
      rw [place_cast, place_cast]; ring
    rw [h5, abs_mul, abs_of_pos hr0, er]
    have h6 := (Rat.cast_le (K := ℝ)).mpr hε
    push_cast at h6
    exact h6

/-! ### The two ends -/

/-- The system near `u = 0` in the variable `y = u / b`. -/
theorem low_deriv {b y : ℝ} (hb : 0 < b) (hb' : b < 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun y => pathFun (b * y))
      (y⁻¹ • ((Matrix.of fun i j => b * y * gmat pathDen pathNum (b * y) i j) *ᵥ
        pathFun (b * y))) y := by
  have hu : b * y ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hb hy.1, (mul_le_of_le_one_right hb.le hy.2).trans_lt hb'⟩
  have h0 := hy.1.ne'
  refine ((Path.hasDerivAt_pathFun hu).scomp y
    ((hasDerivAt_id y).const_mul b)).congr_deriv ?_
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- The system near `u = 1` in the variable `y = (1 - u) / b`. -/
theorem high_deriv {b y : ℝ} (hb : 0 < b) (hb' : b < 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun y => pathFun (1 - b * y))
      (y⁻¹ • ((Matrix.of fun i j => -(b * y * gmat pathDen pathNum (1 - b * y) i j)) *ᵥ
        pathFun (1 - b * y))) y := by
  have hu : 1 - b * y ∈ Ioo (0 : ℝ) 1 := by
    have h1 := mul_pos hb hy.1
    have h2 := (mul_le_of_le_one_right hb.le hy.2).trans_lt hb'
    constructor <;> linarith
  have h0 := hy.1.ne'
  refine ((Path.hasDerivAt_pathFun hu).scomp y
    (((hasDerivAt_id y).const_mul b).const_sub 1)).congr_deriv ?_
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- The integral near `u = 0` in the variable `y = u / b`. -/
theorem low_integral {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    IntegrableOn (fun y => b * density (b * y)) (Ioc 0 1) ∧
      ∫ y in Ioc (0 : ℝ) 1, b * density (b * y) = ∫ u in Ioc 0 b, density u := by
  have h : IntervalIntegrable density volume (b * 0) (b * 1) := by
    rw [mul_zero, mul_one, intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact density_integrable.mono_set fun x hx => ⟨hx.1, hx.2.trans_lt hb'⟩
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntervalIntegrable.const_mul ?_ b
    have := h.comp_mul_left (c := b)
    rwa [mul_div_cancel_left₀ _ hb.ne', mul_div_cancel_left₀ _ hb.ne'] at this
  · rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_zero,
      mul_one]

/-- The integral near `u = 1` in the variable `y = (1 - u) / b`. -/
theorem high_integral {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    IntegrableOn (fun y => b * density (1 - b * y)) (Ioc 0 1) ∧
      ∫ y in Ioc (0 : ℝ) 1, b * density (1 - b * y) = ∫ u in Ioo (1 - b) 1, density u := by
  have h : IntervalIntegrable density volume (1 - b) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact density_integrable.mono_set fun x hx => ⟨by linarith [hx.1], hx.2⟩
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntervalIntegrable.const_mul ?_ b
    have h1 := (h.comp_sub_left 1).symm
    rw [sub_self, sub_sub_cancel] at h1
    have := h1.comp_mul_left (c := b)
    rwa [zero_div, div_self hb.ne'] at this
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_sub_mul, mul_zero, mul_one, sub_zero,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- The integrand near `u = 0`: the logarithm of `u` is the sum of those of `b` and `y`. -/
theorem low_row {b y : ℝ} (hb : 0 < b) (hb' : b < 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    b * density (b * y) = ∑ i, (b * (readPart 0 i (b * y) - log b * readPart 1 i (b * y)) +
      log y * (-b * readPart 1 i (b * y))) * pathFun (b * y) i := by
  have hu : b * y ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hb hy.1, (mul_le_of_le_one_right hb.le hy.2).trans_lt hb'⟩
  rw [density, Path.integrand_linear hu, Finset.mul_sum, log_mul hb.ne' hy.1.ne']
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The integrand near `u = 1`: the logarithm of `u` is an analytic function of `y`. -/
theorem high_row {b y : ℝ} (hb : 0 < b) (hb' : b < 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    b * density (1 - b * y) = ∑ i, b * (readPart 0 i (1 - b * y) +
      readPart 1 i (1 - b * y) * -log (1 - b * y)) * pathFun (1 - b * y) i := by
  have hu : 1 - b * y ∈ Ioo (0 : ℝ) 1 := by
    have h1 := mul_pos hb hy.1
    have h2 := (mul_le_of_le_one_right hb.le hy.2).trans_lt hb'
    constructor <;> linarith
  rw [density, Path.integrand_linear hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The result -/

/-- The start values at `s = 4 / 3`, that is `u = 1 / 3`, in the order of the data. -/
theorem start_near {c η : Fin 54 → ℚ} {A w : Fin 54 → ℚ} {e : ℚ}
    (h : Sys.StartStatement (fun k => (c k : ℝ)) fun k => (η k : ℝ))
    (t : ∀ i, η (order i) + |c (order i) - A i| ≤ w i * e) : Near (1 / 3) A w e := fun i => by
  have h1 := h (order i)
  have e1 : square ((1 / 3 : ℚ) : ℝ) = 4 / 3 := by rw [square]; norm_num
  have h2 := (Rat.cast_le (K := ℝ)).mpr (t i)
  push_cast at h2
  rw [pathFun, e1]
  exact (abs_sub_le _ (c (order i) : ℝ) _).trans ((add_le_add_left h1 _).trans h2)

/-- **The coefficient of group II(b) from its parts.** The hypotheses are the start values, the
passages from `u = 1 / 3` to `u = b₀` and to `u = 1 - b₁`, the integrals over the two ends, and
inequalities between rational numbers. -/
theorem value_enclosure {N : ℕ} {b₀ b₁ v : ℚ} (hb₀ : 0 < b₀ ∧ b₀ ≤ 1 / 3)
    (hb₁ : 0 < b₁ ∧ b₁ ≤ 2 / 3)
    -- the start values
    {c η : Fin 54 → ℚ} {A w : Fin 54 → ℚ} {e : ℚ}
    (h₁ : Sys.StartStatement (fun k => (c k : ℝ)) fun k => (η k : ℝ))
    (t₁ : ∀ i, η (order i) + |c (order i) - A i| ≤ w i * e)
    -- the regular panels
    {A₀ w₀ A₁ w₁ : Fin 54 → ℚ} {e₀ e₁ J₀ J₁ ε₀ ε₁ : ℚ}
    (h₂ : Passage (1 / 3) b₀ A w e A₀ w₀ e₀ J₀ ε₀)
    (h₃ : Passage (1 / 3) (1 - b₁) A w e A₁ w₁ e₁ J₁ ε₁)
    -- the two ends
    {I₀ I₁ δ₀ δ₁ : ℚ}
    (h₄ : (∀ i, |pathFun b₀ i - A₀ i| ≤ (w₀ i : ℝ) * e₀) →
      |(∫ y in Ioc (0 : ℝ) 1, (b₀ : ℝ) * density (b₀ * y)) - I₀| ≤ δ₀)
    (h₅ : (∀ i, |pathFun (1 - b₁) i - A₁ i| ≤ (w₁ i : ℝ) * e₁) →
      |(∫ y in Ioc (0 : ℝ) 1, (b₁ : ℝ) * density (1 - b₁ * y)) - I₁| ≤ δ₁)
    -- the value
    (t₂ : |-(I₀ - J₀ + J₁ + I₁) / 4 - v| + (δ₀ + ε₀ + ε₁ + δ₁) / 4 ≤ 1 / 10 ^ N) :
    Coefficient (half dressing) ∧ |half dressing - v| ≤ 1 / 10 ^ N := by
  refine ⟨Decay.coefficient_exact.2 ▸ Decay.coefficient_exact.1, ?_⟩
  have r₀ : (0 : ℝ) < b₀ := by exact_mod_cast hb₀.1
  have r₀' : (b₀ : ℝ) ≤ 1 / 3 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb₀.2; push_cast at this; exact this
  have r₁ : (0 : ℝ) < b₁ := by exact_mod_cast hb₁.1
  have r₁' : (b₁ : ℝ) ≤ 2 / 3 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb₁.2; push_cast at this; exact this
  have start := start_near h₁ t₁
  obtain ⟨n₀, a₂⟩ := h₂ start
  obtain ⟨n₁, a₃⟩ := h₃ start
  have a₄ := h₄ n₀
  have a₅ := h₅ (fun i => by have := n₁ i; push_cast at this; exact this)
  rw [(low_integral r₀ (by linarith)).2] at a₄
  rw [(high_integral r₁ (by linarith)).2] at a₅
  push_cast at a₂ a₃
  have m₀ : (b₀ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨r₀, by linarith⟩
  have m₁ : 1 - (b₁ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e1 := intervalIntegral.integral_interval_sub_left (density_interval m m₁)
    (density_interval m m₀)
  rw [half_eq_density, density_split m₀ m₁ (by linarith), ← e1]
  have h6 := (Rat.cast_le (K := ℝ)).mpr t₂
  push_cast at h6
  refine le_trans ?_ h6
  generalize ∫ u in Ioc 0 (b₀ : ℝ), density u = x₀ at *
  generalize ∫ u in Ioo (1 - (b₁ : ℝ)) 1, density u = x₁ at *
  generalize ∫ u in (1 / 3 : ℝ)..(b₀ : ℝ), density u = z₀ at *
  generalize ∫ u in (1 / 3 : ℝ)..(1 - (b₁ : ℝ)), density u = z₁ at *
  rw [abs_le] at a₂ a₃ a₄ a₅
  have h7 := abs_le.mp (le_refl |-((I₀ : ℝ) - J₀ + J₁ + I₁) / 4 - v|)
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2, a₅.1, a₅.2]

end
end QED.ChainPilot.Twin.Space.Value
end
