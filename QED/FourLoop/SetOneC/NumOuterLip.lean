/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumBoundTail

/-!
# Group I(c), decimals: Lipschitz bounds of the inner functions

For fixed `L > 0` the functions `funE`, `funN`, `funQ` are Lipschitz in `K ∈ [0, κ]`, also across
the diagonal `K = L`. The constants are

* `funE_lip`: `(a² / 2) J(L) / (4 + L)`;
* `funN_lip`: `cN κ (L / (4 + L)) J(L)`;
* `funQ_lip`: `cQ κ / (4 + L)²`,

with `a = ratio κ`. The reason is that the root `r` is `1`-Lipschitz in `K` (`rootR_lip`), since
`r² = (s + K - L)² + 4 L s`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Outer

open QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K K' L s κ : ℝ}

/-! ### Elementary inequalities -/

theorem inv_lip {x y D A : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : |x - y| ≤ D) (hA : 1 / x ≤ A)
    (hB : 1 / y ≤ A) : |1 / x - 1 / y| ≤ D * (A * A) := by
  have h1 : 0 < 1 / x := by positivity
  have h2 : 0 < 1 / y := by positivity
  have e : 1 / x - 1 / y = -(x - y) * (1 / x * (1 / y)) := by field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (mul_pos h1 h2)]
  have h3 := (abs_nonneg _).trans hD
  have h4 := h1.le.trans hA
  gcongr

theorem mul_lip {x y x' y' X Y P Q : ℝ} (hx : |x| ≤ X) (hy : |y'| ≤ Y) (hP : |x - x'| ≤ P)
    (hQ : |y - y'| ≤ Q) : |x * y - x' * y'| ≤ X * Q + P * Y := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := (abs_nonneg _).trans hx
  have := (abs_nonneg _).trans hP
  gcongr

/-! ### The root and the denominators -/

/-- **The root is Lipschitz in the squared momentum with constant one.** -/
theorem rootR_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (hL : 0 ≤ L) (hs : 4 < s) :
    |rootR K L s - rootR K' L s| ≤ |K - K'| := by
  have key : ∀ {X : ℝ}, 0 ≤ X → |s + X - L| ≤ rootR X L s := fun {X} hX => by
    refine abs_le_of_sq_le_sq ?_ (rootR_nonneg _ _ _)
    rw [rootR_sq hX hL hs, sumN]
    nlinarith [mul_nonneg hL (by linarith : (0 : ℝ) ≤ s)]
  have p := rootR_pos hK hL hs
  have p' := rootR_pos hK' hL hs
  refine le_of_mul_le_mul_right ?_ (add_pos p p')
  have e : (rootR K L s - rootR K' L s) * (rootR K L s + rootR K' L s) =
      (K - K') * ((s + K - L) + (s + K' - L)) := by
    have h1 := rootR_sq hK hL hs
    have h2 := rootR_sq hK' hL hs
    unfold sumN at h1 h2
    linear_combination h1 - h2
  rw [← abs_of_pos (add_pos p p'), ← abs_mul, e, abs_mul, abs_of_pos (add_pos p p')]
  gcongr
  exact (abs_add_le _ _).trans (add_le_add (key hK) (key hK'))

theorem inv_rootR (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 ≤ L) (hs : 4 < s) :
    1 / rootR K L s ≤ ratio κ / (s + L) :=
  (inv_rootR_le hK hL hs).trans (by
    have := ratio_mono h
    have : 0 < s + L := by linarith
    gcongr)

theorem inv_sum (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 < sumN K L s + rootR K L s ∧ 1 / (sumN K L s + rootR K L s) ≤ 1 / (s + L) := by
  have h1 := sumN_ge (L := L) (s := s) hK
  have h2 := rootR_nonneg K L s
  have h3 : 0 < s + L := by linarith
  exact ⟨by linarith, one_div_le_one_div_of_le h3 (by linarith)⟩

/-- The constant of `prod_lip`. -/
def cN (κ : ℝ) : ℝ := ratio κ + κ * (2 * ratio κ + ratio κ ^ 2) / 4

theorem cN_nonneg (hκ : 0 ≤ κ) : 0 ≤ cN κ := by
  have := ratio_pos hκ
  unfold cN
  positivity

/-- `K / (r (n + r))` is Lipschitz in `K` with constant `cN κ / (s + L)²`. -/
theorem prod_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (h : K ≤ κ) (h' : K' ≤ κ) (hL : 0 ≤ L)
    (hs : 4 < s) :
    |K * (1 / rootR K L s * (1 / (sumN K L s + rootR K L s))) -
      K' * (1 / rootR K' L s * (1 / (sumN K' L s + rootR K' L s)))| ≤
      |K - K'| * (cN κ / (s + L) ^ 2) := by
  have hκ := hK.trans h
  have ha := ratio_pos hκ
  have hR : 0 < s + L := by linarith
  have p := rootR_pos hK hL hs
  have p' := rootR_pos hK' hL hs
  obtain ⟨m, i⟩ := inv_sum hK hL hs
  obtain ⟨m', i'⟩ := inv_sum hK' hL hs
  have j := inv_rootR hK h hL hs
  have j' := inv_rootR hK' h' hL hs
  have hr := rootR_lip hK hK' hL hs
  have hm : |sumN K L s + rootR K L s - (sumN K' L s + rootR K' L s)| ≤ 2 * |K - K'| := by
    have e : sumN K L s + rootR K L s - (sumN K' L s + rootR K' L s) =
        (K - K') + (rootR K L s - rootR K' L s) := by unfold sumN; ring
    rw [e]
    linarith [abs_add_le (K - K') (rootR K L s - rootR K' L s)]
  have l1 := inv_lip p p' hr j j'
  have l2 := inv_lip m m' hm i i'
  have a1 : |1 / rootR K L s| ≤ ratio κ / (s + L) := by rwa [abs_of_pos (by positivity)]
  have a2 : |1 / (sumN K' L s + rootR K' L s)| ≤ 1 / (s + L) := by
    rwa [abs_of_pos (by positivity)]
  have l3 := mul_lip a1 a2 l1 l2
  have b : |1 / rootR K' L s * (1 / (sumN K' L s + rootR K' L s))| ≤
      ratio κ / (s + L) * (1 / (s + L)) := by
    rw [abs_of_pos (by positivity)]
    gcongr
  have l4 := mul_lip (by rwa [abs_of_nonneg hK] : |K| ≤ κ) b (le_refl |K - K'|) l3
  refine l4.trans ?_
  have hd := abs_nonneg (K - K')
  have e : κ * (ratio κ / (s + L) * (2 * |K - K'| * (1 / (s + L) * (1 / (s + L)))) +
      |K - K'| * (ratio κ / (s + L) * (ratio κ / (s + L))) * (1 / (s + L))) +
      |K - K'| * (ratio κ / (s + L) * (1 / (s + L))) =
      |K - K'| * ((ratio κ + κ * (2 * ratio κ + ratio κ ^ 2) * (1 / (s + L))) / (s + L) ^ 2) := by
    field_simp
    ring
  rw [e, cN, ← mul_one_div (κ * (2 * ratio κ + ratio κ ^ 2)) 4]
  have : 1 / (s + L) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  gcongr

/-- The constant of `quot_lip` and `funQ_lip`. -/
def cQ (κ : ℝ) : ℝ := 5 / 2 * ((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4)

theorem cQ_nonneg (hκ : 0 ≤ κ) : 0 ≤ cQ κ := by
  have := ratio_pos hκ
  unfold cQ
  positivity

/-- `1 / (r q)` is Lipschitz in `K`. -/
theorem quot_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (h : K ≤ κ) (h' : K' ≤ κ) (hL : 0 ≤ L)
    (hs : 4 < s) :
    |1 / rootR K L s * (1 / denQ K L s) - 1 / rootR K' L s * (1 / denQ K' L s)| ≤
      |K - K'| * (((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4) / (s + L) ^ 3) := by
  have hκ := hK.trans h
  have ha := ratio_pos hκ
  have hR : 0 < s + L := by linarith
  have p := rootR_pos hK hL hs
  have p' := rootR_pos hK' hL hs
  have q := denQ_pos hK hL hs
  have q' := denQ_pos hK' hL hs
  have j := inv_rootR hK h hL hs
  have j' := inv_rootR hK' h' hL hs
  have hr := rootR_lip hK hK' hL hs
  have iq : ∀ {X : ℝ}, 0 ≤ X → X ≤ κ → 1 / denQ X L s ≤ ratio κ ^ 2 / (s + L) ^ 2 :=
    fun {X} hX hXκ => (inv_denQ_le hX hL hs).trans (by
      have := ratio_mono hXκ
      have := ratio_pos hX
      gcongr)
  have ub : ∀ {X : ℝ}, 0 ≤ X → X ≤ κ → rootR X L s ≤ (1 + κ / 4) * (s + L) :=
    fun {X} hX hXκ => (rootR_le hX hL hs).trans (by unfold sumN; nlinarith)
  have hq : |denQ K L s - denQ K' L s| ≤ |K - K'| * ((κ + 4) * (s + L) ^ 2) := by
    have e : denQ K L s - denQ K' L s =
        (rootR K L s - rootR K' L s) * (rootR K L s + rootR K' L s) + (K - K') * (s * L) := by
      unfold denQ
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (add_pos p p'),
      abs_of_nonneg (mul_nonneg (by linarith) hL : 0 ≤ s * L)]
    calc _ ≤ |K - K'| * ((1 + κ / 4) * (s + L) + (1 + κ / 4) * (s + L)) +
          |K - K'| * (s * L) := by
          have := ub hK h
          have := ub hK' h'
          gcongr
      _ = |K - K'| * ((2 + κ / 2) * (s + L) + s * L) := by ring
      _ ≤ _ := by
          gcongr
          have h1 : 4 * (s + L) ≤ (s + L) ^ 2 := by nlinarith
          have h2 : s * L ≤ (s + L) ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ s) hL]
          nlinarith [mul_le_mul_of_nonneg_left h1 hκ]
  have l1 := inv_lip p p' hr j j'
  have l2 := inv_lip q q' hq (iq hK h) (iq hK' h')
  have a1 : |1 / rootR K L s| ≤ ratio κ / (s + L) := by rwa [abs_of_pos (by positivity)]
  have a2 : |1 / denQ K' L s| ≤ ratio κ ^ 2 / (s + L) ^ 2 := by
    rw [abs_of_pos (by positivity)]
    exact iq hK' h'
  have l3 := mul_lip a1 a2 l1 l2
  refine l3.trans ?_
  have hd := abs_nonneg (K - K')
  have e : ratio κ / (s + L) * (|K - K'| * ((κ + 4) * (s + L) ^ 2) *
      (ratio κ ^ 2 / (s + L) ^ 2 * (ratio κ ^ 2 / (s + L) ^ 2))) +
      |K - K'| * (ratio κ / (s + L) * (ratio κ / (s + L))) * (ratio κ ^ 2 / (s + L) ^ 2) =
      |K - K'| * (((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4 * (1 / (s + L))) / (s + L) ^ 3) := by
    field_simp
  rw [e]
  have h1 : 1 / (s + L) ≤ 1 := (div_le_one hR).2 (by linarith)
  gcongr
  exact mul_le_of_le_one_right (by positivity) h1

/-! ### The inner functions -/

/-- A Lipschitz bound of the integrand gives one of the integral. -/
theorem integral_lip {f g G : ℝ → ℝ} {d : ℝ} (hf : IntegrableOn f (Ioi 4))
    (hg : IntegrableOn g (Ioi 4)) (hG : IntegrableOn G (Ioi 4))
    (h : ∀ s, 4 < s → |f s - g s| ≤ d * G s) :
    |(∫ s in Ioi (4 : ℝ), f s) - ∫ s in Ioi (4 : ℝ), g s| ≤ d * ∫ s in Ioi (4 : ℝ), G s := by
  rw [← integral_sub hf hg, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 4)) (f := fun s => f s - g s)
    (hG.const_mul d) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h))

/-- **Lipschitz bound of `E` in the first variable.** -/
theorem funE_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (h : K ≤ κ) (h' : K' ≤ κ) (hL : 0 < L) :
    |funE K L - funE K' L| ≤ ratio κ ^ 2 / 2 * (loopJ L / (4 + L)) * |K - K'| := by
  have ha := ratio_pos (hK.trans h)
  have hk := kernel_int hL.le
  have H := integral_lip (d := |K - K'|) (integrand_E hK hL.le) (integrand_E hK' hL.le)
    (hk.const_mul (ratio κ ^ 2 / 2 / (4 + L))) fun s hs => by
      have hw := rootW_pos hs
      have hR : 0 < s + L := by linarith
      have p := rootR_pos hK hL.le hs
      have p' := rootR_pos hK' hL.le hs
      have l := inv_lip p p' (rootR_lip hK hK' hL.le hs) (inv_rootR hK h hL.le hs)
        (inv_rootR hK' h' hL.le hs)
      have e : 1 / (rootR K L s * rootW s) - 1 / (rootR K' L s * rootW s) =
          (1 / rootR K L s - 1 / rootR K' L s) * (1 / rootW s) := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / rootW s)]
      calc _ ≤ |K - K'| * (ratio κ / (s + L) * (ratio κ / (s + L))) * (1 / rootW s) := by gcongr
        _ = |K - K'| * (ratio κ ^ 2 / 2 / (s + L) * (2 / (rootW s * (s + L)))) := by field_simp
        _ ≤ _ := by gcongr
  rw [integral_const_mul, ← loopJ_eq hL] at H
  exact H.trans_eq (by ring)

/-- **Lipschitz bound of `N` in the first variable**, with the factor `L / (4 + L)`. -/
theorem funN_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (h : K ≤ κ) (h' : K' ≤ κ) (hL : 0 < L) :
    |funN K L - funN K' L| ≤ 2 * cN κ * (L / (4 + L)) * loopJ L * |K - K'| := by
  have hc := cN_nonneg (hK.trans h)
  have hk := kernel_int hL.le
  have H := integral_lip (d := |K - K'|) (integrand_N hK hL.le) (integrand_N hK' hL.le)
    (hk.const_mul (2 * cN κ * (L / (4 + L)))) fun s hs => by
      have hw := rootW_pos hs
      have hR : 0 < s + L := by linarith
      have e1 : ∀ {X : ℝ}, 0 ≤ X → (sumN X L s / rootR X L s - 1) / rootW s =
          4 * L / rootW s * (X * (1 / rootR X L s * (1 / (sumN X L s + rootR X L s)))) :=
        fun {X} hX => by
          have p := rootR_pos hX hL.le hs
          have m := (inv_sum hX hL.le hs).1
          have q := sumN_sub_rootR hX hL.le hs
          have : sumN X L s / rootR X L s - 1 =
              (sumN X L s - rootR X L s) / rootR X L s := by field_simp
          rw [this, q]
          field_simp
      rw [e1 hK, e1 hK', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * L / rootW s)]
      calc _ ≤ 4 * L / rootW s * (|K - K'| * (cN κ / (s + L) ^ 2)) := by
            have := prod_lip hK hK' h h' hL.le hs
            gcongr
        _ = |K - K'| * (2 * cN κ * (L / (s + L)) * (2 / (rootW s * (s + L)))) := by
            field_simp
            ring
        _ ≤ _ := by gcongr
  rw [integral_const_mul, ← loopJ_eq hL] at H
  exact H.trans_eq (by ring)

/-- **Lipschitz bound of `Q` in the first variable.** -/
theorem funQ_lip (hK : 0 ≤ K) (hK' : 0 ≤ K') (h : K ≤ κ) (h' : K' ≤ κ) (hL : 0 < L) :
    |funQ K L - funQ K' L| ≤ cQ κ / (4 + L) ^ 2 * |K - K'| := by
  have hκ := hK.trans h
  have ha := ratio_pos hκ
  have hk := kernel_int hL.le
  have hG : IntegrableOn (fun s => ((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4) *
      (1 / (s + L) ^ 3 + 2 / (4 + L) ^ 2 * (2 / (rootW s * (s + L))))) (Ioi 4) :=
    ((cube_facts hL.le).1.add (hk.const_mul _)).const_mul _
  have H := integral_lip (d := |K - K'|) (integrand_Q hK hL.le) (integrand_Q hK' hL.le)
    hG fun s hs => by
      have hw := rootW_pos hs
      have hR : 0 < s + L := by linarith
      have hs0 : 0 < s := by linarith
      have e1 : ∀ X, s / (rootR X L s * rootW s * denQ X L s) =
          s / rootW s * (1 / rootR X L s * (1 / denQ X L s)) := fun X => by ring
      rw [e1, e1, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < s / rootW s)]
      calc _ ≤ (1 + 4 / rootW s) *
            (|K - K'| * (((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4) / (s + L) ^ 3)) := by
            have := quot_lip hK hK' h h' hL.le hs
            have := (div_rootW hs).2
            gcongr
        _ = |K - K'| * (((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4) *
            (1 / (s + L) ^ 3 + 2 / (s + L) ^ 2 * (2 / (rootW s * (s + L))))) := by
            field_simp
            ring
        _ ≤ _ := by gcongr
  rw [integral_const_mul, integral_add (cube_facts hL.le).1 (hk.const_mul _),
    integral_const_mul, (cube_facts hL.le).2, ← loopJ_eq hL] at H
  have hJ := loopJ_le_one hL
  calc _ ≤ _ := H
    _ ≤ |K - K'| * (((κ + 4) * ratio κ ^ 5 + ratio κ ^ 4) *
        (1 / (2 * (4 + L) ^ 2) + 2 / (4 + L) ^ 2 * 1)) := by gcongr
    _ = _ := by unfold cQ; field_simp; ring

/-- The derivative is at most the Lipschitz constant. -/
theorem slope_le {f : ℝ → ℝ} {f' C : ℝ} (hK : 0 < K) (h : K < κ) (hC : 0 ≤ C)
    (hf : HasDerivAt f f' K) (hl : ∀ x, 0 ≤ x → x ≤ κ → |f x - f K| ≤ C * |x - K|) :
    |f'| ≤ C := by
  refine hf.le_of_lip' hC ?_
  filter_upwards [Ioo_mem_nhds hK h] with x hx
  exact hl x hx.1.le hx.2.le

end

end QED.FourLoop.DressedLoop.Num.Outer

end
