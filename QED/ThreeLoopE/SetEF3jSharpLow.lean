/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPiece
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reduced graph of f3j times a function of the contracted block

When the lines `2, 5` are contracted (`s = 0`), the kernel of f3j is a function of `α₂, α₅` times
the kernel of the reduced graph on the lines `0, 1, 3, 4`. This file bounds the second factor, with
the lines `2, 5` frozen at one (`jsFr`), and integrates it against any integrable function of
`α₂, α₅`.

* `jdMaj_zero_le_sep`: the separated bound `jdMaj_le_sep` at `s = 0`, without a gate in `s`.
* `jsLow_integrable`: integrability of `f (α₂, α₅)` times the majorant of the reduced graph.
* `jsLow_dom`: the same as a domination, uniform in the dimension.
* `jdK_diff_t_zero`: the finite difference in `t` at `s = 0`.
-/

public section

open MeasureTheory Set Function Filter Topology
open QED.Algebra.IBPCert (Poly)
open scoped ENNReal

namespace QED.ThreeLoopE.SetEF3j

open SetESep

variable {α : Fin 6 → ℝ} {t : ℝ}

/-- The parameters with the lines `2, 5` frozen at one. -/
@[expose] def jsFr (α : Fin 6 → ℝ) : Fin 6 → ℝ := ![α 0, α 1, 1, α 3, α 4, 1]

theorem jsFr_pos (h : ∀ i, 0 < α i) : ∀ i, 0 < jsFr α i := by
  intro i; fin_cases i <;> simp [jsFr, h]

theorem measurable_jsFr : Measurable jsFr := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> simp only [jsFr] <;> first | exact measurable_pi_apply _ | exact measurable_const

theorem jdB_zero (α : Fin 6 → ℝ) : jdB 0 α = α 4 := by unfold jdB; ring

theorem jdC_zero_fr (t : ℝ) (α : Fin 6 → ℝ) : jdC 0 t (jsFr α) = jdC 0 t α := by
  simp [jdC, jdW, jdB, jsFr]

/-! ### The separated bound at `s = 0` -/

private theorem jdBl_cont {p q r a : ℝ} {b : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hb : ContinuousAt b s)
    (h0 : 0 < b s) : ContinuousAt (fun s => jdBl p q r a (b s)) s := by
  have h1 : a + b s ≠ 0 := (add_pos ha h0).ne'
  have c1 : ContinuousAt (fun s => a + b s) s := continuousAt_const.add hb
  have c2 : ContinuousAt (fun s => b s / (a + b s)) s := hb.div c1 h1
  have c3 : ContinuousAt (fun s => a / (a + b s)) s := continuousAt_const.div c1 h1
  unfold jdBl jdTwo sepBlock
  exact ((c1.rpow_const (Or.inl h1)).add (c1.rpow_const (Or.inl h1))).mul
    ((((c1.rpow_const (Or.inl h1)).mul (c2.rpow_const
      (Or.inl (div_pos h0 (add_pos ha h0)).ne'))).mul
      (c3.rpow_const (Or.inl (div_pos ha (add_pos ha h0)).ne'))).mul
      (Real.continuous_exp.continuousAt.comp (c1.mul (c2.pow 2)).neg))

/-- **The separated bound at `s = 0`.** There is no gate between the first two blocks. -/
theorem jdMaj_zero_le_sep (m : JMon) {φ : ℝ} (hφ : 0 ≤ φ) (lx ly : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Fin 6 → ℝ) (t : ℝ), (∀ i, 0 < α i) → 0 < t →
      (if lx then α 5 / jV α ≤ 1 / 2 else 1 / 2 ≤ α 5 / jV α) →
      (if ly then α 4 / (α 1 + α 4) < 1 / 2 else 1 / 2 ≤ α 4 / (α 1 + α 4)) →
      jdMaj m 0 t α ≤ C * jdSep m 0 φ lx ly 0 t α := by
  obtain ⟨C, hC, b⟩ := jdMaj_le_sep m le_rfl hφ lx ly
  refine ⟨C, hC, fun α t h ht rx ry => ?_⟩
  have l : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have c0 : ContinuousAt (fun s : ℝ => (s, t)) 0 := by fun_prop
  have cM : Tendsto (fun s => jdMaj m s t α) (𝓝[>] 0) (𝓝 (jdMaj m 0 t α)) :=
    ((continuousAt_jdMaj m h (p := (0, t)) le_rfl ht.le).comp (f := fun s : ℝ => (s, t))
      c0).tendsto.mono_left l
  have cB : ContinuousAt (fun s => jdB s α) 0 := by unfold jdB; fun_prop
  have pB := jdB_pos h (le_refl (0 : ℝ)); have pW := jdW_pos h (le_refl (0 : ℝ))
  have cW : ContinuousAt (fun s => jdW s α) 0 := continuousAt_const.add cB
  have cC : ContinuousAt (fun s => jdC s t α) 0 :=
    continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.mul cB).div cW pW.ne'))
  have cS : Tendsto (fun s => C * jdSep m 0 φ lx ly s t α) (𝓝[>] 0)
      (𝓝 (C * jdSep m 0 φ lx ly 0 t α)) := by
    refine Tendsto.mono_left (ContinuousAt.tendsto ?_) l
    unfold jdSep
    simp only [neg_zero, Real.rpow_zero]
    exact continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.mul
      (jdBl_cont (h 1) cB pB)).mul (jdBl_cont (h 0) cC (jdC_pos h le_rfl ht.le))))
  refine le_of_tendsto_of_tendsto cM cS ?_
  have e0 : jdB 0 α / jdW 0 α = α 4 / (α 1 + α 4) := by rw [jdW, jdB_zero]
  have reg : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      if ly then jdB s α / jdW s α ≤ 1 / 2 else 1 / 2 ≤ jdB s α / jdW s α := by
    cases ly
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      simp only [Bool.false_eq_true, ite_false] at ry ⊢
      have q := jdB_pos h hs'.le
      have mono : α 4 ≤ jdB s α := le_add_of_nonneg_right (mul_nonneg hs'.le (jdDel_pos h).le)
      rw [div_le_div_iff₀ two_pos (add_pos (h 1) (h 4))] at ry
      rw [jdW, div_le_div_iff₀ two_pos (add_pos (h 1) q)]
      linarith
    · simp only [ite_true] at ry ⊢
      have c : Tendsto (fun s => jdB s α / jdW s α) (𝓝[>] 0) (𝓝 (α 4 / (α 1 + α 4))) := by
        rw [← e0]; exact (cB.div cW pW.ne').tendsto.mono_left l
      filter_upwards [c.eventually_lt_const ry] with s hs
      exact hs.le
  filter_upwards [self_mem_nhdsWithin, reg] with s hs hr
  exact b α s t h hs ht rx hr

/-! ### Integration against a function of the contracted block -/

/-- The exponent condition for the reduced graph with gate power `φ / 3`, in the form that reduces
fast in the kernel. The arguments are the triples of the exponents; `ti` says whether the parameter
`t` is integrated. The exponents of the block `{2, 5}` do not enter. -/
@[expose] def jsCk (j k b b' c n : ℤ) (ti ly : Bool) (φ : ℤ) : Bool :=
  jpPos (Int.sub (Int.sub 6 j) φ) && jpPos (Int.add (Int.sub 6 k) φ) &&
  jpPos (Int.sub (Int.add (Int.sub c 3) (Int.add k k)) φ) &&
  (bif ly then jpPos (Int.add (Int.add (Int.sub b 3) (Int.add j j)) φ) else
    jpPos (Int.sub (Int.add b' 3) φ) && jpPos (Int.add j 10)) &&
  (!ti || jpPos (Int.sub (Int.add n 3) φ))

/-- The exponent condition for the reduced graph. -/
@[expose] def jsOk (ti : Bool) (m : JMon) : Bool :=
  [true, false].all fun ly => jpGate.any fun φ =>
    jsCk (Int.mul 3 m.j) (Int.mul 3 m.k) (Int.mul 3 m.b) (Int.mul 3 m.b') (Int.mul 3 m.c)
      (Int.mul 3 (.ofNat m.n)) ti ly (.ofNat φ)

/-- The condition as inequalities between real numbers. -/
private def CkR (m : JMon) (ti ly : Bool) (φ : ℕ) : Prop :=
  (3 * m.j + φ + 1 : ℝ) ≤ 6 ∧ (3 * m.k - φ + 1 : ℝ) ≤ 6 ∧
    (1 : ℝ) ≤ 3 * m.c - 3 + 6 * m.k - φ ∧
    (if ly then (1 : ℝ) ≤ 3 * m.b - 3 + 6 * m.j + φ else
      (1 : ℝ) ≤ 3 * m.b' + 3 - φ ∧ (-3 : ℝ) ≤ m.j) ∧
    (ti = true → (φ : ℝ) + 1 ≤ 3 + 3 * m.n)

private theorem jsCk_real {m : JMon} {ti ly : Bool} {φ : ℕ}
    (h : jsCk (Int.mul 3 m.j) (Int.mul 3 m.k) (Int.mul 3 m.b) (Int.mul 3 m.b') (Int.mul 3 m.c)
      (Int.mul 3 (.ofNat m.n)) ti ly (.ofNat φ) = true) : CkR m ti ly φ := by
  simp only [jsCk, Bool.and_eq_true, jpPos_iff, jp_sub_eq, Poly.int_add_eq, Poly.int_mul_eq,
    Int.ofNat_eq_natCast] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have r1 : 3 * m.j + φ + 1 ≤ 6 := by omega
  have r2 : 3 * m.k - φ + 1 ≤ 6 := by omega
  have r3 : 1 ≤ 3 * m.c - 3 + 6 * m.k - φ := by omega
  refine ⟨by exact_mod_cast r1, by exact_mod_cast r2, by exact_mod_cast r3, ?_, fun e => ?_⟩
  · cases ly
    · simp only [Bool.cond_false, Bool.and_eq_true, jpPos_iff] at h4
      have r4 : 1 ≤ 3 * m.b' + 3 - φ := by omega
      have r5 : -3 ≤ m.j := by omega
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨by exact_mod_cast r4, by exact_mod_cast r5⟩
    · simp only [Bool.cond_true, jpPos_iff] at h4
      have r4 : 1 ≤ 3 * m.b - 3 + 6 * m.j + φ := by omega
      simp only [ite_true]; exact_mod_cast r4
  · simp only [e, Bool.not_true, Bool.false_or, jpPos_iff] at h5
    have r4 : (φ : ℤ) + 1 ≤ 3 + 3 * m.n := by omega
    exact_mod_cast r4

private theorem sel_lintegral {i : Bool} {e : ℝ} (h : i = true → -1 < e) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (jdSel i x ^ e) < ∞ := by
  cases i
  · simp [jdSel]
  · simpa [jdSel] using sep_lintegral_rpow_lt_top (h rfl)

/-- **The majorant of the reduced graph is integrable against every integrable function of the
contracted block.** -/
theorem jsLow_integrable {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f))
    (h0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (hi : jdI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    {m : JMon} {ti : Bool} (h : jsOk ti m = true) :
    IntegrableOn (fun α => ∫ p in sepSquare,
      f (α 2) (α 5) * jdMaj m 0 (jdSel ti p.2) (jsFr α)) jdOrth := by
  have ck (ly : Bool) : ∃ φ : ℕ, CkR m ti ly φ := by
    simp only [jsOk, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨φ, -, e⟩ := h ly (by cases ly <;> simp)
    exact ⟨φ, jsCk_real e⟩
  choose φ hck using ck
  have bd (ly : Bool) := jdMaj_zero_le_sep m (φ := φ ly / 3) (by positivity) true ly
  choose C hC hb using bd
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB 0) := by unfold jdB; fun_prop
  have mW : Measurable (jdW 0) := by unfold jdW; fun_prop
  have q (i : Fin 6) : Measurable fun α : Fin 6 → ℝ => α i := measurable_pi_apply i
  have mf : Measurable fun α : Fin 6 → ℝ => f (α 2) (α 5) :=
    hf.comp (f := fun α : Fin 6 → ℝ => (α 2, α 5)) ((q 2).prodMk (q 5))
  -- the blocks of the reduced graph
  let g (ly : Bool) (a b : ℝ) : ℝ := jdBl (-m.j + 0 - φ ly / 3)
    (jdEnd ly (2 + m.b + 0 - φ ly / 3) (m.b' - φ ly / 3)).1
    (jdEnd ly (2 + m.b + 0 - φ ly / 3) (m.b' - φ ly / 3)).2 a b
  let k (ly : Bool) (a b : ℝ) : ℝ := jdBl (-m.k + φ ly / 3) (2 + m.c + φ ly / 3) 0 a b
  let c (ly : Bool) : ℝ := C ly * jdBl (-1 - m.i - 0) (jdEnd true (1 + m.a - 0) (m.a' - 0)).1
    (jdEnd true (1 + m.a - 0) (m.a' - 0)).2 1 1
  have hc (ly : Bool) : 0 ≤ c ly := mul_nonneg (hC ly).le (jdBl_nonneg _ _ _ one_pos one_pos)
  have key (ly : Bool) {t : ℝ} (ht : 0 < t) {α : Fin 6 → ℝ} (hα : ∀ i, 0 < α i)
      (ry : if ly then α 4 / (α 1 + α 4) < 1 / 2 else 1 / 2 ≤ α 4 / (α 1 + α 4)) :
      jdMaj m 0 t (jsFr α) ≤ t ^ (m.n - φ ly / 3 : ℝ) * (c ly *
        (g ly (α 1) (α 4) * k ly (α 0) (jdC 0 t α))) := by
    refine (hb ly (jsFr α) t (jsFr_pos hα) ht (by norm_num [jsFr, jV]) ry).trans_eq ?_
    have eB : jdB 0 (jsFr α) = α 4 := jdB_zero _
    rw [jdSep, eB, jdC_zero_fr]
    simp only [neg_zero, Real.rpow_zero, one_mul, c, g, k]
    change C ly * (_ * (jdBl _ _ _ 1 1 * jdBl _ _ _ (α 1) (α 4) * jdBl _ _ _ (α 0) _)) = _
    ring
  let G (ly : Bool) (t : ℝ) (α : Fin 6 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (f (α 2) (α 5)) *
    ENNReal.ofReal (g ly (α 1) (α 4)) * ENNReal.ofReal (k ly (α 0) (jdC 0 t α))
  have mg (ly : Bool) : Measurable (uncurry fun a b => ENNReal.ofReal (g ly a b)) :=
    measurable_jdBl _ _ _
  have mk (ly : Bool) : Measurable (uncurry fun a b => ENNReal.ofReal (k ly a b)) :=
    measurable_jdBl _ _ _
  have mC (t : ℝ) : Measurable (jdC 0 t) := by unfold jdC; fun_prop
  have mG (ly : Bool) (t : ℝ) : Measurable (G ly t) :=
    (mf.ennreal_ofReal.mul ((mg ly).comp ((measurable_pi_apply 1).prodMk
      (measurable_pi_apply 4)))).mul ((mk ly).comp ((measurable_pi_apply 0).prodMk (mC t)))
  let I (ly : Bool) : ℝ≥0∞ := jdI (fun a b => ENNReal.ofReal (f a b)) *
    jdI (fun a b => ENNReal.ofReal (g ly a b)) * jdI (fun a b => ENNReal.ofReal (k ly a b))
  have hG (ly : Bool) {t : ℝ} (ht : 0 < t) : ∫⁻ α in jdOrth, G ly t α ≤ I ly := by
    refine le_trans (le_of_eq ?_) (jd_three_block (f := fun a b => ENNReal.ofReal (f a b))
      (g := fun a b => ENNReal.ofReal (g ly a b)) (h := fun a b => ENNReal.ofReal (k ly a b))
      hf.ennreal_ofReal (mg ly) (mk ly) (τ₁ := fun _ => 0)
      (τ₂ := fun α => max (t * (α 1 * jdB 0 α / jdW 0 α)) 0) measurable_const
      (((((measurable_pi_apply 1).mul mB).div mW).const_mul t).max measurable_const)
      (fun _ => le_rfl) (fun _ => le_max_right _ _) (fun _ _ _ _ => rfl) ?_)
    · refine setLIntegral_congr_fun measurableSet_jdOrth fun α hα => ?_
      have h := mem_jdOrth.1 hα
      have w : max (t * (α 1 * jdB 0 α / jdW 0 α)) 0 = t * (α 1 * jdB 0 α / jdW 0 α) :=
        max_eq_left (mul_nonneg ht.le (div_pos (mul_pos (h 1) (jdB_pos h le_rfl))
          (jdW_pos h le_rfl)).le)
      simp only [G, w, add_zero]
      rfl
    · intro x c i hi
      fin_cases hi <;> simp [jdW, jdB, jdDel, jV]
  have hI (ly : Bool) : I ly < ∞ := by
    obtain ⟨r2, r3, r4, r5, -⟩ := hck ly
    have r8 : (0 : ℝ) ≤ φ ly := Nat.cast_nonneg _
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hi ?_)
      (jdI_jdBl_lt_top (by linarith) (by norm_num) (by linarith))
    cases ly
    · simp only [Bool.false_eq_true, ite_false] at r5
      obtain ⟨r5, r6⟩ := r5
      simp only [g, jdEnd, Bool.false_eq_true, ite_false]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true] at r5
      simp only [g, jdEnd, ite_true]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
  have hsel : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => (jsFr x.1, (0 : ℝ), jdSel ti x.2.2) :=
    (measurable_jsFr.comp measurable_fst).prodMk (measurable_const.prodMk
      ((measurable_jdSel ti).comp (measurable_snd.comp measurable_snd)))
  refine sep_integrable_unitSquare
    (R := fun p α => f (α 2) (α 5) * jdMaj m 0 (jdSel ti p.2) (jsFr α)) measurableSet_jdOrth
    ((mf.comp measurable_fst).mul ((measurable_jdMaj m).comp hsel)) (fun p hp α hα =>
      mul_nonneg (h0 _ _ (mem_jdOrth.1 hα 2) (mem_jdOrth.1 hα 5)) (jdMaj_nonneg m
        (jsFr_pos (mem_jdOrth.1 hα)) le_rfl (jdSel_pos hp.2.1).le)) ?_
  let H (ly : Bool) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (jdSel ti t ^ (m.n - φ ly / 3 : ℝ)) * (ENNReal.ofReal (c ly) * I ly)
  have mH (ly : Bool) : Measurable fun p : ℝ × ℝ => H ly p.2 :=
    ((((measurable_jdSel ti).pow_const _).ennreal_ofReal).mul_const _).comp measurable_snd
  have step : ∀ p ∈ sepSquare, ∫⁻ α in jdOrth,
      ENNReal.ofReal (f (α 2) (α 5) * jdMaj m 0 (jdSel ti p.2) (jsFr α)) ≤
        ∑ ly : Bool, H ly p.2 := by
    intro p hp
    have pt := jdSel_pos (i := ti) hp.2.1
    calc _ ≤ ∫⁻ α in jdOrth, ∑ ly : Bool, ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ ly / 3 : ℝ)) *
            ENNReal.ofReal (c ly) * G ly (jdSel ti p.2) α := by
          refine setLIntegral_mono' measurableSet_jdOrth fun α hα => ?_
          have hα' := mem_jdOrth.1 hα
          have f0 := h0 _ _ (hα' 2) (hα' 5)
          obtain ⟨ly, hy⟩ : ∃ ly : Bool, if ly then α 4 / (α 1 + α 4) < 1 / 2 else
              1 / 2 ≤ α 4 / (α 1 + α 4) := by
            rcases lt_or_ge (α 4 / (α 1 + α 4)) (1 / 2) with r | r
            · exact ⟨true, by simpa using r⟩
            · exact ⟨false, by simpa using r⟩
          refine le_trans ?_ (Finset.single_le_sum (f := fun ly : Bool =>
            ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ ly / 3 : ℝ)) * ENNReal.ofReal (c ly) *
              G ly (jdSel ti p.2) α) (fun _ _ => zero_le) (Finset.mem_univ ly))
          have g0 : 0 ≤ g ly (α 1) (α 4) := jdBl_nonneg _ _ _ (hα' 1) (hα' 4)
          have t0 := Real.rpow_nonneg pt.le (m.n - φ ly / 3 : ℝ)
          simp only [G]
          rw [← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul f0,
            ← ENNReal.ofReal_mul (mul_nonneg f0 g0), ← ENNReal.ofReal_mul (mul_nonneg t0 (hc ly))]
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (key ly pt hα' hy)
            f0).trans_eq ?_)
          ring
      _ = ∑ ly : Bool, ∫⁻ α in jdOrth, ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ ly / 3 : ℝ)) *
            ENNReal.ofReal (c ly) * G ly (jdSel ti p.2) α :=
          lintegral_finsetSum _ fun ly _ => (mG ly _).const_mul _
      _ ≤ _ := Finset.sum_le_sum fun ly _ => by
          rw [lintegral_const_mul _ (mG ly _), mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right (hG ly pt) _) _
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) step) ?_
  rw [lintegral_finsetSum _ fun ly _ => mH ly]
  refine ENNReal.sum_lt_top.2 fun ly _ => ?_
  have me : Measurable fun x : ℝ => ENNReal.ofReal (jdSel ti x ^ (m.n - φ ly / 3 : ℝ)) :=
    ((measurable_jdSel ti).pow_const _).ennreal_ofReal
  have h2 : ti = true → -1 < (m.n - φ ly / 3 : ℝ) := fun e => by
    have := (hck ly).2.2.2.2 e
    linarith
  have e : ∫⁻ p in sepSquare, H ly p.2 = (∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (jdSel ti x ^ (m.n - φ ly / 3 : ℝ))) * (ENNReal.ofReal (c ly) * I ly) := by
    rw [sepSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := lintegral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) (f := fun _ => 1) (g := H ly)
      aemeasurable_const (me.mul_const _).aemeasurable
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one] at this
    rw [this, lintegral_mul_const _ me]
  rw [e]
  exact ENNReal.mul_lt_top (sel_lintegral h2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hI ly))

/-! ### Domination -/

/-- The integrated norm of the kernel of the reduced graph times a monomial. With `ti` false the
parameter `t` is one. -/
@[expose] noncomputable def jsLowP (d : ℂ) (m : JMon) (ti : Bool) (α : Fin 6 → ℝ) : ℝ :=
  jdPre α * ∫ p in sepSquare, ‖jdK d m 0 (jdSel ti p.2) α‖

private theorem low_cont {f : ℝ × ℝ → ℝ} (ti : Bool)
    (hf : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → ContinuousAt f p) :
    IntegrableOn (fun p : ℝ × ℝ => f (0, jdSel ti p.2)) sepSquare := by
  have hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ jdSel ti x := by
    intro x hx; cases ti <;> simp [jdSel, hx]
  have cs : Continuous fun p : ℝ × ℝ => ((0 : ℝ), jdSel ti p.2) := by
    cases ti <;> simp only [jdSel, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop
  have hc : ContinuousOn (fun p : ℝ × ℝ => f (0, jdSel ti p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun p hp => ((hf _ le_rfl (hs _ hp.2.1)).comp (f := fun p : ℝ × ℝ => ((0 : ℝ), jdSel ti p.2))
      cs.continuousAt).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- **Domination of the reduced graph against a function of the contracted block**, uniformly in
the dimension. -/
theorem jsLow_dom {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f))
    (h0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (hi : jdI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    {m : JMon} {ti : Bool} (hm : jsOk ti m = true) :
    ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth,
      f (α 2) (α 5) * jsLowP d m ti (jsFr α) ≤ g α := by
  refine ⟨_, jsLow_integrable hf h0 hi hm, fun d hd α hα => ?_⟩
  have h := jsFr_pos (mem_jdOrth.1 hα)
  have f0 := h0 _ _ (mem_jdOrth.1 hα 2) (mem_jdOrth.1 hα 5)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ f0
  rw [jsLowP, ← integral_const_mul]
  refine setIntegral_mono_on ((low_cont (f := fun p => ‖jdK d m p.1 p.2 (jsFr α)‖) ti
      fun _ h1 h2 => (continuousAt_jdK d m h h1 h2).norm).const_mul _)
    (low_cont (f := fun p => jdMaj m p.1 p.2 (jsFr α)) ti fun _ h1 h2 =>
      continuousAt_jdMaj m h h1 h2) (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
  exact norm_jdK_le hd m h le_rfl (jdSel_pos hp.2.1).le

theorem jsLowP_nonneg (d : ℂ) (m : JMon) (ti : Bool) (h : ∀ i, 0 < α i) : 0 ≤ jsLowP d m ti α :=
  mul_nonneg (jdPre_pos h).le (integral_nonneg fun _ => norm_nonneg _)

/-! ### The difference in `t` at `s = 0` -/

/-- The value at `(0, 1)`. -/
theorem jdK_le_zero (d : ℂ) (m : JMon) : jdPre α * ‖jdK d m 0 1 α‖ = jsLowP d m false α := by
  simp [jsLowP, jdSel, sepSquare, Measure.volume_eq_prod]

/-- **The difference in `t` at `s = 0`.** -/
theorem jdK_diff_t_zero (d : ℂ) (m : JMon) (hn : m.n = 0) (h : ∀ i, 0 < α i) :
    jdPre α * ‖jdK d m 0 1 α - jdK d m 0 0 α‖ ≤
      ((jdDt d m).map fun q => ‖q.1‖ * jsLowP d q.2 true α).sum := by
  have hK (q : JMon) : ContinuousOn (fun t => jdK d q 0 t α) (Icc 0 1) := fun t ht =>
    ((continuousAt_jdK d q h (p := (0, t)) le_rfl ht.1).comp (f := fun t : ℝ => ((0 : ℝ), t))
      (by fun_prop)).continuousWithinAt
  have hKi (q : JMon) : IntegrableOn (fun t => ‖jdK d q 0 t α‖) (Ioo 0 1) :=
    ((hK q).norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hS (L : List (ℂ × JMon)) : ContinuousOn (fun t => jdSum d L 0 t α) (Icc 0 1) := by
    induction L with
    | nil => simpa [jdSum] using continuousOn_const
    | cons q L ih =>
      simp only [jdSum, List.map_cons, List.sum_cons] at ih ⊢
      exact (continuousOn_const.mul (hK q.2)).add ih
  have hP (q : JMon) : jsLowP d q true α = jdPre α * ∫ t in Ioo (0 : ℝ) 1, ‖jdK d q 0 t α‖ := by
    have e := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) (fun _ => (1 : ℝ)) fun t => ‖jdK d q 0 t α‖
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at e
    simp only [one_mul] at e
    rw [jsLowP, sepSquare]
    simp only [jdSel, ite_true]
    rw [e]; simp
  have hL : ∀ L : List (ℂ × JMon), IntegrableOn (fun t => ‖jdSum d L 0 t α‖) (Ioo 0 1) ∧
      jdPre α * ∫ t in Ioo (0 : ℝ) 1, ‖jdSum d L 0 t α‖ ≤
        (L.map fun q => ‖q.1‖ * jsLowP d q.2 true α).sum := by
    intro L
    have hi (L : List (ℂ × JMon)) : IntegrableOn (fun t => ‖jdSum d L 0 t α‖) (Ioo 0 1) :=
      ((hS L).norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨hi L, ?_⟩
    induction L with
    | nil => simp [jdSum]
    | cons q L ih =>
      rw [List.map_cons, List.sum_cons]
      refine le_trans ?_ (add_le_add le_rfl ih)
      have e : ‖q.1‖ * jsLowP d q.2 true α + jdPre α * ∫ t in Ioo (0 : ℝ) 1, ‖jdSum d L 0 t α‖ =
          jdPre α * ∫ t in Ioo (0 : ℝ) 1, (‖q.1‖ * ‖jdK d q.2 0 t α‖ + ‖jdSum d L 0 t α‖) := by
        rw [integral_add ((hKi q.2).const_mul _) (hi L), integral_const_mul, hP]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (integral_mono (hi _) (((hKi q.2).const_mul _).add (hi L))
        fun t => ?_) (jdPre_pos h).le
      simp only [jdSum, List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le le_rfl)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (jdPre_pos h).le) (hL _).2
  exact sep_norm_sub_le (fun t ht => hasDerivAt_jdK_t d m hn h le_rfl ht.1) (hS _)

end QED.ThreeLoopE.SetEF3j
