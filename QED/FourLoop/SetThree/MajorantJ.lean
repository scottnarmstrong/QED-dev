/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Majorant
public import QED.ThreeLoopE.SetEF3jDomPiece
public import QED.ThreeLoopE.SetEF3jSharpLow
public import QED.ThreeLoopE.SetEF3jSharpBlock
import all QED.ThreeLoopE.SetEF3jDomInt
import all QED.ThreeLoopE.SetEF3jDomPiece
import all QED.ThreeLoopE.SetEF3jSharpLow
import all QED.ThreeLoopE.SetEF3jSharpBlock
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of the blocks of f3j with small powers of the photon parameters

The photon parameters of f3j are `α₀, α₁, α₂`; each is the first entry of a block, and the shifts
act on the electron parameters only. `phMeas` is the measure with the density `jdTwo α₀ · jdTwo α₁
· jdTwo α₂`, `jdTwo x = x ^ (1 / 100) + x ^ (-1 / 100)`, which is larger than a constant times the
product of the `1 + |log αᵢ|`. The conditions on the exponents of the blocks are strict
inequalities between multiples of one third, so that a power `1 / 100` more or less leaves the
integrals finite. This file repeats the integrability statements for f3j with this measure:

* `ph_three_block`: the Tonelli bound for three blocks.
* `phI_jdBl_lt_top`: one block, with the small powers of its photon parameter.
* `phMaj_integrable`, `phP_dom`: one admissible monomial.
* `phLow_integrable`, `phLow_dom`: the reduced graph against a function of the contracted block.
* `phProd_integrable`: products of the majorants of the three blocks.
-/

public section

open MeasureTheory Set Function Filter Topology
open QED.Algebra.IBPCert (Poly)
open scoped ENNReal

namespace QED.FourLoop.SetThree

open QED.ThreeLoopE.SetESep QED.ThreeLoopE.SetEF3j

/-! ### The measure -/

/-- The small powers of the three photon parameters. -/
@[expose] noncomputable def phW (α : Fin 6 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jdTwo (α 2)) * ENNReal.ofReal (jdTwo (α 1)) * ENNReal.ofReal (jdTwo (α 0))

/-- The measure with the density `phW`. -/
@[expose] noncomputable def phMeas : Measure (Fin 6 → ℝ) := volume.withDensity phW

theorem measurable_jdTwo : Measurable jdTwo := by unfold jdTwo; fun_prop

theorem measurable_phW : Measurable phW := by
  have m (i : Fin 6) : Measurable fun α : Fin 6 → ℝ => ENNReal.ofReal (jdTwo (α i)) :=
    (measurable_jdTwo.comp (measurable_pi_apply i)).ennreal_ofReal
  exact ((m 2).mul (m 1)).mul (m 0)

instance : SFinite phMeas := by unfold phMeas; infer_instance

theorem ph_lintegral {F : (Fin 6 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ α in jdOrth, F α ∂phMeas = ∫⁻ α in jdOrth, phW α * F α := by
  rw [phMeas, restrict_withDensity measurableSet_jdOrth,
    lintegral_withDensity_eq_lintegral_mul _ measurable_phW hF]
  rfl

/-- The integral of a block density over the quadrant, with the small powers of its first entry. -/
@[expose] noncomputable def phI (f : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  jdI fun a b => ENNReal.ofReal (jdTwo a) * f a b

/-- **Tonelli for three blocks with triangular shifts**, for the measure `phMeas`. -/
theorem ph_three_block {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f))
    (hg : Measurable (uncurry g)) (hh : Measurable (uncurry h)) {τ₁ τ₂ : (Fin 6 → ℝ) → ℝ}
    (m₁ : Measurable τ₁) (m₂ : Measurable τ₂) (p₁ : ∀ x, 0 ≤ τ₁ x) (p₂ : ∀ x, 0 ≤ τ₂ x)
    (i₁ : ∀ x c, ∀ i ∈ ({3, 0, 4, 1} : Finset (Fin 6)), τ₁ (update x i c) = τ₁ x)
    (i₂ : ∀ x c, ∀ i ∈ ({3, 0} : Finset (Fin 6)), τ₂ (update x i c) = τ₂ x) :
    ∫⁻ x in jdOrth, f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * h (x 0) (x 3 + τ₂ x) ∂phMeas ≤
      phI f * phI g * phI h := by
  have q (i : Fin 6) : Measurable fun x : Fin 6 → ℝ => x i := measurable_pi_apply i
  have w : Measurable (uncurry fun a _ : ℝ => ENNReal.ofReal (jdTwo a)) :=
    (measurable_jdTwo.comp measurable_fst).ennreal_ofReal
  have M : Measurable fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * h (x 0) (x 3 + τ₂ x) :=
    ((hf.comp ((q 2).prodMk (q 5))).mul (hg.comp ((q 1).prodMk ((q 4).add m₁)))).mul
      (hh.comp ((q 0).prodMk ((q 3).add m₂)))
  rw [ph_lintegral M]
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (jd_three_block
    (f := fun a b => ENNReal.ofReal (jdTwo a) * f a b)
    (g := fun a b => ENNReal.ofReal (jdTwo a) * g a b)
    (h := fun a b => ENNReal.ofReal (jdTwo a) * h a b)
    (w.mul hf) (w.mul hg) (w.mul hh) m₁ m₂ p₁ p₂ i₁ i₂)
  simp only [phW]
  ring

/-! ### One block -/

theorem phI_add {f g : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    phI (fun a b => f a b + g a b) = phI f + phI g := by
  have w : Measurable (uncurry fun a _ : ℝ => ENNReal.ofReal (jdTwo a)) :=
    (measurable_jdTwo.comp measurable_fst).ennreal_ofReal
  unfold phI
  simp only [mul_add]
  exact jdI_add (f := fun a b => ENNReal.ofReal (jdTwo a) * f a b) (w.mul hf) _

/-- The small powers of the first entry change the exponents of the block. -/
theorem jdTwo_mul_jdBl (p q r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jdTwo a * jdBl p q r a b = jdBl (p + 1 / 100) q (r + 1 / 100) a b +
      jdBl (p + -(1 / 100)) q (r + -(1 / 100)) a b := by
  have hV := add_pos ha hb
  have hx := div_pos ha hV
  have e (s : ℝ) : a ^ s = (a + b) ^ s * (a / (a + b)) ^ s := by
    rw [← Real.mul_rpow hV.le hx.le, mul_div_cancel₀ _ hV.ne']
  simp only [jdBl, sepBlock, Real.rpow_add hV, Real.rpow_add hx]
  rw [jdTwo, e (1 / 100), e (-(1 / 100))]
  ring

/-- The small powers of the second entry change the exponents of the block. -/
theorem jdTwo_mul_jdBl_right (p q r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jdTwo b * jdBl p q r a b = jdBl (p + 1 / 100) (q + 1 / 100) r a b +
      jdBl (p + -(1 / 100)) (q + -(1 / 100)) r a b := by
  have hV := add_pos ha hb
  have hx := div_pos hb hV
  have e (s : ℝ) : b ^ s = (a + b) ^ s * (b / (a + b)) ^ s := by
    rw [← Real.mul_rpow hV.le hx.le, mul_div_cancel₀ _ hV.ne']
  simp only [jdBl, sepBlock, Real.rpow_add hV, Real.rpow_add hx]
  rw [jdTwo, e (1 / 100), e (-(1 / 100))]
  ring

/-- **The integral of a block with the small powers of its photon parameter.** -/
theorem phI_jdBl_lt_top {p q r : ℝ} (hp : -2 + 1 / 30 < p) (hr : -1 + 1 / 99 < r)
    (hq : 2 * p + 3 + 1 / 15 < q) : phI (fun a b => ENNReal.ofReal (jdBl p q r a b)) < ∞ := by
  have e : phI (fun a b => ENNReal.ofReal (jdBl p q r a b)) =
      jdI fun a b => ENNReal.ofReal (jdBl (p + 1 / 100) q (r + 1 / 100) a b) +
        ENNReal.ofReal (jdBl (p + -(1 / 100)) q (r + -(1 / 100)) a b) :=
    jdI_congr fun a ha b hb => by
      rw [← ENNReal.ofReal_mul (jdTwo_nonneg ha), jdTwo_mul_jdBl p q r ha hb,
        ENNReal.ofReal_add (jdBl_nonneg _ _ _ ha hb) (jdBl_nonneg _ _ _ ha hb)]
  rw [e, jdI_add (measurable_jdBl _ _ _)]
  exact ENNReal.add_lt_top.2 ⟨jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith),
    jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)⟩

/-- The same with the entries of the block exchanged. -/
theorem phI_jdBl_swap_lt_top {p q r : ℝ} (hp : -2 + 1 / 30 < p) (hr : -1 < r)
    (hq : 2 * p + 3 + 1 / 15 < q) : phI (fun a b => ENNReal.ofReal (jdBl p q r b a)) < ∞ := by
  have e : phI (fun a b => ENNReal.ofReal (jdBl p q r b a)) =
      jdI fun a b => ENNReal.ofReal (jdBl (p + 1 / 100) (q + 1 / 100) r b a) +
        ENNReal.ofReal (jdBl (p + -(1 / 100)) (q + -(1 / 100)) r b a) :=
    jdI_congr fun a ha b hb => by
      rw [← ENNReal.ofReal_mul (jdTwo_nonneg ha), jdTwo_mul_jdBl_right p q r hb ha,
        ENNReal.ofReal_add (jdBl_nonneg _ _ _ hb ha) (jdBl_nonneg _ _ _ hb ha)]
  have m : Measurable (uncurry fun a b : ℝ =>
      ENNReal.ofReal (jdBl (p + 1 / 100) (q + 1 / 100) r b a)) := by
    unfold jdBl jdTwo sepBlock uncurry; fun_prop
  rw [e, jdI_add m, jdI_swap (measurable_jdBl (p + 1 / 100) (q + 1 / 100) r),
    jdI_swap (measurable_jdBl (p + -(1 / 100)) (q + -(1 / 100)) r)]
  exact ENNReal.add_lt_top.2 ⟨jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith),
    jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)⟩

/-! ### Admissible monomials -/

/-- The constant of the separated bound. -/
@[expose] noncomputable def phSepI (m : JMon) (θ φ : ℝ) (lx ly : Bool) : ℝ≥0∞ :=
  phI (fun a b => ENNReal.ofReal (jdBl (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 a b)) *
    phI (fun a b => ENNReal.ofReal (jdBl (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 a b)) *
    phI (fun a b => ENNReal.ofReal (jdBl (-m.k + φ) (2 + m.c + φ) 0 a b))

theorem phSep_lintegral_le (m : JMon) (θ φ : ℝ) (lx ly : Bool) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : ∫⁻ α in jdOrth, ENNReal.ofReal (jdSep m θ φ lx ly s t α) ∂phMeas ≤
      ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (t ^ (m.n - φ)) * phSepI m θ φ lx ly := by
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have mW : Measurable (jdW s) := by unfold jdW; fun_prop
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (ph_three_block
    (measurable_jdBl (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2)
    (measurable_jdBl (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2)
    (measurable_jdBl (-m.k + φ) (2 + m.c + φ) 0)
    (τ₁ := fun α => max (s * jdDel α) 0)
    (τ₂ := fun α => max (t * (α 1 * jdB s α / jdW s α)) 0)
    ((mD.const_mul s).max measurable_const)
    (((((measurable_pi_apply 1).mul mB).div mW).const_mul t).max measurable_const)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) ?_ ?_) _)
  · rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_jdOrth fun α hα => ?_
    have h := mem_jdOrth.1 hα
    have b1 := jdBl_nonneg (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 (h 2) (h 5)
    have b2 := jdBl_nonneg (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 (h 1) (jdB_pos h hs.le)
    have w1 : max (s * jdDel α) 0 = s * jdDel α := max_eq_left (mul_nonneg hs.le (jdDel_pos h).le)
    have w2 : max (t * (α 1 * jdB s α / jdW s α)) 0 = t * (α 1 * jdB s α / jdW s α) :=
      max_eq_left (mul_nonneg ht.le (div_pos (mul_pos (h 1) (jdB_pos h hs.le))
        (jdW_pos h hs.le)).le)
    simp only [w1, w2]
    rw [jdSep, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (mul_nonneg b1 b2), ENNReal.ofReal_mul b1]
    rfl
  · intro x c i hi
    fin_cases hi <;> simp [jdDel, jV]
  · intro x c i hi
    fin_cases hi <;> simp [jdW, jdB, jdDel, jV]

theorem phSepI_lt_top {m : JMon} {si ti lx ly : Bool} {θ φ : ℕ}
    (h : jdCk m si ti lx ly θ φ = true) : phSepI m (θ / 3) (φ / 3) lx ly < ∞ := by
  simp only [jdCk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := h
  have r1 : (3 * m.i + θ + 1 : ℝ) ≤ 3 := by exact_mod_cast h1
  have r2 : (3 * m.j - θ + φ + 1 : ℝ) ≤ 6 := by exact_mod_cast h2
  have r3 : (3 * m.k - φ + 1 : ℝ) ≤ 6 := by exact_mod_cast h3
  have r4 : (1 : ℝ) ≤ 3 * m.c - 3 + 6 * m.k - φ := by exact_mod_cast h4
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (phI_jdBl_lt_top ?_ ?_ ?_)
  · cases lx
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h5
      have r5 : (1 : ℝ) ≤ 3 * m.a' + 3 - θ := by exact_mod_cast h5.1
      have r6 : (-3 : ℝ) ≤ m.i := by exact_mod_cast h5.2
      have r7 : (0 : ℝ) ≤ θ := Nat.cast_nonneg θ
      simp only [jdEnd, Bool.false_eq_true, ite_false]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true, decide_eq_true_eq] at h5
      have r5 : (1 : ℝ) ≤ 3 * m.a + 6 * m.i + θ := by exact_mod_cast h5
      simp only [jdEnd, ite_true]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
  · cases ly
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h6
      have r5 : (1 : ℝ) ≤ 3 * m.b' + 3 - φ := by exact_mod_cast h6.1.1
      have r6 : (-3 : ℝ) ≤ m.j := by exact_mod_cast h6.1.2
      have r7 : (θ : ℝ) ≤ 9 := by exact_mod_cast h6.2
      have r8 : (0 : ℝ) ≤ φ := Nat.cast_nonneg φ
      simp only [jdEnd, Bool.false_eq_true, ite_false]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true, decide_eq_true_eq] at h6
      have r5 : (1 : ℝ) ≤ 3 * m.b - 3 + 6 * m.j - θ + φ := by exact_mod_cast h6
      simp only [jdEnd, ite_true]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
  · linarith
  · norm_num
  · linarith

/-- **The majorant of an admissible monomial is integrable.** -/
theorem phMaj_integrable {m : JMon} {si ti : Bool} (h : jdOk si ti m = true) :
    IntegrableOn (fun α => ∫ p in sepSquare, jdMaj m (jdSel si p.1) (jdSel ti p.2) α) jdOrth
      phMeas := by
  have hm := measurable_jdMaj m
  have hsel : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => (x.1, jdSel si x.2.1, jdSel ti x.2.2) :=
    measurable_fst.prodMk (((measurable_jdSel si).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_jdSel ti).comp (measurable_snd.comp measurable_snd)))
  refine sep_integrable_unitSquare (R := fun p α => jdMaj m (jdSel si p.1) (jdSel ti p.2) α)
    measurableSet_jdOrth (hm.comp hsel) (fun p hp α hα => jdMaj_nonneg m (mem_jdOrth.1 hα)
      (jdSel_pos hp.1.1).le (jdSel_pos hp.2.1).le) ?_
  have ck (lx ly : Bool) : ∃ θ φ : ℕ, jdCk m si ti lx ly θ φ = true := by
    simp only [jdOk, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨θ, -, φ, -, e⟩ := h lx (by cases lx <;> simp) ly (by cases ly <;> simp)
    exact ⟨θ, φ, e⟩
  choose θ φ hck using ck
  have bd (lx ly : Bool) := jdMaj_le_sep m (θ := θ lx ly / 3) (φ := φ lx ly / 3)
    (by positivity) (by positivity) lx ly
  choose C hC hb using bd
  let G (lx ly : Bool) (p : ℝ × ℝ) (α : Fin 6 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (C lx ly) *
    ENNReal.ofReal (jdSep m (θ lx ly / 3) (φ lx ly / 3) lx ly (jdSel si p.1) (jdSel ti p.2) α)
  let H (lx ly : Bool) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (C lx ly) *
    (ENNReal.ofReal (jdSel si p.1 ^ (-(θ lx ly / 3 : ℝ))) *
      ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ lx ly / 3 : ℝ)) *
        phSepI m (θ lx ly / 3) (φ lx ly / 3) lx ly)
  have mG (lx ly : Bool) (p : ℝ × ℝ) : Measurable (G lx ly p) :=
    (measurable_jdSep _ _ _ _ _ _ _).ennreal_ofReal.const_mul _
  have mE (i : Bool) (e : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (jdSel i x ^ e) :=
    ((measurable_jdSel i).pow_const e).ennreal_ofReal
  have mH (lx ly : Bool) : Measurable (H lx ly) :=
    ((((mE _ _).comp measurable_fst).mul ((mE _ _).comp measurable_snd)).mul_const _).const_mul _
  have step : ∀ p ∈ sepSquare,
      ∫⁻ α in jdOrth, ENNReal.ofReal (jdMaj m (jdSel si p.1) (jdSel ti p.2) α) ∂phMeas ≤
        ∑ l : Bool × Bool, H l.1 l.2 p := by
    intro p hp
    have ps := jdSel_pos (i := si) hp.1.1
    have pt := jdSel_pos (i := ti) hp.2.1
    calc _ ≤ ∫⁻ α in jdOrth, ∑ l : Bool × Bool, G l.1 l.2 p α ∂phMeas := by
          refine setLIntegral_mono' measurableSet_jdOrth fun α hα => ?_
          have hα' := mem_jdOrth.1 hα
          obtain ⟨lx, hx⟩ : ∃ lx : Bool, if lx then α 5 / jV α ≤ 1 / 2 else 1 / 2 ≤ α 5 / jV α := by
            rcases le_total (α 5 / jV α) (1 / 2) with r | r
            · exact ⟨true, by simpa using r⟩
            · exact ⟨false, by simpa using r⟩
          obtain ⟨ly, hy⟩ : ∃ ly : Bool, if ly then
              jdB (jdSel si p.1) α / jdW (jdSel si p.1) α ≤ 1 / 2 else
              1 / 2 ≤ jdB (jdSel si p.1) α / jdW (jdSel si p.1) α := by
            rcases le_total (jdB (jdSel si p.1) α / jdW (jdSel si p.1) α) (1 / 2) with r | r
            · exact ⟨true, by simpa using r⟩
            · exact ⟨false, by simpa using r⟩
          refine le_trans ?_ (Finset.single_le_sum (f := fun l : Bool × Bool => G l.1 l.2 p α)
            (fun _ _ => zero_le) (Finset.mem_univ (lx, ly)))
          exact (ENNReal.ofReal_le_ofReal (hb lx ly α _ _ hα' ps pt hx hy)).trans_eq
            (ENNReal.ofReal_mul (hC lx ly).le)
      _ = ∑ l : Bool × Bool, ∫⁻ α in jdOrth, G l.1 l.2 p α ∂phMeas :=
          lintegral_finsetSum _ fun l _ => mG l.1 l.2 p
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
          rw [lintegral_const_mul _ (measurable_jdSep _ _ _ _ _ _ _).ennreal_ofReal]
          exact mul_le_mul_right (phSep_lintegral_le m _ _ l.1 l.2 ps pt) _
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) step) ?_
  rw [lintegral_finsetSum _ fun l _ => mH l.1 l.2]
  refine ENNReal.sum_lt_top.2 fun l _ => ?_
  have me : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (jdSel si p.1 ^ (-(θ l.1 l.2 / 3 : ℝ))) *
        ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ l.1 l.2 / 3 : ℝ)) :=
    ((mE _ _).comp measurable_fst).mul ((mE _ _).comp measurable_snd)
  rw [lintegral_const_mul _ (me.mul_const _), lintegral_mul_const _ me]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (square_lintegral (hck _ _)) (phSepI_lt_top (hck _ _)))

/-- **Domination of one admissible monomial**, uniformly in the dimension. -/
theorem phP_dom {m : JMon} {si ti : Bool} (hm : jdOk si ti m = true) :
    ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth phMeas ∧
      ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth, jdP d m si ti α ≤ g α := by
  refine ⟨_, phMaj_integrable hm, fun d hd α hα => ?_⟩
  have h := mem_jdOrth.1 hα
  rw [jdP, ← integral_const_mul]
  refine setIntegral_mono_on ((jdK_integrable d m h si ti).const_mul _)
    (sel_integrable (f := fun p => jdMaj m p.1 p.2 α) si ti fun _ h1 h2 =>
      continuousAt_jdMaj m h h1 h2) (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
  exact norm_jdK_le hd m h (jdSel_pos hp.1.1).le (jdSel_pos hp.2.1).le

/-! ### The reduced graph -/

/-- **The majorant of the reduced graph is integrable against every integrable function of the
contracted block.** -/
theorem phLow_integrable {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f))
    (h0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (hi : phI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    {m : JMon} {ti : Bool} (h : jsOk ti m = true) :
    IntegrableOn (fun α => ∫ p in sepSquare,
      f (α 2) (α 5) * jdMaj m 0 (jdSel ti p.2) (jsFr α)) jdOrth phMeas := by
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
  let I (ly : Bool) : ℝ≥0∞ := phI (fun a b => ENNReal.ofReal (f a b)) *
    phI (fun a b => ENNReal.ofReal (g ly a b)) * phI (fun a b => ENNReal.ofReal (k ly a b))
  have hG (ly : Bool) {t : ℝ} (ht : 0 < t) : ∫⁻ α in jdOrth, G ly t α ∂phMeas ≤ I ly := by
    refine le_trans (le_of_eq ?_) (ph_three_block (f := fun a b => ENNReal.ofReal (f a b))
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
      (phI_jdBl_lt_top (by linarith) (by norm_num) (by linarith))
    cases ly
    · simp only [Bool.false_eq_true, ite_false] at r5
      obtain ⟨r5, r6⟩ := r5
      simp only [g, jdEnd, Bool.false_eq_true, ite_false]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true] at r5
      simp only [g, jdEnd, ite_true]
      exact phI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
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
      ENNReal.ofReal (f (α 2) (α 5) * jdMaj m 0 (jdSel ti p.2) (jsFr α)) ∂phMeas ≤
        ∑ ly : Bool, H ly p.2 := by
    intro p hp
    have pt := jdSel_pos (i := ti) hp.2.1
    calc _ ≤ ∫⁻ α in jdOrth, ∑ ly : Bool, ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ ly / 3 : ℝ)) *
            ENNReal.ofReal (c ly) * G ly (jdSel ti p.2) α ∂phMeas := by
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
            ENNReal.ofReal (c ly) * G ly (jdSel ti p.2) α ∂phMeas :=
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

/-- **Domination of the reduced graph against a function of the contracted block**, uniformly in
the dimension. -/
theorem phLow_dom {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f))
    (h0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (hi : phI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    {m : JMon} {ti : Bool} (hm : jsOk ti m = true) :
    ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth phMeas ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth,
      f (α 2) (α 5) * jsLowP d m ti (jsFr α) ≤ g α := by
  refine ⟨_, phLow_integrable hf h0 hi hm, fun d hd α hα => ?_⟩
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

/-! ### The products of three blocks -/

private theorem phI_add_lt {f g : ℝ → ℝ → ℝ} (mf : Measurable (uncurry f))
    (f0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (g0 : ∀ a b, 0 < a → 0 < b → 0 ≤ g a b)
    (hf : phI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    (hg : phI (fun a b => ENNReal.ofReal (g a b)) < ∞) :
    phI (fun a b => ENNReal.ofReal (f a b + g a b)) < ∞ := by
  have e : phI (fun a b => ENNReal.ofReal (f a b + g a b)) =
      phI fun a b => ENNReal.ofReal (f a b) + ENNReal.ofReal (g a b) :=
    jdI_congr fun a ha b hb => by
      beta_reduce; rw [ENNReal.ofReal_add (f0 a b ha hb) (g0 a b ha hb)]
  rw [e, phI_add (f := fun a b => ENNReal.ofReal (f a b)) mf.ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨hf, hg⟩

theorem phI_jsB : phI (fun a b => ENNReal.ofReal (jsB a b)) < ∞ := by
  have p (p q r : ℝ) : ∀ a b : ℝ, 0 < a → 0 < b → 0 ≤ jdBl p q r a b := fun a b ha hb =>
    jdBl_nonneg p q r ha hb
  have h3 : phI (fun a b => ENNReal.ofReal (jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) a b)) < ∞ :=
    phI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num)
  refine phI_add_lt (((measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _)).add
    (measurable_jdBl' _ _ _)) (fun a b ha hb => add_nonneg (add_nonneg (p _ _ _ a b ha hb)
      (p _ _ _ a b ha hb)) (p _ _ _ a b ha hb)) (fun a b ha hb => p _ _ _ b a hb ha) ?_
    (phI_jdBl_swap_lt_top (by norm_num) (by norm_num) (by norm_num))
  refine phI_add_lt ((measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _))
    (fun a b ha hb => add_nonneg (p _ _ _ a b ha hb) (p _ _ _ a b ha hb)) (p _ _ _) ?_ h3
  exact phI_add_lt (measurable_jdBl' _ _ _) (p _ _ _) (p _ _ _)
    (phI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))
    (phI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))

theorem phI_jsH : phI (fun a b => ENNReal.ofReal (jsH a b)) < ∞ :=
  phI_add_lt (measurable_jdBl' _ _ _) (fun _ _ => jdBl_nonneg _ _ _)
    (fun _ _ => jdBl_nonneg _ _ _) (phI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))
    (phI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))

/-- **A product of functions of the three blocks is integrable**, with the line `4` shifted or
not. -/
theorem phProd_integrable {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun α : Fin 6 → ℝ => jsB (α 2) (α 5) * jsB (α 1) (jdB s α) * jsH (α 0) (α 3))
      jdOrth phMeas := by
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have q (i : Fin 6) : Measurable fun α : Fin 6 → ℝ => α i := measurable_pi_apply i
  have m1 : Measurable fun α : Fin 6 → ℝ => jsB (α 2) (α 5) :=
    measurable_jsB.comp (f := fun α : Fin 6 → ℝ => (α 2, α 5)) ((q 2).prodMk (q 5))
  have m2 : Measurable fun α : Fin 6 → ℝ => jsB (α 1) (jdB s α) :=
    measurable_jsB.comp (f := fun α : Fin 6 → ℝ => (α 1, jdB s α)) ((q 1).prodMk mB)
  have m3 : Measurable fun α : Fin 6 → ℝ => jsH (α 0) (α 3) :=
    measurable_jsH.comp (f := fun α : Fin 6 → ℝ => (α 0, α 3)) ((q 0).prodMk (q 3))
  refine ⟨((m1.mul m2).mul m3).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.mul_lt_top phI_jsB phI_jsB) phI_jsH)
  refine le_trans (le_of_eq ?_) (ph_three_block (f := fun a b => ENNReal.ofReal (jsB a b))
    (g := fun a b => ENNReal.ofReal (jsB a b)) (h := fun a b => ENNReal.ofReal (jsH a b))
    measurable_jsB.ennreal_ofReal measurable_jsB.ennreal_ofReal measurable_jsH.ennreal_ofReal
    (τ₁ := fun α => max (s * jdDel α) 0) (τ₂ := fun _ => 0)
    ((mD.const_mul s).max measurable_const) measurable_const
    (fun _ => le_max_right _ _) (fun _ => le_rfl) ?_ fun _ _ _ _ => rfl)
  · refine setLIntegral_congr_fun measurableSet_jdOrth fun α hα => ?_
    have h := mem_jdOrth.1 hα
    have b1 := jsB_nonneg (h 2) (h 5)
    have b2 := jsB_nonneg (h 1) (jdB_pos h hs)
    have w : max (s * jdDel α) 0 = s * jdDel α := max_eq_left (mul_nonneg hs (jdDel_pos h).le)
    beta_reduce
    rw [Real.enorm_of_nonneg (mul_nonneg (mul_nonneg b1 b2) (jsH_nonneg (h 0) (h 3))),
      ENNReal.ofReal_mul (mul_nonneg b1 b2), ENNReal.ofReal_mul b1, w, add_zero, jdB]
  · intro x c i hi
    fin_cases hi <;> simp [jdDel, jV]

end QED.FourLoop.SetThree
