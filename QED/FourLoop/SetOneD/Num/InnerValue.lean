/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerForm
public import QED.FourLoop.SetOneD.InnerValue
import QED.ThreeLoopE.SetEOneFix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral of a subtraction term over the electron lines in the dimension `d`

* `power_one`, `power_two`, `power_three`: the integral of a power of the sum of one, two or three
  lines and a parameter `u`;
* `Valued.markD`, `Valued.waveD`, `Valued.vertexD`, `Valued.insideD`: an inner loop with one photon
  with the parameter `u` contributes the factor `power d u` and one of the numbers `markOne d`,
  `waveOne d`, `waveOne d` and `insideOne d`;
* `term_valued`: the integral of the piece of a subtraction term.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (Valued LineDeriv expCurve expRest expRest_integral
  curve_smooth nine only allParams block_product merged massRate)

noncomputable section

variable {N p q : ℕ} {d : ℝ}

/-! ### Integrals over the squared external momentum -/

theorem second_continuous (W : Loop) : Continuous (W.second d) := by
  have h := (curve_smooth (massRate W.word W.photon W.line)
    (pairsCoeff d W.word W.table W.photon W.line)).continuous_iteratedDeriv 2 (by simp)
  exact (h.const_mul 8).const_mul _

theorem second_integral (W : Loop) (s : ℝ) :
    IntervalIntegrable (fun u => (s - u) * W.second d u) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (s - u) * W.second d u = 8 * W.part d s := by
  constructor
  · exact ((continuous_const.sub continuous_id).mul (second_continuous W)).intervalIntegrable 0 s
  · rw [Loop.part, loopPart, expRest_integral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Loop.second]
    ring

theorem loops_integral (L : List (ℝ × Loop)) (s : ℝ) :
    IntervalIntegrable (fun u => (s - u) * (L.map fun W => W.1 * W.2.second d u).sum) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (s - u) * (L.map fun W => W.1 * W.2.second d u).sum =
        8 * (L.map fun W => W.1 * W.2.part d s).sum := by
  induction L with
  | nil => simp
  | cons W L ih =>
    obtain ⟨i1, e1⟩ := second_integral (d := d) W.2 s
    obtain ⟨i2, e2⟩ := ih
    have e : (fun u => (s - u) * ((W :: L).map fun W => W.1 * W.2.second d u).sum) = fun u =>
        W.1 * ((s - u) * W.2.second d u) + (s - u) * (L.map fun W => W.1 * W.2.second d u).sum := by
      funext u
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [e]
    refine ⟨(i1.const_mul W.1).add i2, ?_⟩
    rw [intervalIntegral.integral_add (i1.const_mul W.1) i2, intervalIntegral.integral_const_mul,
      e1, e2]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- The piece of a table with two photons in the dimension `d`, at the parameters of the photons
and of the lines. -/
def piece (d : ℝ) (S : Data) (s : ℝ) (p : (ℝ × ℝ) × (Fin 6 → ℝ)) : ℝ :=
  (∫ u in (0 : ℝ)..s, (s - u) * (S.dens d (nine p √u)).re) / (8 * s)

/-- The piece of a table, integrated over the electron parameters. -/
def pieceInt (d : ℝ) (S : Data) (t : ℝ × ℝ) (s : ℝ) : ℝ := ∫ α in posT 6, piece d S s (t, α)

/-- **The piece of a subtraction term** is the sum of its weights times the loops without their
terms of order zero and one, divided by `s`. -/
theorem piece_term {S : Data} {k : ℕ} {T : Term} (h : TermForm d S k T)
    {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {s : ℝ} (hs : 0 < s) :
    piece d (only S k) s p = T.sum (fun W => W.part d s) p / s := by
  have e : ∫ u in (0 : ℝ)..s, (s - u) * ((only S k).dens d (nine p √u)).re =
      8 * T.sum (fun W => W.part d s) p := by
    rw [Term.sum, mul_left_comm, ← (loops_integral _ s).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    rw [h p hp √u (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le, Term.sum]
    ring
  rw [piece, e, mul_div_mul_left _ _ (by norm_num)]

/-- **The integral of the piece of a subtraction term.** -/
theorem term_valued {S : Data} {k : ℕ} {T : Term} (h : TermForm d S k T) {t : ℝ × ℝ}
    (ht : t ∈ quadrant) {s v : ℝ} (hs : 0 < s)
    (hv : Valued (fun α => ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum) v) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧
      pieceInt d (only S k) t s = Real.exp (-T.inside t.1 t.2) * v / s := by
  have e : ∀ α ∈ posT 6, Real.exp (-T.inside t.1 t.2) *
      ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum / s =
        piece d (only S k) s (t, α) :=
    fun α hα => (piece_term h (p := (t, α)) ⟨ht, hα⟩ hs).symm
  constructor
  · exact IntegrableOn.congr_fun ((hv.1.const_mul _).div_const s) e (measurableSet_posT 6)
  · rw [pieceInt, ← setIntegral_congr_fun (measurableSet_posT 6) e, integral_div,
      integral_const_mul, hv.2]

/-! ### Powers of sums of lines -/

theorem valued_congr {f g : (Fin N → ℝ) → ℝ} {v : ℝ} (h : Valued f v)
    (e : ∀ α ∈ posT N, g α = f α) : Valued g v :=
  ⟨h.1.congr_fun (fun α hα => (e α hα).symm) (measurableSet_posT N),
    (setIntegral_congr_fun (measurableSet_posT N) e).trans h.2⟩

theorem valued_const {f : (Fin N → ℝ) → ℝ} {v : ℝ} (h : Valued f v) (c : ℝ) :
    Valued (fun α => c * f α) (c * v) := ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

theorem merged_sum (k : Fin (q + 1)) (j : Fin q) (β : Fin (q + 1) → ℝ) :
    ∑ i, merged k j β i = ∑ i, β i := by
  simp only [merged, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succAbove _ k, add_comm]

variable {u r v : ℝ}

theorem power_one (hu : 0 < u) (hr : 1 < r) :
    Valued (fun x : Fin 1 → ℝ => (u + ∑ i, x i) ^ (-r)) (u ^ (1 - r) / (r - 1)) := by
  have hp : posT 1 = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 := by
    ext x
    simp [posT]
  have hm := volume_preserving_funUnique (Fin 1) ℝ
  obtain ⟨hi, he⟩ := ThreeLoopE.OneFix.integral_shift hr hu
  have e : (fun x : Fin 1 → ℝ => (u + ∑ i, x i) ^ (-r)) =
      (fun x => (u + x) ^ (-r)) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext x
    simp
  rw [Valued, e, hp]
  constructor
  · exact (hm.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hi
  · exact (hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) _ _).trans he

/-- One more line lowers the power by one. -/
theorem power_succ (hu : 0 < u) (hr : 1 < r) (j : Fin q)
    (h : Valued (fun x : Fin q → ℝ => (u + ∑ i, x i) ^ (-(r - 1))) v) :
    Valued (fun x : Fin (q + 1) → ℝ => (u + ∑ i, x i) ^ (-r)) (v / (r - 1)) := by
  have hr' : r - 1 ≠ 0 := by linarith
  have hS {β : Fin q → ℝ} (hβ : β ∈ posT q) : 0 < u + ∑ i, β i :=
    add_pos_of_pos_of_nonneg hu (Finset.sum_nonneg fun i _ => (hβ i).le)
  have hL : LineDeriv j (fun x : Fin q → ℝ => (u + ∑ i, x i) ^ (-(r - 1)))
      (fun x => -(r - 1) * (u + ∑ i, x i) ^ (-r)) := by
    refine ⟨fun β hβ => ?_, h.1, ?_⟩
    · have e (z : ℝ) : ∑ i, Function.update β j z i = ∑ i, β i - β j + z := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ j),
          ← Finset.sum_sdiff (Finset.subset_univ {j}), Finset.sum_singleton]
        ring
      simp only [e]
      have h1 : HasDerivAt (fun z => u + (∑ i, β i - β j + z)) 1 (β j) :=
        ((hasDerivAt_id' (β j)).const_add _).const_add _
      have h0 : u + (∑ i, β i - β j + β j) = u + ∑ i, β i := by ring
      refine (h1.rpow_const (p := -(r - 1)) (.inl (by rw [h0]; exact (hS hβ).ne'))).congr_deriv ?_
      rw [h0, one_mul]
      congr 2
      ring
    · refine (h.1.const_mul (r - 1)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem (measurableSet_posT q)] with β hβ
      have hj : 0 < β j := hβ j
      have h1 := hS hβ
      have h2 : β j ≤ u + ∑ i, β i := by
        have := Finset.single_le_sum (fun i _ => (hβ i).le) (Finset.mem_univ j)
        linarith
      have h3 : 0 < r - 1 := by linarith
      rw [Real.norm_eq_abs, neg_mul, mul_neg, abs_neg, abs_of_pos (by positivity),
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ h3.le
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      rw [mul_comm, ← Real.rpow_add_one h1.ne']
      congr 1
      ring
  have h2 := valued_const (hL.valued (Fin.last q)) (-(r - 1)⁻¹)
  refine (h2.congr fun β => ?_).value ?_
  · rw [merged_sum]
    field_simp
  · rw [h.2]
    field_simp

theorem power_two (hu : 0 < u) (hr : 2 < r) :
    Valued (fun x : Fin 2 → ℝ => (u + ∑ i, x i) ^ (-r)) (u ^ (2 - r) / ((r - 1) * (r - 2))) :=
  (power_succ hu (by linarith) 0 (power_one hu (by linarith))).value (by
    rw [div_div, show 1 - (r - 1) = 2 - r by ring, show r - 1 - 1 = r - 2 by ring,
      mul_comm (r - 2)])

theorem power_three (hu : 0 < u) (hr : 3 < r) : Valued (fun x : Fin 3 → ℝ =>
    (u + ∑ i, x i) ^ (-r)) (u ^ (3 - r) / ((r - 1) * (r - 2) * (r - 3))) :=
  (power_succ hu (by linarith) 0 (power_two hu (by linarith))).value (by
    rw [div_div, show 2 - (r - 1) = 3 - r by ring, show r - 1 - 1 = r - 2 by ring,
      show r - 1 - 2 = r - 3 by ring]
    congr 1
    ring)

/-! ### Inner loops with one photon -/

/-- The factor of an inner loop with one photon. -/
def power (d u : ℝ) : ℝ := u ^ (1 - d / 2)

/-- The number of a vertex, and of a self-energy in front of the derivative of a loop. -/
def waveOne (d : ℝ) : ℝ := 2 * (d - 2) / d

/-- The number of a self-energy in front of a loop with a mass insertion. -/
def markOne (d : ℝ) : ℝ := -(2 * d / (d - 2)) + waveOne d

/-- The number of an inner loop around a mass insertion. -/
def insideOne (d : ℝ) : ℝ := 2 * d / (d - 2)

theorem pull_power {x : ℝ} (hx : 0 < x) (r c : ℝ) : x ^ (-r) * (c / x) = c * x ^ (-(r + 1)) := by
  rw [neg_add, Real.rpow_add hx, Real.rpow_neg_one]
  ring

theorem wave_value (hd : 2 < d) (hu : 0 < u) :
    Valued (fun x : Fin 1 → ℝ => waveWeight d u (x 0)) (waveOne d * power d u) := by
  have h := valued_const (power_one hu (r := d / 2 + 1) (by linarith)) ((d - 2) * u)
  refine (valued_congr h fun x hx => ?_).value ?_
  · have h0 := hx 0
    rw [waveWeight, neg_div, pull_power (by positivity)]
    simp
  · rw [show 1 - (d / 2 + 1) = 1 - d / 2 - 1 by ring, Real.rpow_sub_one hu.ne', waveOne, power]
    have h1 : d ≠ 0 := by linarith
    rw [add_sub_cancel_right]
    field_simp

theorem mark_value (hd : 2 < d) (hu : 0 < u) :
    Valued (fun x : Fin 1 → ℝ => markWeight d u (x 0)) (markOne d * power d u) := by
  have h := (valued_const (power_one hu (r := d / 2) (by linarith)) (-d)).add (wave_value hd hu)
  refine (h.congr fun x => ?_).value ?_
  · rw [markWeight, neg_div]
    simp
  · rw [markOne, power]
    have h1 : d - 2 ≠ 0 := by linarith
    have h2 : d / 2 - 1 ≠ 0 := by linarith
    field_simp

theorem loop_value (hd : 2 < d) (hu : 0 < u) (c : ℝ) :
    Valued (fun x : Fin 2 → ℝ => (u + (x 0 + x 1)) ^ (-d / 2) * (c / (u + (x 0 + x 1))))
      (c * (4 / (d * (d - 2))) * power d u) := by
  have h := valued_const (power_two hu (r := d / 2 + 1) (by linarith)) c
  refine (valued_congr h fun x hx => ?_).value ?_
  · have h0 := hx 0
    have h1 := hx 1
    rw [neg_div, pull_power (by positivity), Fin.sum_univ_two]
  · rw [show 2 - (d / 2 + 1) = 1 - d / 2 by ring, power]
    have h1 : d - 2 ≠ 0 := by linarith
    have h2 : d ≠ 0 := by linarith
    rw [show (d / 2 + 1 - 1) * (d / 2 + 1 - 2) = d * (d - 2) / 4 by ring]
    field_simp

theorem vertex_value (hd : 2 < d) (hu : 0 < u) :
    Valued (fun x : Fin 2 → ℝ => vertexWeight d u (x 0 + x 1)) (waveOne d * power d u) :=
  (loop_value hd hu _).value (by
    have h1 : d - 2 ≠ 0 := by linarith
    have h2 : d ≠ 0 := by linarith
    rw [waveOne]
    field_simp
    ring)

theorem inside_value (hd : 2 < d) (hu : 0 < u) :
    Valued (fun x : Fin 2 → ℝ => insideWeight d u (x 0 + x 1)) (insideOne d * power d u) :=
  (loop_value hd hu _).value (by
    have h1 : d - 2 ≠ 0 := by linarith
    have h2 : d ≠ 0 := by linarith
    rw [insideOne]
    field_simp
    ring)

end

end QED.FourLoop.QuenchedLoop.Num.Inner

namespace QED.FourLoop.QuenchedLoop.Electron.Valued

open QED.FourLoop.QuenchedLoop.Num.Inner

noncomputable section

variable {N q : ℕ} {H : (Fin N → ℝ) → ℝ} {G : (Fin q → ℝ) → ℝ} {d v u : ℝ}

/-- The factor of a self-energy with the photon `u` and the line `a`, in front of a loop with a
mass insertion. -/
theorem markD (hG : Valued G v) (hd : 2 < d) (hu : 0 < u) (a : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => Num.Inner.markWeight d u (α a) * H α) (markOne d * power d u * v) :=
  (hG.block (mark_value hd hu) ![a] c hb).congr fun α => by rw [e]; rfl

/-- The factor of a self-energy with the photon `u` and the line `a`, in front of the derivative of
a loop. -/
theorem waveD (hG : Valued G v) (hd : 2 < d) (hu : 0 < u) (a : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => Num.Inner.waveWeight d u (α a) * H α) (waveOne d * power d u * v) :=
  (hG.block (wave_value hd hu) ![a] c hb).congr fun α => by rw [e]; rfl

/-- The factor of a vertex with the photon `u` and the lines `a` and `b`. -/
theorem vertexD (hG : Valued G v) (hd : 2 < d) (hu : 0 < u) (a b : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a, b] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => Num.Inner.vertexWeight d u (α a + α b) * H α) (waveOne d * power d u * v) :=
  (hG.block (vertex_value hd hu) ![a, b] c hb).congr fun α => by rw [e]; rfl

/-- The factor of an inner loop with the photon `u` around a mass insertion between the lines `a`
and `b`. -/
theorem insideD (hG : Valued G v) (hd : 2 < d) (hu : 0 < u) (a b : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a, b] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => insideWeight d u (α a + α b) * H α) (insideOne d * power d u * v) :=
  (hG.block (inside_value hd hu) ![a, b] c hb).congr fun α => by rw [e]; rfl

end

end QED.FourLoop.QuenchedLoop.Electron.Valued
end
