/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Target
public import QED.FourLoop.SetThree.Num.FarLabels

/-!
# The vacuum integrals for a large photon mass

Two masters of the start row for `T → ∞`, `V` and `L`, do not tend to zero separately. The sector 2
of `far` has an electron as a factor, and the vacuum integral `I(a,b,c)` of the massive photon and
two electrons. `vacuum_relation` expresses `I(2,2,1)` by `I(1,2,2)`, which tends to zero, and by
products of tadpoles. The products give `L`, whose derivative is the product of three tadpoles
(`hasDerivAt_logM`), so that `L / T` tends to zero.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-- The momentum 1 is changed by the momentum 1. -/
def move11 : far.Mov := ⟨⟨2, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, 1),
  (2, -1), (3, 1)], 0, 0, -1⟩]⟩, by decide +kernel⟩

/-- The momentum 1 is changed by the momentum 2. -/
def move12 : far.Mov := ⟨⟨2, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(1, -1), (2, -1), (3, 1)], 0, 0, 1⟩, ⟨[], 0,
  0, 0⟩, ⟨[(1, -1), (2, 1), (3, 1)], 0, -2, 1⟩]⟩, by decide +kernel⟩

/-- The momentum 2 is changed by the momentum 1. -/
def move21 : far.Mov := ⟨⟨2, 2, 1, [⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, -1), (2, -1), (3, 1)], 0,
  0, 1⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, -1⟩]⟩, by decide +kernel⟩

/-- The momentum 2 is changed by the momentum 2. -/
def move22 : far.Mov := ⟨⟨2, 2, 2, [⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(2, 2)], 0, -2, 0⟩, ⟨[(1, -1),
  (2, 1), (3, 1)], 0, -2, 1⟩]⟩, by decide +kernel⟩

/-- The labels of the relation. -/
def vacuumTree : T := .nd 137438987881 (.nd 137438983801 (.nd 137438980473 (.nd 137438979977 (.nd
  137438979961 (.lf 137438979961 0 0) (.lf 137438979977 0 0)) (.nd 137438980217 (.lf 137438980217
  0 0) (.nd 137438980233 (.lf 137438980233 0 0) (.lf 137438980473 0 0)))) (.nd 137438980505 (.nd
  137438980489 (.lf 137438980489 0 0) (.lf 137438980505 0 0)) (.nd 137438980729 (.lf 137438980729
  0 0) (.nd 137438980745 (.lf 137438980745 0 0) (.lf 137438983801 0 0))))) (.nd 137438984297 (.nd
  137438984041 (.nd 137438983817 (.lf 137438983817 0 0) (.lf 137438984041 0 0)) (.nd 137438984057
  (.lf 137438984057 0 0) (.nd 137438984073 (.lf 137438984073 0 0) (.lf 137438984297 0 0)))) (.nd
  137438984329 (.nd 137438984313 (.lf 137438984313 0 0) (.lf 137438984329 0 0)) (.nd 137438984569
  (.lf 137438984569 0 0) (.nd 137438987641 (.lf 137438987641 0 0) (.lf 137438987881 0 0)))))) (.nd
  137438991977 (.nd 137438988153 (.nd 137438987913 (.nd 137438987897 (.lf 137438987897 0 0) (.lf
  137438987913 0 0)) (.nd 137438988121 (.lf 137438988121 0 0) (.nd 137438988137 (.lf 137438988137
  0 0) (.lf 137438988153 0 0)))) (.nd 137438988393 (.nd 137438988169 (.lf 137438988169 0 0) (.lf
  137438988393 0 0)) (.nd 137438988409 (.lf 137438988409 0 0) (.nd 137438991737 (.lf 137438991737
  0 0) (.lf 137438991977 0 0))))) (.nd 137438992489 (.nd 137438992217 (.nd 137438991993 (.lf
  137438991993 0 0) (.lf 137438992217 0 0)) (.nd 137438992233 (.lf 137438992233 0 0) (.nd
  137438992249 (.lf 137438992249 0 0) (.lf 137438992489 0 0)))) (.nd 137438996313 (.nd
  137438992745 (.lf 137438992745 0 0) (.nd 137438996073 (.lf 137438996073 0 0) (.lf 137438996313 0
  0))) (.nd 137438996329 (.lf 137438996329 0 0) (.nd 137438996569 (.lf 137438996569 0 0) (.lf
  137438996585 0 0))))))

/-- The multiples of the relations by integration by parts. -/
def vacuumSteps : List (Stp far) := [.mov move11 [(137438980489, ⟨6, 1, 3, 133136⟩),
  (137438980473, ⟨7, 2, 2, 135270472⟩), (137438979961, ⟨6, 3, 1, 68382⟩), (137438984313, ⟨7, 3, 3,
  4647999055443011646⟩), (137438984041, ⟨7, 4, 2, 45266979816744255⟩), (137438983801, ⟨6, 3, 1,
  197922⟩), (137438988153, ⟨6, 3, 3, 9150187784242722⟩), (137438988137, ⟨7, 3, 3,
  4647997413684156994⟩), (137438987897, ⟨6, 3, 2, 34905066270⟩)], .mov move12 [(137438984057, ⟨7,
  3, 2, 2216337878076⟩), (137438988137, ⟨8, 3, 3, 2370442695820373419140⟩), (137438988153, ⟨7, 3,
  3, 4647998506761983044⟩), (137438984041, ⟨8, 4, 2, 11558634132162516094⟩), (137438992489, ⟨6, 1,
  3, 133136⟩), (137438992233, ⟨7, 2, 3, 2216338395208⟩)], .mov move21 [(137438984057, ⟨8, 4, 2,
  11558634132162516094⟩), (137438987897, ⟨7, 3, 2, 2216339181126⟩), (137438983801, ⟨7, 3, 1,
  535612⟩), (137438988153, ⟨8, 3, 3, 2370442695820372373634⟩)], .mov move22 [(137438980217, ⟨6, 3,
  2, 34905066270⟩), (137438979961, ⟨6, 3, 1, 197922⟩), (137438988137, ⟨7, 3, 3,
  4648000148520577086⟩), (137438987897, ⟨7, 3, 2, 2216338920516⟩), (137438984041, ⟨7, 4, 2,
  27357996851403585⟩), (137438992489, ⟨6, 1, 3, 133168⟩), (137438992233, ⟨7, 2, 3,
  2216338403384⟩), (137438983801, ⟨6, 3, 1, 68382⟩)]]

/-- The relation. -/
def vacuumRel : List (ℕ × List (ℕ × ℕ × ℤ)) := [(137438988409, [(0, 2, -96), (0, 3, 64), (1, 2,
  56), (1, 3, -32), (2, 2, -8), (2, 3, 4)]), (137438984329, [(0, 2, -32), (0, 3, 64), (1, 2, 8),
  (1, 3, -32), (2, 3, 4)]), (137438988169, [(0, 2, -32), (0, 3, 32), (1, 2, 8), (1, 3, -8)]),
  (137438980505, [(0, 3, 64)]), (137438992745, [(0, 2, -64)])]

theorem vacuum_ok : checkT 64 8 1 vacuumTree (2 * 16 ^ 9) [] [] vacuumRel vacuumSteps = true := by
  decide +kernel

/-! ### The tadpoles -/

/-- The value of a label of `far` as another label of `far`. -/
theorem value_far_far {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok far = true) (hf : r.fits far κ κ' = true)
    (hk : κ / 16 ^ 9 = r.k ∧ r.k < 11 ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 11) :
    far.value d t κ = far.value d t κ' :=
  Perm.value_eq hr h0 ht.le (far_fine hd ht hk.2.1) (far_fine hd ht hk.2.2.2) hk.1 hk.2.2.1 hf

/-- The two electrons are exchanged. -/
theorem value_swap (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    far.value d t 137438988169 = far.value d t 137438984329 :=
  value_far_far (r := ⟨2, 2, [(0, 0), (1, 1), (2, 3), (3, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
    -1, -1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, -1]], (1, 1), ([[1,
    0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1,
    0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A product of tadpoles in the sector 2. -/
theorem value_tad (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    far.value d t 137438980505 = far.value d t 2457 :=
  value_far_far (r := ⟨2, 0, [(0, 0), (1, 1), (2, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
    [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1,
    0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A product of tadpoles without the massive photon. -/
theorem value_tadOne (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    far.value d t 137438992745 = far.value d t 68719479193 :=
  value_far_far (r := ⟨2, 1, [(0, 0), (2, 1), (3, 2)], [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 1, 0],
    [0, 0, 0, 1]], [[1, 0, 0], [0, -1, 1], [0, 1, 0]], (-1, 1), ([[-1, 0, 0], [0,
    1, -1], [0, -1, 0]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The product of three tadpoles, one of them with the massive photon. -/
noncomputable def tad (d t : ℝ) : ℂ := far.value d t 2457

/-- The product of three tadpoles of the electron. It does not depend on `t`. -/
noncomputable def tadOne (d t : ℝ) : ℂ := far.value d t 68719479193

/-- **The relation between the vacuum integrals.** -/
theorem vacuum_relation (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    (d - 4) * (t * (d - 4) - 2 * (d - 4) - 2) * far.value d t 137438988409 +
      (d - 4) * (t * (d - 4) - 2 * t + 4) * far.value d t 137438984329 +
        16 * (t * tad d t - tadOne d t) = 0 := by
  have h := checkT_sound (far_good hd h0 ht) vacuum_ok
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  simp only [vacuumRel, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evL, mul_zero,
    value_swap hd h0 ht, value_tad hd h0 ht, value_tadOne hd h0 ht] at h
  refine (mul_eq_zero.1 ?_).resolve_left
    (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 ht'))
  rw [tad, tadOne]
  push_cast at h
  linear_combination -h

/-- The change of the momentum of the massive photon by itself. -/
def tadMove : far.Mov := ⟨⟨0, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- The labels of the relation for the tadpole. -/
def tadTree : T := .nd 2457 (.lf 2457 0 0) (.lf 2473 0 0)

theorem tad_ok : checkT 64 8 1 tadTree 0 [] []
    [(2457, [(1, 0, 1), (0, 0, -6)]), (2473, [(0, 1, 6)])]
      [.mov tadMove [(2457, ⟨2, 1, 1, 1⟩)]] = true := by
  decide +kernel

theorem hasDerivAt_tad (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * tad d t) ((d - 4) / 2 * tad d t) t := by
  have h1 := farOk0.famsOn.fams.hasDerivAt_value (κ := 2457) (i := 1) (by decide +kernel)
    (by decide +kernel) hd h0 ht
  have h2 : ((dgt 2457 1 : ℤ) - 6 : ℤ) = 3 := by decide +kernel
  rw [h2, show 2457 + 16 ^ 1 = 2473 from rfl] at h1
  have h3 := checkT_sound (far_good hd h0 ht) tad_ok
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evL,
    mul_zero] at h3
  have h4 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  refine (h4.mul h1).congr_deriv ?_
  rw [tad]
  push_cast at h3 ⊢
  linear_combination (1 / 2) * h3

/-- The lines of the sector 0 of `far`. -/
def tadSec : Sec := ⟨3, 0, [⟨1, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 1, 0], [0, 0, 1, 0]⟩]⟩

/-- The lines of the sector 1 of `far`. -/
def tadSecOne : Sec := ⟨3, 0, [⟨1, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩,
  ⟨1, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [0, 0, 1, 0], [0, 0, 1, 0]⟩]⟩

/-- At `t = 1` the photon has the mass of the electron. -/
theorem tad_one (d s : ℝ) : tad d 1 = tadOne d s := by
  let f (S : Sec) (h : S.N + S.M = 3) (r : ℝ) : QED.DimReg.GaussForm 3 3 :=
    ⟨fun i => (S.form 3 r).B (Fin.cast h.symm i), fun i => (S.form 3 r).m (Fin.cast h.symm i)⟩
  have h1 : f tadSec rfl 1 = f tadSecOne rfl s := by
    simp only [f]
    congr 1
    · funext h
      fin_cases h <;> rfl
    · funext h
      fin_cases h <;> simp [Sec.form, Sec.var, tadSec, tadSecOne]
  have h2 : idx 3 2457 = idx 3 68719479193 := by decide +kernel
  have h3 : far.sq 1 = far.sq s := by rw [far_sq, far_sq]
  have h4 : tad d 1 = (f tadSec rfl 1).val (Fin.castAddEmb 0) d (far.sq 1) (idx 3 2457) := rfl
  have h5 : tadOne d s =
    (f tadSecOne rfl s).val (Fin.castAddEmb 0) d (far.sq s) (idx 3 68719479193) := rfl
  rw [h4, h5, h1, h2, h3]

/-- The master `L`. For `d → 4` it is a logarithm of `t`. -/
noncomputable def logM (d t : ℝ) : ℂ := 2 / (d - 4) * (t * tad d t - tadOne d t)

theorem ne_four (hd : Irr d) : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 fun h => hd 4 (by simpa using h)

theorem hasDerivAt_logM (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    HasDerivAt (logM d) (tad d t) t := by
  have h1 := ((hasDerivAt_tad hd h0 ht).sub_const (tad d 1)).const_mul (2 / ((d : ℂ) - 4))
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · have := ne_four hd
    field_simp
  · simp only [logM, tad_one d s]

theorem logM_one (_ : Irr d) (_ : 0 < d) : logM d 1 = 0 := by
  rw [logM, tad_one d 1]
  simp

theorem tame_tad : Tame tad := farOk0.famsOn.tame (r := 2) (κ := 2457) (by decide +kernel)

/-- `L / t` tends to zero. -/
theorem fades_logM : Fades fun d t => (t : ℂ)⁻¹ * logM d t :=
  tame_tad.fades_div (fun _ => logM_one) fun _ _ => hasDerivAt_logM

theorem tame_vac : Tame fun d t => far.value d t 137438988409 :=
  farOk2.famsOn.tame (r := 1) (κ := 137438988409) (by decide +kernel)

/-- **The two masters together**, with their coefficients in the start row for `T → ∞`. -/
theorem fades_vacuum : Fades fun d t =>
    ((1 / 1232 - t / 4928 : ℝ) : ℂ) * (-2 * far.value d t 137438984329) +
      (((-1 / 231 - t / 616) / t : ℝ) : ℂ) * logM d t := by
  have h1 := tame_vac.fades.mul_cont (C := 1) (c := fun d t =>
    (((4 - t) / 2464 * ((t * (d - 4) - 2 * (d - 4) - 2) / (t * (d - 4) - 2 * t + 4)) : ℝ) : ℂ)) ?_
  · have h2 := fades_logM.mul_cont (C := 1) (c := fun d t =>
      ((t * ((4 - t) / 2464 * (8 / (t * (d - 4) - 2 * t + 4)) + (-1 / 231 - t / 616) / t) : ℝ) :
        ℂ)) ?_
    · refine (h1.add h2).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 100] with t ht
      have ht0 : 0 < t := by linarith
      have h3 : ContinuousAt (fun d : ℝ => t * (d - 4) - 2 * t + 4) 4 := by fun_prop
      filter_upwards [eventually_irr_pos, Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (h3.eventually_ne (y := 0) (by norm_num; linarith))] with d hd h4
      have h5 := vacuum_relation hd.1 hd.2 ht0
      have h6 := ne_four hd.1
      have h7 : (t : ℂ) * (d - 4) - 2 * t + 4 ≠ 0 := by exact_mod_cast h4
      have h8 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      have h9 : (d - 4 : ℂ) * logM d t = 2 * (t * tad d t - tadOne d t) := by
        rw [logM]
        field_simp
      have h10 : (t * (d - 4) - 2 * t + 4 : ℂ) * far.value d t 137438984329 =
          -((t * (d - 4) - 2 * (d - 4) - 2) * far.value d t 137438988409 + 8 * logM d t) := by
        refine mul_left_cancel₀ h6 ?_
        linear_combination h5 + 8 * h9
      have h11 : far.value d t 137438984329 = -((t * (d - 4) - 2 * (d - 4) - 2) *
          far.value d t 137438988409 + 8 * logM d t) / (t * (d - 4) - 2 * t + 4) := by
        rw [eq_div_iff h7, mul_comm, h10]
      rw [h11]
      push_cast
      generalize logM d t = l
      field_simp
      ring
    · filter_upwards [Filter.eventually_ge_atTop 100] with t ht
      have h4 : t * ((4 : ℝ) - 4) - 2 * t + 4 ≠ 0 := by norm_num; linarith
      refine ⟨?_, ?_⟩
      · refine Complex.continuous_ofReal.continuousAt.comp ?_
        have h5 : ContinuousAt (fun d : ℝ => 8 / (t * (d - 4) - 2 * t + 4)) 4 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) h4
        fun_prop
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have h5 : t * ((4 - t) / 2464 * (8 / (t * ((4 : ℝ) - 4) - 2 * t + 4)) +
            (-1 / 231 - t / 616) / t) = -1 / 231 - t / (308 * (t - 2)) := by
          have h6 : t - 2 ≠ 0 := by linarith
          have h7 : -(2 * t) + 4 ≠ 0 := by linarith
          have h8 : t ≠ 0 := by linarith
          rw [show t * ((4 : ℝ) - 4) - 2 * t + 4 = -2 * (t - 2) by ring]
          field_simp
          ring
        rw [h5, abs_le]
        have h6 : t / (308 * (t - 2)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have h7 : 0 ≤ t / (308 * (t - 2)) := div_nonneg (by linarith) (by linarith)
        constructor <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 100] with t ht
    have h4 : t * ((4 : ℝ) - 4) - 2 * t + 4 ≠ 0 := by norm_num; linarith
    refine ⟨?_, ?_⟩
    · refine Complex.continuous_ofReal.continuousAt.comp ?_
      exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) h4)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have h5 : (4 - t) / 2464 * ((t * ((4 : ℝ) - 4) - 2 * (4 - 4) - 2) /
          (t * (4 - 4) - 2 * t + 4)) = -((t - 4) / (2464 * (t - 2))) := by
        have h6 : t - 2 ≠ 0 := by linarith
        rw [show t * ((4 : ℝ) - 4) - 2 * t + 4 = -2 * (t - 2) by ring]
        field_simp
        ring
      rw [h5, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_le_iff₀ (by linarith)]
      linarith

end QED.FourLoop.SetThree.Num

end
