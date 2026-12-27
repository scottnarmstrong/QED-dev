/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracExchange
public import QED.FourLoop.LoopC.Tadpoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the values of the subtracted terms

* `value_vertex`, `value_self`: the inner photon around a vertex and around a propagator.
-/

@[expose] public section

open Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.FourLoop.SetThree.Num (Dims irr_of_dims)

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R] {S : Subring R} {P : V → Prop} {M : R}

theorem HasF.append {a c : List (Factor V)} (ha : HasF P a) (hc : HasF P c) : HasF P (a ++ c) :=
  ⟨fun v hv => (List.mem_append.1 hv).elim (ha.1 v) (hc.1 v),
    fun v hv => (List.mem_append.1 hv).elim (ha.2 v) (hc.2 v)⟩

theorem HasF.site {z : Letter V} {c : List (Factor V)} (hz : Has P [z]) (hc : HasF P c) :
    HasF P (.site z :: c) :=
  ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => hz v (by simp [Factor.site.inj e])) (hc.1 v),
    fun v hv => hc.2 v (by simpa using hv)⟩

theorem HasF.prop {v : V} {c : List (Factor V)} (hv : P v) (hc : HasF P c) :
    HasF P (.prop v :: c) :=
  ⟨fun u hu => hc.1 u (by simpa using hu),
    fun u hu => (List.mem_cons.1 hu).elim (fun e => Factor.prop.inj e ▸ hv) (hc.2 u)⟩

theorem HasF.nil : HasF P ([] : List (Factor V)) := ⟨by simp, by simp⟩

end QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-- The trace of a word of the electron, as a function of the scalar products. -/
noncomputable abbrev tr (d : ℝ) (w : List (Factor Mom)) : Fld 4 :=
  wordTrace (algebraMap ℝ (Fld 4) d) dotV 1 w

/-- The momentum does not contain the inner photon. -/
abbrev Plain : Mom → Prop := Without (3 : Fin 4)

theorem plain {v : Mom} (h : v 3 = 0) : Plain v := h

section Values

variable {M d : ℝ} (hM : 0 < M) (hd : d ∈ Dims) {x : Fld 4} (hx : x ∈ Outside M)
  {a c : List (Factor Mom)} (ha : HasF Plain a) (hc : HasF Plain c)

theorem tr_mem {w : List (Factor Mom)} (hw : HasF Plain w) : tr d w ∈ Outside M :=
  wordTrace_mem (S := (Outside M).toSubring) closed_free (Subring.one_mem _) hw

theorem val_smul (r : ℝ) (y : Fld 4) :
    val M d (algebraMap ℝ (Fld 4) r * y) = r * val M d y := by
  rw [← Algebra.smul_def, map_smul, Complex.real_smul]

include hM hd hx ha hc

/-- **The inner photon around a vertex**, at external momentum zero. -/
theorem value_vertex {z : Letter Mom} (hz : Has Plain [z]) (hp : PairedF (a ++ .site z :: c))
    (hq : countF 5 (a ++ .site z :: c) = 0) :
    ((d * (d - 4) : ℝ) : ℂ) * val M d (x * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) *
      tr d (a ++ .site (.idx 5) :: .prop rU :: .site z :: .prop rU :: .site (.idx 5) :: c)) =
        -16 * val M d (x * tr d (a ++ .site z :: c) * (ell M 12)⁻¹ ^ 3) := by
  have hs := shell_union hM
  have hd' := irr_of_dims hd
  have h4 : 4 < d := hd.1
  have hW : x * tr d (a ++ .site z :: c) ∈ Outside M :=
    Subalgebra.mul_mem _ hx (tr_mem (ha.append (hc.site hz)))
  have h := (mean_radial (j := 3) hs hd' hx (by linarith) (by linarith)
    (Subalgebra.mul_mem _ (rad_three (M := M)) (Subalgebra.mul_mem _ rad_twelve
      (rad_twelve (M := M))))).inner_two (Subring.one_mem _) ha hc hz hp hq
  rw [show Frac.unit (Fin.castSucc (3 : Fin 4)) = rU from unit_three] at h
  simp only [valueMul_apply] at h
  have h0 := ell_ne hM 3
  have h12 := ell_ne hM 12
  have e12 : ell M 12 = ell M 3 + 1 := by rw [ell_twelve, ell_three]
  have e1 : x * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * ((algebraMap ℝ (Fld 4) d - 2) *
      1 ^ 2 * tr d (a ++ .site z :: c)) = algebraMap ℝ (Fld 4) (d - 2) *
        (x * tr d (a ++ .site z :: c) * ((ell M 3)⁻¹ * (ell M 12)⁻¹) -
          x * tr d (a ++ .site z :: c) * (ell M 12)⁻¹ ^ 2) := by
    have e2 : (ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹) =
        (ell M 3)⁻¹ * (ell M 12)⁻¹ - (ell M 12)⁻¹ ^ 2 := by
      field_simp
      rw [e12]; ring
    rw [e2, map_sub, map_ofNat]; ring
  have e3 : x * (algebraMap ℝ (Fld 4) d⁻¹ * (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) *
      ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)))) * ((algebraMap ℝ (Fld 4) d - 2) ^ 2 *
        tr d (a ++ .site z :: c)) = algebraMap ℝ (Fld 4) (d⁻¹ * (d - 2) ^ 2) *
          (x * tr d (a ++ .site z :: c) * (ell M 12)⁻¹ ^ 2) := by
    rw [show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 3 from ell_three.symm,
      map_mul, map_pow, map_sub, map_ofNat]
    field_simp
  rw [e1, e3, val_smul, val_smul, map_sub] at h
  have i1 := value_square hM hd hW
  have i2 := value_mixed hM hd hW
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : d ≠ 0)
  rw [h]
  push_cast at i1 i2 ⊢
  generalize val M d (x * tr d (a ++ .site z :: c) * ((ell M 3)⁻¹ * (ell M 12)⁻¹)) = v₁ at *
  generalize val M d (x * tr d (a ++ .site z :: c) * (ell M 12)⁻¹ ^ 2) = v₂ at *
  generalize val M d (x * tr d (a ++ .site z :: c) * (ell M 12)⁻¹ ^ 3) = v₃ at *
  field_simp
  linear_combination (d - 4 : ℂ) * d * i2 + 4 * i1

/-- **The inner photon around a propagator**, on the mass shell. -/
theorem value_self (hp : PairedF (a ++ c)) (hq : countF 5 (a ++ c) = 0) :
    ((2 * (d - 3) : ℝ) : ℂ) * val M d (x * ((ell M 3)⁻¹ * (ell M 6)⁻¹) *
      tr d (a ++ .site (.idx 5) :: .prop (ext + rU) :: .site (.idx 5) :: c)) =
        ((d * (d - 2) : ℝ) : ℂ) * val M d (x * tr d (a ++ c) * (ell M 12)⁻¹) +
          ((d - 2 : ℝ) : ℂ) * val M d (x * tr d (a ++ .site (.vec ext) :: c) * (ell M 12)⁻¹) := by
  have hs := shell_union hM
  have hd' := irr_of_dims hd
  have h4 : 4 < d := hd.1
  have he : Plain ext := plain (by decide)
  have hW : x * tr d (a ++ c) ∈ Outside M := Subalgebra.mul_mem _ hx (tr_mem (ha.append hc))
  have hW' : x * tr d (a ++ .site (.vec ext) :: c) ∈ Outside M := Subalgebra.mul_mem _ hx
    (tr_mem (ha.append (hc.site fun v hv => by simp at hv; exact hv ▸ he)))
  have h0 : Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) ≠ (0 : Fld 4) := by
    rw [show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 3 from ell_three.symm]
    exact ell_ne hM 3
  have h6 := ell_ne hM 6
  have hi0 : (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4)⁻¹ ∈
      reg lineU (massU M) univ := by
    rw [show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 3 from ell_three.symm]
    exact ell_mem hM 3
  have hD : ell M 6 = Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) +
      2 * Frac.dot (Fin.castSucc 3) (Fin.last 4) := ell_six
  have h2 : OnlyShell lineU (massU M) 3 (2 : Fld 4) := by
    have := onlyShell_real (u := lineU) (m := massU M) (j := 3) 2
    rwa [map_ofNat] at this
  have hsh : OnlyShell lineU (massU M) 3 ((ell M 3)⁻¹ * (ell M 6)⁻¹) := by
    refine OnlyShell.mul ?_ ?_
    · rw [ell_three]
      exact (onlyShell_sq 3).inv h0 hi0
    · refine OnlyShell.inv ?_ h6 (ell_mem hM 6)
      rw [hD]
      exact (onlyShell_sq 3).add (h2.mul (onlyShell_ext 3))
  -- the trace around the propagator
  have e1 := trace_around (M := (1 : Fld 4)) (d := algebraMap ℝ (Fld 4) d) dotV_comm (ext + rU) a c
    hp hq
  have e2 := trace_site isForm (algebraMap ℝ (Fld 4) d) (v := ext + rU) (v₁ := ext) (v₂ := rU)
    (x := 1) (y := 1) (fun w => by rw [isForm.add]; ring) a c hp
  have e3 := trace_slot (Φ := valueMul lineU (massU M) d (x * ((ell M 3)⁻¹ * (ell M 6)⁻¹)))
    (Ψ := valueMul lineU (massU M) d (x * (-Frac.dot (Fin.castSucc 3) (Fin.last 4) *
      ((ell M 3)⁻¹ * (ell M 6)⁻¹)))) (S := (Outside M).toSubring) (P := Plain)
    (closed_free (d := d)) dotV_comm (Subring.one_mem _) (k := rU) (u := ext) (fun v hv y hy => by
      have := mean_shell hs hd' hx (by linarith) hsh hv hy
      rwa [show Frac.unit (Fin.castSucc (3 : Fin 4)) = rU from unit_three,
        show Frac.unit (Fin.last 4) = ext from unit_four] at this) ha hc hp
  rw [valueMul_apply, valueMul_apply] at e3
  have e4 : x * ((ell M 3)⁻¹ * (ell M 6)⁻¹) *
      tr d (a ++ .site (.idx 5) :: .prop (ext + rU) :: .site (.idx 5) :: c) =
        algebraMap ℝ (Fld 4) (-d) * (x * tr d (a ++ c) * ((ell M 3)⁻¹ * (ell M 6)⁻¹)) -
          algebraMap ℝ (Fld 4) (d - 2) * (x * tr d (a ++ .site (.vec ext) :: c) *
            ((ell M 3)⁻¹ * (ell M 6)⁻¹)) - algebraMap ℝ (Fld 4) (d - 2) *
              (x * ((ell M 3)⁻¹ * (ell M 6)⁻¹) * tr d (a ++ .site (.vec rU) :: c)) := by
    rw [tr, e1, e2, map_neg, map_sub, map_ofNat]
    ring
  have e5 : x * (-Frac.dot (Fin.castSucc 3) (Fin.last 4) * ((ell M 3)⁻¹ * (ell M 6)⁻¹)) *
      tr d (a ++ .site (.vec ext) :: c) = algebraMap ℝ (Fld 4) (1 / 2) *
        (x * tr d (a ++ .site (.vec ext) :: c) * (ell M 6)⁻¹ -
          x * tr d (a ++ .site (.vec ext) :: c) *
            (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3))⁻¹) := by
    have h3 : (Frac.dot (Fin.castSucc 3) (Fin.last 4) : Fld 4) =
        (ell M 6 - Frac.dot (Fin.castSucc 3) (Fin.castSucc 3)) / 2 := by rw [hD]; ring
    rw [h3, show ell M 3 = Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) from ell_three, map_div₀,
      map_one, map_ofNat]
    field_simp
    ring
  have hN {y : Fld 4} (hy : y ∈ Outside M) : NoLoop 3 y := fun b => shift_free b hy
  have i1 := value_inv_sq hs hd' (hN hW') (free_le hs.on hW') (by linarith) h0 hi0
  have o1 {y : Fld 4} (hy : y ∈ Outside M) := value_shell_one hs hd' (hN hy) (free_le hs.on hy) hD
    h6 (ell_mem hM 6) h0 hi0
  have o2 {y : Fld 4} (hy : y ∈ Outside M) := value_shell_two hs hd' (hN hy) (free_le hs.on hy) hD
    h6 (ell_mem hM 6)
  rw [e4, map_sub, map_sub, val_smul, val_smul, val_smul, e3, e5, val_smul, map_sub, i1,
    ← value_shift_rest hM hd hW, ← value_shift_rest hM hd hW']
  have e33 : Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) = ell M 3 := ell_three.symm
  simp only [e33] at o1
  push_cast
  linear_combination (-2 * d : ℂ) * o1 hW - 2 * (d - 2 : ℂ) * o1 hW' - (d : ℂ) * o2 hW -
    (d - 2 : ℂ) * o2 hW'

end Values

end QED.FourLoop.LoopC

end
