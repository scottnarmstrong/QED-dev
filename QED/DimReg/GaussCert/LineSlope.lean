/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector
public import QED.DimReg.GaussDeriv
import Mathlib.Tactic.Linarith

/-!
# The derivative of the values in the constant of the massive lines

For a family of lines on the mass shell whose check holds at `t = 0` (`Prob.Shell k 0 D`), the
value of each label is differentiable in `t` for all `t > 0`. The derivative is minus the sum of
the values with one power raised, times the power and the coefficient of `t` in the constant.

The reason is that the exponents of the family do not depend on `t`: the coefficients of the second
polynomial are affine in `t` and not negative for all `t > 0`, hence each is positive for all
`t > 0` or zero for all `t > 0`.
-/

@[expose] public section

open Matrix Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {k : ℕ} {D : ℤ} {d t : ℝ}

/-- The exponents of the family of the lines depend only on the lines with a positive constant and
on the tuples with a positive coefficient. -/
theorem lineFamily_congr {L N : ℕ} {u : Fin N → Fin L → ℝ} {Hv Hv' El : Fin N → Prop}
    {Phi Phi' : (Fin (L + 1) → Fin N) → Prop} (h1 : Hv = Hv') (h2 : Phi = Phi')
    (hK : Kinds u Hv El Phi) (hK' : Kinds u Hv' El Phi') (h0 h0' : ∃ b, IsBase u b)
    (hu hu' : ∀ i, u i ≠ 0) (hS : NonSplit u Hv El) (hS' : NonSplit u Hv' El) :
    lineFamily hK h0 hu hS = lineFamily hK' h0' hu' hS' := by
  subst h1 h2
  rfl

/-- The vectors of the lines. -/
def Prob.vecs (P : Prob) (k : ℕ) (i : Fin (P.sec k).N) : Fin (P.L + 1) → ℝ :=
  ((P.sec k).var i).vec P.L

/-- The constants of the lines. -/
noncomputable def Prob.masses (P : Prob) (k : ℕ) (t : ℝ) (i : Fin (P.sec k).N) : ℝ :=
  ((P.sec k).form P.L t).m ((P.sec k).lines i)

theorem Prob.masses_eq (i : Fin (P.sec k).N) :
    P.masses k t i = ((P.sec k).var i).a + ((P.sec k).var i).b * t := rfl

/-- The coefficient of a tuple of lines is affine in `t`. -/
theorem Prob.coeff_affine (P : Prob) (k : ℕ) (q : Fin (P.L + 1) → Fin (P.sec k).N) :
    ∃ α β : ℝ, ∀ t, coeff (P.vecs k) (P.masses k t) q = α + β * t := by
  refine ⟨coeff (P.vecs k) (fun i => (((P.sec k).var i).a : ℝ)) q,
    ∑ j, (((P.sec k).var (q j)).b : ℝ) * minor (P.vecs k) (q ∘ j.succAbove) ^ 2, fun t => ?_⟩
  simp only [coeff, Prob.masses_eq, add_mul, sum_add_distrib, sum_mul]
  rw [add_sub_right_comm]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- An affine function which is not negative for all `t > 0` is zero for all `t > 0` or for no
`t > 0`. -/
theorem affine_pos {α β t t' : ℝ} (h : ∀ s, 0 < s → 0 ≤ α + β * s) (ht' : 0 < t')
    (h1 : 0 < α + β * t) : 0 < α + β * t' := by
  refine (h t' ht').lt_of_ne fun h0 => ?_
  have h2 := h (t' / 2) (by linarith)
  have h3 := h (2 * t') (by linarith)
  have h4 : β * t' = 0 := by linarith
  have h5 : β = 0 := (mul_eq_zero.1 h4).resolve_right ht'.ne'
  rw [h5] at h0 h1
  linarith

section Shell

variable (h : P.Shell k 0 D)
include h

theorem Prob.Shell.onShell' (ht : 0 < t) : OnShell (P.vecs k) (P.masses k t) :=
  h.shell.onShell ht.le

theorem Prob.Shell.signs' (ht : 0 < t) : Signs (P.vecs k) (P.masses k t) :=
  h.signs_of (by simpa using ht)

/-- The lines with a positive constant are the same for all `t > 0`. -/
theorem Prob.Shell.heavy_eq {t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    IsHeavy (P.vecs k) (P.masses k t) = IsHeavy (P.vecs k) (P.masses k t') := by
  have h1 {t t' : ℝ} (ht' : 0 < t') (i : Fin (P.sec k).N)
      (h1 : IsHeavy (P.vecs k) (P.masses k t) i) : IsHeavy (P.vecs k) (P.masses k t') i := by
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    rw [P.masses_eq] at h2 ⊢
    exact affine_pos (fun s hs => (h.onShell' hs).mass_nonneg i) ht' h2
  exact funext fun i => propext ⟨h1 ht' i, h1 ht i⟩

/-- The tuples with a positive coefficient are the same for all `t > 0`. -/
theorem Prob.Shell.coeff_eq {t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    (fun q => 0 < coeff (P.vecs k) (P.masses k t) q) =
      fun q => 0 < coeff (P.vecs k) (P.masses k t') q := by
  refine funext fun q => propext ?_
  obtain ⟨α, β, h1⟩ := P.coeff_affine k q
  have h2 (s : ℝ) (hs : 0 < s) : 0 ≤ α + β * s :=
    h1 s ▸ (h.onShell' hs).coeff_nonneg (h.signs' hs) q
  rw [h1, h1]
  exact ⟨affine_pos h2 ht', affine_pos h2 ht⟩

/-- **The derivative of a value in `t`**, for each label of a family of lines on the mass shell. -/
theorem Prob.Shell.hasDerivAt (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ} (hn : Off (P.sec k).lines n) :
    HasDerivAt (fun t => P.val d t k n)
      (-∑ v : Fin ((P.sec k).N + (P.sec k).M), (((P.sec k).var v).b : ℂ) * n v *
        P.val d t k (n + Pi.single v 1)) t := by
  have hE (t : ℝ) := (P.sec k).form_symm P.L t
  have hB (t : ℝ) := h.shell.form_eq (t := t)
  by_cases hS : NonSplit (loopPart (P.vecs k)) (IsHeavy (P.vecs k) (P.masses k t))
      (IsElectron (P.vecs k))
  · have hS' (s : ℝ) (hs : 0 < s) : NonSplit (loopPart (P.vecs k))
        (IsHeavy (P.vecs k) (P.masses k s)) (IsElectron (P.vecs k)) := h.heavy_eq ht hs ▸ hS
    have h1 := hasDerivAt_val_mass (E := fun t => (P.sec k).form P.L t) (s := -1)
      (g := (P.sec k).lines) (r := fun h => ((P.sec k).var h).b) hd h0 ht
      (fun s hs => (h.onShell' hs).lines (hE s) (hB s) h.base (-1)) (fun _ => rfl)
      (fun s b => by simp only [Sec.form_m]; ring)
      (fun s hs => (h.onShell' hs).family (h.signs' hs) (hE s) (hB s) h.base (hS' s hs))
      (fun s hs s' hs' => lineFamily_congr (h.heavy_eq hs hs') (h.coeff_eq hs hs')
        ((h.onShell' hs).kinds (h.signs' hs)) ((h.onShell' hs').kinds (h.signs' hs')) h.base h.base
        (h.onShell' hs).loop (h.onShell' hs').loop (hS' s hs) (hS' s' hs'))
      hn
    simp only [Prob.val, h.sq]
    exact h1
  · have hS' (s : ℝ) (hs : 0 < s) : ¬ NonSplit (loopPart (P.vecs k))
        (IsHeavy (P.vecs k) (P.masses k s)) (IsElectron (P.vecs k)) := h.heavy_eq ht hs ▸ hS
    have h1 (s : ℝ) (hs : 0 < s) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ)
        (hn : Off (P.sec k).lines n) : P.val d s k n = 0 :=
      (isVal_zero_of_not_nonSplit hd (h.onShell' hs) (hE s) (hB s) h.base (hS' s hs) n).val_eq hn
    rw [sum_eq_zero fun v _ => ?_, neg_zero]
    · refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs using h1 s hs n hn
    · by_cases hv : n v = 0
      · simp [hv]
      rw [h1 t ht _ fun a ha => ?_, mul_zero]
      have h2 := hn a ha
      by_cases hav : a = v
      · subst hav
        rw [Pi.add_apply, Pi.single_eq_same]
        omega
      · rwa [Pi.add_apply, Pi.single_eq_of_ne hav, add_zero]

end Shell

end QED.DimReg.GaussCert

end
