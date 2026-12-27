/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracInner
public import QED.DimReg.FracShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Means over the inner photon, for words

The loop momentum `j` is the inner photon `r`, and `x` is a factor without `r`.

* `mean_radial`: the mean over the directions of `r`, for a function of `r²`;
* `trace_around`: the inner photon around one propagator;
* `mean_shell`: the mean of a slashed `r` on the mass shell is along the external momentum;
* `value_vertex`: the inner photon around a vertex, at external momentum zero.
-/

@[expose] public section

open Set QED.DimReg.FormalTrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ} {j : Fin L}

/-- The combination of the momenta that is the loop momentum `j`. -/
def unit (a : Fin (L + 1)) : Fin (L + 1) → ℤ := Pi.single a 1

/-- The combination does not contain the loop momentum `j`. -/
def Without (j : Fin L) (v : Fin (L + 1) → ℤ) : Prop := v j.castSucc = 0

theorem dotV_unit (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) :
    dotV (unit a) v = ∑ b, (v b : Fld L) * dot a b := by
  rw [dotV, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
  · simp [unit]
  · simp [unit, hb]

theorem dotV_unit_unit (a b : Fin (L + 1)) : dotV (unit a) (unit b) = (dot a b : Fld L) := by
  rw [dotV_unit, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)]
  · simp [unit]
  · simp [unit, hc]

/-- The scalar products of momenta without the loop momentum `j`. -/
theorem closed_free : Closed (Free u m j).toSubring (algebraMap ℝ (Fld L) d) dotV (Without j) where
  dim := (Free u m j).algebraMap_mem d
  mem v w hv hw := by
    refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_
    by_cases ha : a = j.castSucc
    · rw [ha, hv]; simp
    by_cases hb : b = j.castSucc
    · rw [hb, hw]; simp
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (intCast_mem _ _) (intCast_mem _ _))
      (dot_free ha hb)

/-- A combination of the momenta in a value. -/
theorem value_dotV (y c : Fld L) (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) :
    value u m d (y * (dotV (unit a) v * c)) =
      ∑ b, (v b : ℂ) * value u m d (y * (dot a b * c)) := by
  rw [dotV_unit, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : y * ((v b : Fld L) * dot a b * c) = (v b : ℝ) • (y * (dot a b * c)) := by
    rw [Algebra.smul_def, map_intCast]; ring
  rw [h, map_smul, Complex.real_smul, Complex.ofReal_intCast]

theorem value_dotV_two (y c : Fld L) (v w : Fin (L + 1) → ℤ) :
    value u m d (y * (dotV v w * c)) =
      ∑ a, ∑ b, (v a : ℂ) * ((w b : ℂ) * value u m d (y * (dot a b * c))) := by
  simp only [dotV, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : y * ((v a : Fld L) * (w b : Fld L) * dot a b * c) =
      (v a : ℝ) • ((w b : ℝ) • (y * (dot a b * c))) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_intCast, map_intCast]; ring
  rw [h, map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_intCast,
    Complex.ofReal_intCast]

section Values

variable (hu : Shell u m) (hd : Irr d) {x h : Fld L} (hx : x ∈ Free u m j)
include hu hd hx

/-- **The mean over the directions of the loop momentum**, with a function `h` of its square. -/
theorem mean_radial (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hh : h ∈ Rad u m j) :
    Mean (Free u m j).toSubring (algebraMap ℝ (Fld L) d) dotV (Without j) (unit j.castSucc)
      (valueMul u m d (x * h)) (valueMul u m d (x * (algebraMap ℝ (Fld L) d⁻¹ *
        (dot j.castSucc j.castSucc * h)))) where
  closed := closed_free
  comm := dotV_comm
  one v hv c hc := by
    rw [valueMul_apply, value_dotV]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = j.castSucc
    · rw [ha, hv]; simp
    · rw [show x * h * (dot j.castSucc a * c) = x * c * (dot j.castSucc a * h) by ring,
        value_odd hu hd (Subalgebra.mul_mem _ hx hc) hh hd1 ha, mul_zero]
  two v w hv hw c hc := by
    have h1 : algebraMap ℝ (Fld L) d⁻¹ * algebraMap ℝ (Fld L) d = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
    rw [valueMul_apply, valueMul_apply, value_dotV, value_dotV_two]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = j.castSucc
    · rw [ha, hv]; simp
    rw [show x * h * (dot j.castSucc a * (dotV (unit j.castSucc) w * c)) =
      x * h * dot j.castSucc a * (dotV (unit j.castSucc) w * c) by ring, value_dotV,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = j.castSucc
    · rw [hb, hw]; simp
    have h2 := value_mean hu hd (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hx hc)
      ((Free u m j).algebraMap_mem d⁻¹)) hh ha hb
    rw [show x * h * dot j.castSucc a * (dot j.castSucc b * c) = x * c * algebraMap ℝ (Fld L) d⁻¹ *
        (algebraMap ℝ (Fld L) d * (dot j.castSucc a * dot j.castSucc b * h)) by
          linear_combination -x * c * dot j.castSucc a * dot j.castSucc b * h * h1, h2]
    congr 3
    ring
  sq c hc := by
    rw [valueMul_apply, valueMul_apply, dotV_unit_unit]
    congr 1
    have h1 : algebraMap ℝ (Fld L) d⁻¹ * algebraMap ℝ (Fld L) d = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
    linear_combination -x * h * dot j.castSucc j.castSucc * c * h1

/-- **The mean of the loop momentum on the mass shell** is along the external momentum. -/
theorem mean_shell (hd2 : d ≠ 2) (hh : OnlyShell u m j h) {v : Fin (L + 1) → ℤ}
    (hv : Without j v) {c : Fld L} (hc : c ∈ Free u m j) :
    valueMul u m d (x * h) (dotV (unit j.castSucc) v * c) =
      valueMul u m d (x * (-dot j.castSucc (Fin.last L) * h))
        (dotV (unit (Fin.last L)) v * c) := by
  have hxc := Subalgebra.mul_mem _ hx hc
  rw [valueMul_apply, valueMul_apply, value_dotV, value_dotV]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = j.castSucc
  · rw [ha, hv]; simp
  · rw [show x * h * (dot j.castSucc a * c) = x * c * (dot j.castSucc a * h) by ring,
      value_onShell hu hd (fun b => shift_free b hxc) (free_le hu.on hxc) hd2 ha hh]
    congr 2
    ring

end Values

end QED.DimReg.Frac

namespace QED.DimReg.FormalTrace

universe v w

variable {V : Type v} {R : Type w} [CommRing R] {d M : R} {B : V → V → R}

/-- **The inner photon around one propagator.** -/
theorem trace_around (hB : ∀ v w, B v w = B w v) (v : V) {q : ℕ} (a c : List (Factor V))
    (hp : PairedF (a ++ c)) (hq : countF q (a ++ c) = 0) :
    wordTrace d B M (a ++ .site (.idx q) :: .prop v :: .site (.idx q) :: c) =
      -(d * M) * wordTrace d B M (a ++ c) -
        (d - 2) * wordTrace d B M (a ++ .site (.vec v) :: c) := by
  have e (x y z : R) : x = y - z ↔ x = y + -1 * z := by rw [neg_one_mul, sub_eq_add_neg]
  rw [e, ← mul_assoc]
  simp only [wordTrace_eq_ev, ev_append, ev_site, ev_prop, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  have h0 : Paired (l ++ k) := hp.letters hl hk
  have h1 : count q (l ++ k) = 0 := by rw [count_append, hl, hk, ← countF_append, hq]
  rw [letterTrace_idx_idx d hB l k q h0 h1, letterTrace_contract hB l k (.vec v)
    ((paired_vec.2 h0).perm List.perm_middle.symm)
    (by rw [count_append, count_vec, ← count_append, h1])]
  ring

section Rel

variable {W : Type*} [AddCommGroup W] {S : Subring R} {P : V → Prop} {Φ Ψ : R →+ W}

/-- **One slashed vector `k`** of a word under an additive map. -/
theorem trace_slot (hS : Closed S d B P) (hB : ∀ v w, B v w = B w v) (hM : M ∈ S) {k u : V}
    (h : ∀ v, P v → ∀ c ∈ S, Φ (B k v * c) = Ψ (B u v * c)) {a c : List (Factor V)}
    (ha : HasF P a) (hc : HasF P c) (hp : PairedF (a ++ c)) :
    Φ (wordTrace d B M (a ++ .site (.vec k) :: c)) =
      Ψ (wordTrace d B M (a ++ .site (.vec u) :: c)) := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_append, ev_append]
  have key := ev_rel (Φ := Φ) (Ψ := Ψ) (S := S) hM ha (f := fun l => ev (fun m => letterTrace d B
    (l ++ m)) M (.site (.vec k) :: c)) (g := fun l => ev (fun m => letterTrace d B
      (l ++ m)) M (.site (.vec u) :: c)) (fun l hl hlP x hx => ?_) 1 S.one_mem
  · simpa only [one_mul] using key
  rw [ev_site, ev_site]
  refine ev_rel (Φ := Φ) (Ψ := Ψ) hM hc (fun m hm hmP x hx => ?_) x hx
  have h0 : Paired (l ++ m) := hp.letters hl hm
  have hr (v : V) : letterTrace d B (l ++ .vec v :: m) = letterTrace d B (.vec v :: (m ++ l)) := by
    rw [letterTrace_append_comm hB _ _ ((paired_vec.2 h0).perm List.perm_middle.symm)]
    rfl
  rw [hr, hr]
  refine slot_one (Φ := Φ.comp (AddMonoidHom.mulLeft x)) (Ψ := Ψ.comp (AddMonoidHom.mulLeft x))
    hB hS (fun v hv y hy => ?_) (m ++ l) (has_append.2 ⟨hmP, hlP⟩)
      (h0.perm List.perm_append_comm)
  change Φ (x * (B k v * y)) = Ψ (x * (B u v * y))
  rw [mul_left_comm, mul_left_comm x]
  exact h v hv _ (S.mul_mem hx hy)

end Rel

end QED.DimReg.FormalTrace

end
