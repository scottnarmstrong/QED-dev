"""Writes Num/RestConstants.lean from parts of Num/StartTwo.lean; run in the root of the repository."""
N='QED/FourLoop/SetOneD/Num/'; s=open(N+'StartTwo.lean').read()
a=s.index("  have hQ' : Tendsto (fun s => Q.eval s)"); b=s.index("  refine ⟨C c⁻¹ * (X * R), ?_, by simp"); core=s[a:b]
o='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RestValues
public import QED.FourLoop.SetOneD.Num.StartOneRest
import QED.FourLoop.SetOneD.Num.StartSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The subtractions at rest of the words

The function of a word is `H s - H 0 - s H' 0`. For the sum of the loops with two photons, and for
the sum with one photon and one mass insertion, the constants `A = -H 0` and `B = -H' 0` need no
relations between labels at rest: the sum of the loops tends to `0` for `s → 0`, so `A` and `B`
are given by the expansions of the masters at `s = 0`. In both cases `A = 0` (`two_constants`,
`one_constants`).
-/

@[expose] public section

open Polynomial Filter Topology Asymptotics QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

private theorem near_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin

/-- **The constants are coefficients of the expansion**: if `s F + A + B s` has the expansion `U`
and `F` tends to `0`, then `A` and `B` are the first two coefficients of `U`. -/
theorem agrees_constants {F S : ℝ → ℝ} {Q U P : ℝ[X]} {A B c : ℝ} {m M : ℕ}
    (hS : Agrees S P (m + (M + 1))) (hd : X ^ (m + (M + 1) + 1) ∣ X ^ m * Q * U - P)
    (hQ : Q.eval 0 ≠ 0)
    (h : ∀ᶠ s in 𝓝[>] 0, s ^ m * Q.eval s * (c * (s * F s + A + B * s)) = S s)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 0)) : c * A = U.coeff 0 ∧ c * B = U.coeff 1 := by
'''+core.replace('pos_ev','near_pos')+'''  have h8 : ∀ k < 2, V.coeff k = 0 := fun k hk => by
    rw [hR, coeff_X_pow_mul', ite_eq_right (by omega)]
  have h9 := h8 0 (by norm_num)
  have h10 := h8 1 (by norm_num)
  simp only [V, coeff_sub, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, sub_zero,
    coeff_C_succ, coeff_C_mul, coeff_X_one, mul_one] at h9 h10
  exact ⟨by linarith, by linarith⟩

/-- The coefficient of `s` in the expansion of a sum of loops, in terms of the vacuum integrals. -/
noncomputable def firstCoeff (T : Fin 3 → List (List ℤ)) (d : ℝ) : ℝ :=
  ∑ v, vacuum d v * (ev ((T v).getD 1 []) (epsAt d) / denV (masterDen.take 2) (epsAt d))

theorem coeff_tables {T : Fin 3 → List (List ℤ)} (h : ∀ v, (T v).getD 0 [] = []) (d : ℝ) :
    (∑ v, C (vacuum d v) * serP masterDen (T v) (epsAt d)).coeff 0 = 0 ∧
      (∑ v, C (vacuum d v) * serP masterDen (T v) (epsAt d)).coeff 1 = firstCoeff T d := by
  have hl : masterDen.length = 12 := by decide +kernel
  constructor
  · rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [coeff_C_mul, serP_coeff _ _ _ _ (by omega), h, ev_nil, zero_div, mul_zero]
  · rw [finsetSum_coeff, firstCoeff]
    exact Finset.sum_congr rfl fun v _ => by rw [coeff_C_mul, serP_coeff _ _ _ _ (by omega)]

/-- **The constants of the loops with two photons.** -/
theorem two_constants (h1 : MasterEquations) : ∀ᶠ d in toFour, ∀ A B : ℝ,
    (∀ᶠ s in 𝓝[>] 0, s ^ 3 * pv wordDen s (epsAt d) *
      (48 * (s * photonTwo (only · 0) d s + A + B * s)) = masterSum wordRow d s) →
        A = 0 ∧ 48 * B = firstCoeff wordTab d := by
  filter_upwards [master_agrees h1 masterValues, toFour_dims,
    ev_eventually_ne (l := wordDen.headD []) 1000 (by decide +kernel)] with d h1 hd hq A B h3
  obtain ⟨hr, h1⟩ := h1
  set ε := epsAt d with hε
  set T := tabP masterDen masterTab (vacuum d) ε
  have h4 : Agrees (fun s => masterSum wordRow d s) (sumP T wordRow ε) (3 + (8 + 1)) :=
    agrees_sum (f := fun a => (masterPoint a).val d) (T := T) (o := fun a => (masterRow a).M) _
      (fun e he => h1 _ (wordRow_order e he).1) fun e he => (wordRow_order e he).2
  have h5 : X ^ (3 + (8 + 1) + 1) ∣ X ^ 3 * pvP wordDen ε *
      (∑ v, C (vacuum d v) * serP masterDen (wordTab v) ε) - sumP T wordRow ε := by
    have h6 := Finset.dvd_sum fun v (_ : v ∈ Finset.univ) =>
      (combK_ok (word_ok v) hr).mul_left (C (vacuum d v))
    convert h6 using 1
    rw [sumP_tabP, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h7 := agrees_constants (F := photonTwo (only · 0) d) (c := 48) h4 h5
    (by
      have e : (pvP wordDen ε).eval 0 = ev (wordDen.headD []) ε := by simp [wordDen, pvP]
      rwa [e]) (h3.mono fun s hs => by rw [pvP_eval]; exact hs) (photonTwo_small hd)
  obtain ⟨e1, e2⟩ := coeff_tables (T := wordTab) (by decide +kernel) d
  rw [← hε] at e1 e2
  rw [e1, e2] at h7
  exact ⟨by linarith [h7.1], h7.2⟩

/-- **The constants of the loops with one photon and one mass insertion.** -/
theorem one_constants (h1 : MasterEquations) : ∀ᶠ d in toFour, ∀ A B : ℝ,
    (∀ᶠ s in 𝓝[>] 0, s ^ 1 * pv oneDen s (epsAt d) *
      (48 * tadUnit d * (s * photonOne oneTableD (only · 0) d s + A + B * s)) =
        masterSum oneRow d s) →
          A = 0 ∧ 48 * tadUnit d * B = firstCoeff oneTab d := by
  filter_upwards [master_agrees h1 masterValues, toFour_dims,
    ev_eventually_ne (l := oneDen.headD []) 1000 (by decide +kernel)] with d h1 hd hq A B h3
  obtain ⟨hr, h1⟩ := h1
  have ht : tadUnit d ≠ 0 := by
    have he : 0 < epsAt d := by have := hd.2.1; unfold epsAt; linarith
    have he' : epsAt d - 1 ≠ 0 := by have := hd.1; unfold epsAt; linarith
    rw [tadUnit]
    exact one_div_ne_zero (mul_ne_zero he.ne' he')
  set ε := epsAt d with hε
  set T := tabP masterDen masterTab (vacuum d) ε
  have h4 : Agrees (fun s => masterSum oneRow d s) (sumP T oneRow ε) (1 + (8 + 1)) :=
    agrees_sum (f := fun a => (masterPoint a).val d) (T := T) (o := fun a => (masterRow a).M) _
      (fun e he => h1 _ (oneRow_order e he).1) fun e he => (oneRow_order e he).2
  have h5 : X ^ (1 + (8 + 1) + 1) ∣ X ^ 1 * pvP oneDen ε *
      (∑ v, C (vacuum d v) * serP masterDen (oneTab v) ε) - sumP T oneRow ε := by
    have h6 := Finset.dvd_sum fun v (_ : v ∈ Finset.univ) =>
      (combK_ok (one_ok v) hr).mul_left (C (vacuum d v))
    convert h6 using 1
    rw [sumP_tabP, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h7 := agrees_constants (F := photonOne oneTableD (only · 0) d) (c := 48 * tadUnit d) h4 h5
    (by
      have e : (pvP oneDen ε).eval 0 = ev (oneDen.headD []) ε := by simp [oneDen, pvP]
      rwa [e]) (h3.mono fun s hs => by rw [pvP_eval]; exact hs) (photonOne_small hd)
  obtain ⟨e1, e2⟩ := coeff_tables (T := oneTab) (by decide +kernel) d
  rw [← hε] at e1 e2
  rw [e1, e2] at h7
  exact ⟨(mul_eq_zero.1 h7.1).resolve_left (mul_ne_zero (by norm_num) ht), h7.2⟩

end QED.FourLoop.QuenchedLoop.Num
'''
open(N+'RestConstants.lean','w').write(o)
print([i for i,l in enumerate(o.split('\n'),1) if len(l)>100])
