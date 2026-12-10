/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialExpansion
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Products in endpoint expansions

A rational coefficient can have a pole at the endpoint. Multiplying
its Laurent expansion by a sufficiently long word expansion gives a
finite power-log sum whose error tends to zero.
-/

public section

open Set Real Filter Topology Polynomial Asymptotics
open scoped BigOperators

namespace QED.ThreeLoopE

/-- A finite Laurent-log expression before collecting equal exponents. -/
@[expose] noncomputable def i1RadialLaurentLogSum (P : List (ℤ × ℝ[X])) (t : ℝ) : ℝ :=
  (P.map (fun p => t^p.1 * p.2.eval (log t))).sum

/-- Existence of a finite Laurent-log approximation with error tending to zero. -/
@[expose] def i1RadialEndpointExpansion (f : ℝ → ℝ) : Prop :=
  ∃ P : List (ℤ × ℝ[X]),
    Tendsto (fun t => f t - i1RadialLaurentLogSum P t) (𝓝[>] 0) (𝓝 0)

/-- Endpoint expansions depend only on the germ along the positive ray. -/
theorem i1RadialEndpointExpansion.congr {f g : ℝ → ℝ} (hf : i1RadialEndpointExpansion f)
    (h : f =ᶠ[𝓝[>] 0] g) : i1RadialEndpointExpansion g := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P,hP.congr' (h.mono fun t ht => by rw [ht])⟩

/-- Adding two endpoint expansions adds their errors. -/
theorem i1RadialEndpointExpansion.add {f g : ℝ → ℝ}
    (hf : i1RadialEndpointExpansion f) (hg : i1RadialEndpointExpansion g) :
    i1RadialEndpointExpansion (fun t => f t + g t) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P++Q, ?_⟩
  have H := hP.add hQ
  rw [zero_add] at H
  apply H.congr
  intro t
  simp only [i1RadialLaurentLogSum, List.map_append, List.sum_append]
  ring

/-- Scalar multiplication preserves the endpoint expansion. -/
theorem i1RadialEndpointExpansion.const_mul {f : ℝ → ℝ}
    (hf : i1RadialEndpointExpansion f) (c : ℝ) :
    i1RadialEndpointExpansion (fun t => c*f t) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P.map (fun p => (p.1,C c * p.2)), ?_⟩
  have H := hP.const_mul c
  rw [mul_zero] at H
  apply H.congr
  intro t
  have H' : i1RadialLaurentLogSum (P.map (fun p => (p.1,C c * p.2))) t =
      c * i1RadialLaurentLogSum P t := by
    clear hP H
    induction P with
    | nil => simp [i1RadialLaurentLogSum]
    | cons p P ih =>
      simp only [i1RadialLaurentLogSum, List.map_cons, List.sum_cons, eval_mul, eval_C] at ih ⊢
      rw [ih]
      ring
  rw [H']
  ring

/-- The zero function has an empty expansion. -/
theorem i1RadialEndpointExpansion.zero : i1RadialEndpointExpansion (fun _ => 0) :=
  ⟨[], by simp [i1RadialLaurentLogSum]⟩

private theorem i1RadialAnalyticTaylor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (N : ℕ) :
    ∃ c : ℕ → ℝ, (fun t => f t - ∑ j ∈ Finset.range N, c j*t^j) =O[𝓝[>] 0]
      (fun t : ℝ => t^(N : ℝ)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨fun j => p j fun _ => 1, ?_⟩
  have H := (hp.isBigO_sub_partialSum_pow N).mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine H.congr' (Eventually.of_forall fun t => ?_) ?_
  · simp only [zero_add, FormalMultilinearSeries.partialSum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show (fun _ : Fin j => t) = fun _ => t • (1 : ℝ) by ext; simp,
      (p j).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_natCast, Real.norm_of_nonneg (show 0 < t from ht).le]

private theorem i1RadialLogSum_weighted_bound (P : List (ℕ × ℝ[X])) :
    i1RadialLogSum P =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/2) : ℝ)) := by
  induction P with
  | nil => exact isBigO_zero _ _
  | cons p P ih =>
    refine (IsBigO.add ?_ ih).congr_left (fun _ => rfl)
    have h : (0 : ℝ) < (p.1 : ℝ) + 1/2 := by positivity
    have H := tendsto_i1RadialPowLog_zero h p.2
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp H.norm).2 1 (by norm_num)] with t ht hT
    have ht' : 0 < t := ht
    have hp : 0 < t^(1/2 : ℝ) := Real.rpow_pos_of_pos ht' _
    have he : t^p.1*t^(1/2 : ℝ)*p.2.eval (log t) =
        t^(1/2 : ℝ)*(t^p.1*p.2.eval (log t)) := by ring
    rw [Real.rpow_add ht', Real.rpow_natCast, he, norm_mul, Real.norm_of_nonneg hp.le] at hT
    rw [one_mul, Real.rpow_neg ht'.le, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    simpa only [mul_one] using ((lt_inv_mul_iff₀ hp).mpr hT).le

private theorem i1RadialEndpoint_weight {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[𝓝[>] 0] (fun t : ℝ => t^a))
    (hg : g =O[𝓝[>] 0] (fun t : ℝ => t^b)) :
    (fun t => f t*g t) =O[𝓝[>] 0] (fun t : ℝ => t^(a+b)) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Real.rpow_add (show 0 < t from ht) a b).symm

private theorem i1RadialLaurentLogSum_shift {n : ℤ} {t : ℝ} (ht : 0 < t)
    (c : ℕ → ℝ) (N : ℕ) (P : List (ℕ × ℝ[X])) :
    i1RadialLaurentLogSum ((List.range N).flatMap fun j =>
      P.map fun p => (n+Int.ofNat j+Int.ofNat p.1, C (c j)*p.2)) t =
      t^n * (∑ j ∈ Finset.range N, c j*t^j) * i1RadialLogSum P t := by
  have h (j : ℕ) :
      i1RadialLaurentLogSum (P.map fun p => (n+Int.ofNat j+Int.ofNat p.1, C (c j)*p.2)) t =
        t^n * (c j*t^j) * i1RadialLogSum P t := by
    induction P with
    | nil => simp [i1RadialLaurentLogSum, i1RadialLogSum]
    | cons p P ih =>
      simp only [i1RadialLaurentLogSum, i1RadialLogSum, List.map_cons, List.sum_cons,
        eval_mul, eval_C] at ih ⊢
      rw [ih, zpow_add₀ ht.ne', zpow_add₀ ht.ne']
      rw [show Int.ofNat j = (j : ℤ) from rfl,
        show Int.ofNat p.1 = (p.1 : ℤ) from rfl, zpow_natCast, zpow_natCast]
      ring
  induction N with
  | zero => simp [i1RadialLaurentLogSum]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha (A B : List (ℤ × ℝ[X])) : i1RadialLaurentLogSum (A++B) t =
        i1RadialLaurentLogSum A t + i1RadialLaurentLogSum B t := by
      simp only [i1RadialLaurentLogSum, List.map_append, List.sum_append]
    rw [ha, ih, h, Finset.sum_range_succ]
    ring

/-- A meromorphic coefficient times an endpoint word has a finite Laurent-log expansion. -/
theorem i1RadialEndpointExpansion.mul_word {R : ℝ → ℝ} (hR : MeromorphicAt R 0)
    {b a : ℝ} (hb : b ∈ Ioo (0 : ℝ) a) (w : List ℝ) (hw : ∀ r ∈ w, r ∉ Ioo (0 : ℝ) a) :
    i1RadialEndpointExpansion (fun t => R t * i1RadialHyperlog b w t) := by
  obtain ⟨n,f,hf,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hR
  let N := n.natAbs + 1
  obtain ⟨c,hc⟩ := i1RadialAnalyticTaylor hf N
  obtain ⟨P,hP⟩ := exists_i1RadialHyperlog_powerLog hb w hw N
  let T (t : ℝ) := ∑ j ∈ Finset.range N, c j*t^j
  let H := i1RadialHyperlog b w
  let L := i1RadialLogSum P
  have hf0 : f =O[𝓝[>] 0] (fun t : ℝ => t^(0 : ℝ)) := by
    have HT := hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.rpow_zero] using HT.isBigO_one ℝ
  have hF : (fun t => f t*(H t-L t)) =O[𝓝[>] 0] (fun t : ℝ => t^((N : ℝ)-1/2)) := by
    refine (i1RadialEndpoint_weight hf0 hP).trans (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  have hG := i1RadialEndpoint_weight hc (i1RadialLogSum_weighted_bound P)
  rw [show (N : ℝ) + -(1/2) = (N : ℝ)-1/2 by ring] at hG
  have hFG : (fun t => f t*H t - T t*L t) =O[𝓝[>] 0] (fun t : ℝ => t^((N : ℝ)-1/2)) :=
    (hF.add hG).congr_left (fun t => by dsimp [T,L,H]; ring)
  have hz : (fun t : ℝ => t^n) =O[𝓝[>] 0] (fun t : ℝ => t^(n : ℝ)) := by
    simp only [Real.rpow_intCast, isBigO_refl]
  have Hbound := i1RadialEndpoint_weight hz hFG
  have hn : (0 : ℝ) < (n : ℝ)+((N : ℝ)-1/2) := by
    have hn' : -(n.natAbs : ℤ) ≤ n := Int.natCast_natAbs n ▸ neg_abs_le n
    have hn'' : -(n.natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hvan : Tendsto (fun t : ℝ => t^((n : ℝ)+((N : ℝ)-1/2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [eval_one, mul_one] using tendsto_i1RadialPowLog_zero hn 1
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun t ht => show t ≠ 0 from (show 0 < t from ht).ne')
  refine ⟨(List.range N).flatMap (fun j =>
    P.map fun p => (n+Int.ofNat j+Int.ofNat p.1, C (c j)*p.2)), ?_⟩
  apply (Hbound.trans_tendsto hvan).congr'
  filter_upwards [he.filter_mono hfilter, self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  rw [i1RadialLaurentLogSum_shift ht0, ht]
  simp only [sub_zero, smul_eq_mul, H, L, T]
  ring

end QED.ThreeLoopE
