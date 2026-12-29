/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.GaussianLimit
import QED.DimReg.FormalTraceList

/-!
# The pointwise limit of the integrand

`tendsto_scaledIntegrand`: for fixed positive lengths the integrand of a word at the scale `τ` tends
to `limitIntegrand`.

The mean of the trace is a sum over the pairings of the lines. The factor of a pair is
`innerPairing / τ ^ 2` plus a part that has a limit. If one expands the product over the pairs, a
term with `J` as the set of the singular factors has the power
`2 * (hardLineCount - hardPhotonCount - J.card)` of `τ`. This power is not negative by
`card_innerPairs_le`, so in the limit only the terms with the largest number of singular factors are
left.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The trace of a fixed list of letters converges when its scalar products converge. -/
private theorem tendsto_letterTrace {V : Type*} {l : Filter ℝ} (d : ℝ)
    {B : ℝ → V → V → ℝ} {B₀ : V → V → ℝ}
    (hB : ∀ x y, Tendsto (fun τ => B τ x y) l (𝓝 (B₀ x y))) (w : List (Letter V)) :
    Tendsto (fun τ => FormalTrace.letterTrace d (B τ) w) l
      (𝓝 (FormalTrace.letterTrace d B₀ w)) := by
  have hp (a b : Letter V) : Tendsto (fun τ => FormalTrace.pairing d (B τ) a b) l
      (𝓝 (FormalTrace.pairing d B₀ a b)) := by
    cases a <;> cases b
    · exact hB _ _
    all_goals exact tendsto_const_nhds
  induction w using FormalTrace.word_induction with
  | h0 =>
    simp only [FormalTrace.letterTrace_nil]
    exact tendsto_const_nhds
  | h a w ih =>
    simp only [FormalTrace.letterTrace]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (tendsto_const_nhds.mul (hp a w[j])).mul (ih _ ?_)
    rw [FormalTrace.length_joined, List.length_eraseIdx_of_lt j.isLt]
    have hj := j.isLt
    omega

/-- Evaluating the expansion of a fixed word preserves pointwise convergence on its letter lists. -/
private theorem tendsto_ev_over {V : Type*} {l : Filter ℝ} {m : ℝ → V → ℝ} {m₀ : V → ℝ}
    (w : List (Factor V)) {f : ℝ → List (Letter ℝ) → ℝ} {f₀ : List (Letter ℝ) → ℝ}
    (hf : ∀ a : List (Letter V), Tendsto (fun τ => f τ (a.map (Letter.on (m τ)))) l
      (𝓝 (f₀ (a.map (Letter.on m₀))))) :
    Tendsto (fun τ => FormalTrace.ev (f τ) 1 (w.map (Factor.over (m τ)))) l
      (𝓝 (FormalTrace.ev f₀ 1 (w.map (Factor.over m₀)))) := by
  induction w generalizing f f₀ with
  | nil => simpa only [List.map_nil, FormalTrace.ev_nil] using hf []
  | cons z w ih =>
    cases z with
    | site z =>
      simp only [List.map_cons, Factor.over, FormalTrace.ev_site]
      exact ih (fun a => hf (z :: a))
    | prop x =>
      simp only [List.map_cons, Factor.over, FormalTrace.ev_prop, one_mul]
      exact ih (fun a => (hf a).sub (hf (.vec x :: a)))

/-- A fixed word with varying real vector values has a trace limit under pointwise convergence. -/
private theorem tendsto_wordTrace_over {V : Type*} {l : Filter ℝ} (d : ℝ)
    {m : ℝ → V → ℝ} {m₀ : V → ℝ} (hm : ∀ x, Tendsto (fun τ => m τ x) l (𝓝 (m₀ x)))
    (w : List (Factor V)) :
    Tendsto (fun τ => wordTrace d traceForm 1 (w.map (Factor.over (m τ)))) l
      (𝓝 (wordTrace d traceForm 1 (w.map (Factor.over m₀)))) := by
  simp only [FormalTrace.wordTrace_eq_ev]
  apply tendsto_ev_over
  intro a
  have heq (b : V → ℝ) :
      FormalTrace.letterTrace d traceForm (a.map (Letter.on b)) =
        FormalTrace.letterTrace d (fun x y => traceForm (b x) (b y)) a :=
    (FormalTrace.letterTrace_on d b a (fun _ _ _ _ => rfl)).symm
  simp only [heq]
  exact tendsto_letterTrace d (fun x y => ((hm x).mul (hm y)).neg) a

/-- Mark the varying vector at each unpaired line by its index and keep the fixed vectors as reals.
-/
private def traceTemplate (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) : List (Factor (Fin (lineCount v) ⊕ ℝ)) :=
  F.map (Factor.over Sum.inr) ++
    (List.ofFn fun k : Fin v.length =>
      (if h : k.val < lineCount v then
        [if σ ⟨k.val, h⟩ = ⟨k.val, h⟩ then .prop (.inl ⟨k.val, h⟩)
          else .site (.idx (2 + 4 + (min (⟨k.val, h⟩ : Fin (lineCount v)) (σ ⟨k.val, h⟩)).val))]
        else []) ++ (pointFactors pr ki (v.get k)).map (Factor.over Sum.inr)).reverse.flatten

/-- Evaluating the marked vectors gives the word with the prescribed line means. -/
private theorem traceTemplate_map (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (m : ℕ → ℝ) :
    (traceTemplate v F pr ki σ).map (Factor.over (Sum.elim (fun e : Fin (lineCount v) => m e) id)) =
      F ++ wordFactorsWithMeans v pr ki m σ := by
  let eval := Factor.over (Sum.elim (fun e : Fin (lineCount v) => m e) id)
  have hconstant (L : List (Factor ℝ)) : (L.map (Factor.over Sum.inr)).map eval = L := by
    induction L with
    | nil => rfl
    | cons z L ih =>
      have hz : eval (Factor.over Sum.inr z) = z := by rcases z with (x | q) | x <;> rfl
      simp only [List.map_cons, hz, ih]
  unfold traceTemplate wordFactorsWithMeans
  change List.map eval _ = _
  rw [List.map_append, hconstant, List.map_flatten, List.map_reverse, List.map_ofFn]
  refine congrArg (fun l : List (List (Factor ℝ)) => F ++ l.reverse.flatten) ?_
  refine congrArg List.ofFn ?_
  funext k
  rw [Function.comp_apply, List.map_append, hconstant]
  by_cases h : k.val < lineCount v
  · simp only [dite_eq_left h]
    split_ifs <;> rfl
  · simp only [dite_eq_right h, List.map_nil]

/-- At unit external momentum the numerator uses exactly the line mean. -/
private theorem wordFactors_eq_wordFactorsWithMeans (v : PhotonWord) (pr ki : Letter ℝ) (u : Times)
    (r : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) :
    wordFactors v pr ki u 1 r σ =
      wordFactorsWithMeans v pr ki (fun e => if h : e <
          lineCount v then lineMean v u r ⟨e, h⟩ else 0) σ := by
  unfold wordFactors wordFactorsWithMeans
  refine congrArg (fun l : List (List (Factor ℝ)) => l.reverse.flatten) ?_
  refine congrArg List.ofFn ?_
  funext k
  by_cases h : k.val < lineCount v
  · simp only [dite_eq_left h, lineNumerator, one_mul]
  · simp only [dite_eq_right h]

/-- If the means converge, the trace converges to the trace in `limitIntegrand`. -/
private theorem tendsto_trace_of_means (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (s : Fin (lineCount v) → ℝ)
    (hmean : ∀ e : Fin (lineCount v), Tendsto (fun τ =>
      lineMean v (rescaledTimes true S τ t) (scaledLengths S v τ s) e) (𝓝[>] 0)
      (𝓝 (leadingMean S v t s e)))
    (σ : Equiv.Perm (Fin (lineCount v))) :
    Tendsto (fun τ => wordTrace d traceForm 1 (F ++ wordFactors v pr ki
      (rescaledTimes true S τ t) 1 (scaledLengths S v τ s) σ)) (𝓝[>] 0)
      (𝓝 (wordTrace d traceForm 1 (F ++ wordFactorsWithMeans v pr ki (leadingMean S v t s)
        σ))) := by
  let m (τ : ℝ) : Fin (lineCount v) ⊕ ℝ → ℝ :=
    Sum.elim (lineMean v (rescaledTimes true S τ t) (scaledLengths S v τ s)) id
  let m₀ : Fin (lineCount v) ⊕ ℝ → ℝ := Sum.elim (fun e : Fin (lineCount v) =>
    leadingMean S v t s e) id
  have hm (x : Fin (lineCount v) ⊕ ℝ) : Tendsto (fun τ => m τ x) (𝓝[>] 0) (𝓝 (m₀ x)) := by
    cases x with
    | inl e => exact hmean e
    | inr x => exact tendsto_const_nhds
  have hmap (τ : ℝ) : (traceTemplate v F pr ki σ).map (Factor.over (m τ)) =
      F ++ wordFactors v pr ki (rescaledTimes true S τ t) 1 (scaledLengths S v τ s) σ := by
    rw [wordFactors_eq_wordFactorsWithMeans]
    simpa only [dite_eq_left (Fin.isLt _), m] using
      traceTemplate_map v F pr ki σ
        (fun e => if h : e < lineCount v then lineMean v (rescaledTimes true S τ t)
          (scaledLengths S v τ s) ⟨e, h⟩ else 0)
  simpa only [hmap, show (traceTemplate v F pr ki σ).map (Factor.over m₀) =
    F ++ wordFactorsWithMeans v pr ki (leadingMean S v t s) σ from traceTemplate_map v F pr ki σ
        (leadingMean S v t s)] using
    tendsto_wordTrace_over d hm (traceTemplate v F pr ki σ)

/-- The scale is positive along the right-hand neighborhood filter. -/
private theorem eventually_scale_pos : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ :=
  eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))

/-- Each choice of singular pairs uses up two powers of the scale per pair. -/
private theorem scale_pair_term {ι : Type*} {τ : ℝ} (hτ : 0 < τ)
    (h f : ℕ) (J : Finset ι) (a : ι → ℝ) (b : ℝ) :
    τ ^ (2 * ((f : ℝ) - h)) * ((∏ e ∈ J, a e / τ ^ 2) * b) =
      τ ^ (2 * ((f : ℝ) - (J.card + h : ℕ))) * ((∏ e ∈ J, a e) * b) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, ← pow_mul]
  calc
    _ = (τ ^ (2 * ((f : ℝ) - h)) / τ ^ (2 * J.card)) * ((∏ e ∈ J, a e) * b) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      have hexponent : 2 * ((f : ℝ) - h) - ((2 * J.card : ℕ) : ℝ) =
          2 * ((f : ℝ) - (J.card + h : ℕ)) := by push_cast; ring
      rw [← Real.rpow_natCast τ (2 * J.card), ← Real.rpow_sub hτ, hexponent]

/-- A nonnegative scale exponent gives one at equality of the counts and zero at strict inequality.
-/
private theorem tendsto_count_power {k f : ℕ} (hk : k ≤ f) :
    Tendsto (fun τ : ℝ => τ ^ (2 * ((f : ℝ) - k))) (𝓝[>] 0)
      (𝓝 (if k = f then (1 : ℝ) else 0)) := by
  by_cases heq : k = f
  · subst k
    simp only [sub_self, mul_zero, Real.rpow_zero]
    exact tendsto_const_nhds
  · have hlt : (k : ℝ) < f := by exact_mod_cast lt_of_le_of_ne hk heq
    have hpos : 0 < 2 * ((f : ℝ) - k) := mul_pos (by norm_num) (sub_pos.mpr hlt)
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [ite_eq_right heq] using hid.rpow_const_nhds_zero hpos

/-- An expanded term has a limit supported on equality of the counts. -/
private theorem tendsto_scaled_pair_term {ι : Type*} [DecidableEq ι] (pairs J : Finset ι)
    (h f : ℕ) (a : ι → ℝ) {b : ℝ → ι → ℝ} {b₀ : ι → ℝ}
    (hcount : (∀ e ∈ J, a e ≠ 0) → J.card + h ≤ f)
    (hb : ∀ e ∈ pairs, Tendsto (fun τ => b τ e) (𝓝[>] 0) (𝓝 (b₀ e))) :
    Tendsto (fun τ : ℝ => τ ^ (2 * ((f : ℝ) - h)) *
      ((∏ e ∈ J, a e / τ ^ 2) * (∏ e ∈ pairs \ J, b τ e))) (𝓝[>] 0)
      (𝓝 (if J.card + h = f then (∏ e ∈ J, a e) * (∏ e ∈ pairs \ J, b₀ e) else 0)) := by
  have hnormal : Tendsto (fun τ : ℝ => τ ^ (2 * ((f : ℝ) - (J.card + h : ℕ))) *
      ((∏ e ∈ J, a e) * (∏ e ∈ pairs \ J, b τ e))) (𝓝[>] 0)
      (𝓝 (if J.card + h = f then (∏ e ∈ J, a e) * (∏ e ∈ pairs \ J, b₀ e) else 0)) := by
    by_cases hn : ∀ e ∈ J, a e ≠ 0
    · have hprod := tendsto_finsetProd (pairs \ J) fun e he => hb e (Finset.mem_sdiff.mp he).1
      have ht := (tendsto_count_power (hcount hn)).mul
        ((tendsto_const_nhds (x := ∏ e ∈ J, a e)).mul hprod)
      by_cases he : J.card + h = f
      · simpa only [ite_eq_left he, one_mul] using ht
      · simpa only [ite_eq_right he, zero_mul] using ht
    · push Not at hn
      obtain ⟨e, he, ha⟩ := hn
      have hzero : (∏ e ∈ J, a e) = 0 := Finset.prod_eq_zero he ha
      simp only [hzero, zero_mul, mul_zero, ite_self]
      exact tendsto_const_nhds
  apply hnormal.congr'
  filter_upwards [eventually_scale_pos] with τ hτ
  exact (scale_pair_term hτ h f J a _).symm

/-- Expanding over subsets of pairs gives a finite sum whose limit keeps the critical subsets. -/
private theorem tendsto_scaled_pair_prod {ι : Type*} [DecidableEq ι] (pairs : Finset ι)
    (h f : ℕ) (a : ι → ℝ) {b : ℝ → ι → ℝ} {b₀ : ι → ℝ}
    (hcount : ∀ J ⊆ pairs, (∀ e ∈ J, a e ≠ 0) → J.card + h ≤ f)
    (hb : ∀ e ∈ pairs, Tendsto (fun τ => b τ e) (𝓝[>] 0) (𝓝 (b₀ e))) :
    Tendsto (fun τ : ℝ => τ ^ (2 * ((f : ℝ) - h)) * (∏ e ∈ pairs, (a e / τ ^ 2 + b τ e)))
      (𝓝[>] 0) (𝓝 (∑ J ∈ pairs.powerset.filter (fun J => J.card + h = f),
        (∏ e ∈ J, a e) * (∏ e ∈ pairs \ J, b₀ e))) := by
  rw [Finset.sum_filter]
  have hsum := tendsto_finsetSum pairs.powerset fun J hJ =>
    tendsto_scaled_pair_term pairs J h f a (hcount J (Finset.mem_powerset.mp hJ)) hb
  simpa only [← Finset.mul_sum, ← Finset.prod_add] using hsum

/-- The scaled mean of the trace converges by the limits of the pairings and of the means and by
`card_innerPairs_le`. -/
private theorem tendsto_scaled_traceMoment (S : Finset Photon) (v : PhotonWord)
    (hv : IsClosedCovered v) (d : ℝ) (t : Times) (ht : t ∈ orth Photon) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (s : Fin (lineCount v) → ℝ) (hs : AllNonneg s) :
    Tendsto (fun τ : ℝ => τ ^ (2 * ((hardLineCount S v : ℝ) - hardPhotonCount S v)) *
      traceMoment v d F pr ki (rescaledTimes true S τ t) 1 (scaledLengths S v τ s)) (𝓝[>] 0)
      (𝓝 (∑ σ ∈ pairings (lineCount v), ∑ J ∈ (Finset.univ.filter fun e : Fin (lineCount v) => e <
        σ e).powerset.filter
          (fun J => J.card + hardPhotonCount S v = hardLineCount S v),
        (∏ e ∈ J, innerPairing S v t s e (σ e) / 2) *
          (∏ e ∈ (Finset.univ.filter fun e : Fin (lineCount v) => e < σ e) \ J,
            outerPairing S v t s e (σ e) / 2) *
          wordTrace d traceForm 1 (F ++ wordFactorsWithMeans v pr ki (leadingMean S v t s)
              σ))) := by
  obtain ⟨_, _, hpair, hmean, _⟩ := tendsto_scaled_gaussian S v t ht s hs
  unfold traceMoment
  simp_rw [Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
  refine tendsto_finsetSum _ fun σ hσ => ?_
  refine Tendsto.mul ?_ (tendsto_trace_of_means S v d t F pr ki s hmean σ)
  let pairs := Finset.univ.filter fun e : Fin (lineCount v) => e < σ e
  let a (e : Fin (lineCount v)) : ℝ := innerPairing S v t s e (σ e) / 2
  let b (τ : ℝ) (e : Fin (lineCount v)) : ℝ :=
    (gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e)
      (lineVector v (σ e)) -
      innerPairing S v t s e (σ e) / τ ^ 2) / 2
  let b₀ (e : Fin (lineCount v)) : ℝ := outerPairing S v t s e (σ e) / 2
  have hcount (J : Finset (Fin (lineCount v))) (hJ : J ⊆ pairs) (ha : ∀ e ∈ J, a e ≠ 0) :
      J.card + hardPhotonCount S v ≤ hardLineCount S v :=
    (card_innerPairs_le S v hv t ht s hs σ hσ J hJ (fun e he hz =>
      ha e he (by simp only [a, hz, zero_div]))).1
  have hb (e : Fin (lineCount v)) (_he : e ∈ pairs) :
      Tendsto (fun τ => b τ e) (𝓝[>] 0) (𝓝 (b₀ e)) := (hpair e (σ e)).div_const 2
  refine (tendsto_scaled_pair_prod pairs (hardPhotonCount S v) (hardLineCount S v) a hcount
      hb).congr fun τ => ?_
  rw [← Finset.prod_filter]
  refine congrArg (fun x : ℝ => τ ^ (2 * ((hardLineCount S v : ℝ) - hardPhotonCount S v)) * x) ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [a, b, div_eq_mul_inv]
  ring

/-- Rescaling the times of the hard photons contributes two powers per hard photon. -/
private theorem prod_rescaledTimes (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (t : Times) :
    (∏ i ∈ photonsOf v, rescaledTimes true S τ t i) =
      (∏ i ∈ photonsOf v, t i) * τ ^ (2 * hardPhotonCount S v) := by
  calc
    _ = ∏ i ∈ photonsOf v, t i * (if i ∈ S then τ ^ 2 else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [rescaledTimes, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, ← pow_mul,
        Finset.filter_mem_eq_inter, Finset.inter_comm (photonsOf v) S, hardPhotonCount]

/-- Dilation of the hard lengths contributes two powers per hard line. -/
private theorem prod_hard_lines (S : Finset Photon) (v : PhotonWord) (τ : ℝ) :
    (∏ e : Fin (lineCount v), if IsHardLine S v e then τ ^ 2 else 1) =
      τ ^ (2 * hardLineCount S v) := by
  rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, hardLineCount]

/-- The powers from the determinant, from `scaleWeight` and from the change of variables combine at
positive scale. -/
private theorem gaussian_scale_power {τ : ℝ} (hτ : 0 < τ) (h f : ℕ) (d : ℝ)
    {D : ℝ} (hD : 0 ≤ D) :
    τ ^ ((h : ℝ) * (d - 4)) * τ ^ (2 * h) * τ ^ (2 * f) * (D * τ ^ (2 * h)) ^ (-d / 2) =
      τ ^ (2 * ((f : ℝ) - h)) * D ^ (-d / 2) := by
  rw [Real.mul_rpow hD (pow_nonneg hτ.le _)]
  calc
    _ = (τ ^ ((h : ℝ) * (d - 4)) * τ ^ (2 * h) * τ ^ (2 * f) *
        (τ ^ (2 * h)) ^ (-d / 2)) * D ^ (-d / 2) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast τ (2 * h), ← Real.rpow_natCast τ (2 * f)]
      push_cast
      rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
      congr 2
      ring

/-- The determinant divided by the scale power of the hard photon directions. -/
private def regularDet (S : Finset Photon) (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (τ : ℝ) : ℝ :=
  (gram v (rescaledTimes true S τ t) (scaledLengths S v τ s)).det / τ ^ (2 * hardPhotonCount S v)

/-- The weight and sign after placing the explicit scale power with the mean of the trace. -/
private def regularWeight (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (s : Fin (lineCount v) → ℝ) (τ : ℝ) : ℝ :=
  (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v *
    ((regularDet S v t s τ) ^ (-d / 2) * Real.exp
      (-exponent v (rescaledTimes true S τ t) (scaledLengths S v τ s)))

/-- Near zero, the integrand is the regular weight times the scaled mean of the trace. -/
private theorem scaledIntegrand_eq (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (s : Fin (lineCount v) → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hD : 0 ≤ regularDet S v t s τ) :
    scaledIntegrand S v d t F pr ki τ s = regularWeight S v d t s τ *
      (τ ^ (2 * ((hardLineCount S v : ℝ) - hardPhotonCount S v)) *
        traceMoment v d F pr ki (rescaledTimes true S τ t) 1 (scaledLengths S v τ s)) := by
  have hdet : regularDet S v t s τ * τ ^ (2 * hardPhotonCount S v) =
      (gram v (rescaledTimes true S τ t) (scaledLengths S v τ s)).det :=
    div_mul_cancel₀ _ (pow_ne_zero _ hτ.ne')
  have hstrip : scaleWeight true d τ S (photonsOf v) = τ ^ ((hardPhotonCount S v : ℝ) * (d - 4)) :=
      rfl
  unfold scaledIntegrand gaussianWeight regularWeight
  simp only [one_pow, sub_self, mul_zero, zero_add, one_mul]
  rw [hstrip, prod_rescaledTimes, prod_hard_lines, ← hdet]
  let E := Real.exp (-exponent v (rescaledTimes true S τ t) (scaledLengths S v τ s))
  let M := traceMoment v d F pr ki (rescaledTimes true S τ t) 1 (scaledLengths S v τ s)
  calc
    _ = (τ ^ ((hardPhotonCount S v : ℝ) * (d - 4)) * τ ^ (2 * hardPhotonCount S v) *
        τ ^ (2 * hardLineCount S v) *
        (regularDet S v t s τ * τ ^ (2 * hardPhotonCount S v)) ^ (-d / 2)) *
        ((∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v * E * M) := by ring
    _ = _ := by
      rw [gaussian_scale_power hτ (hardPhotonCount S v) (hardLineCount S v) d hD]
      ring

/-- **The pointwise limit of the integrand** at positive lengths. -/
theorem tendsto_scaledIntegrand (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (d : ℝ) (t : Times) (ht : t ∈ orth Photon) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (s : Fin (lineCount v) → ℝ) (hs : s ∈ orth (Fin (lineCount v))) :
    Tendsto (fun τ => scaledIntegrand S v d t F pr ki τ s) (𝓝[>] 0)
        (𝓝 (limitIntegrand S v d t F pr ki s)) := by
  have hs' : AllNonneg s := fun e => ((mem_orth.mp hs) e).le
  obtain ⟨hpos, hdet, _, _, hQ⟩ := tendsto_scaled_gaussian S v t ht s hs'
  have hpow := hdet.rpow_const (p := -d / 2) (Or.inl hpos.ne')
  have hweight := (tendsto_const_nhds (x := (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v)).mul
    (hpow.mul hQ.neg.rexp)
  unfold limitIntegrand
  refine (hweight.mul (tendsto_scaled_traceMoment S v hv d t ht F pr ki s hs')).congr' ?_
  filter_upwards [eventually_scale_pos, hdet.eventually_const_lt hpos] with τ hτ hD
  exact (scaledIntegrand_eq S v d t F pr ki s hτ hD.le).symm

end

end QED.FourLoop.GroupV.Word

end
