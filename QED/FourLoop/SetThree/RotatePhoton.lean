/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateFlow

/-!
# The class of photon functions for the rotation

`Tilt.fast`: a photon line `metric Φ + k k Ψ` with `Fast 2 Φ` and `Fast 3 Ψ` decays on the path like
four propagator powers of its momentum. The exponents may be put on two classes of lines with the
same row.

Members of the class, for physical parameters: the regulated photon (`fast_photC`), the metric part
of the renormalized photon (`fast_gain`), and its longitudinal part (`fast_gauge`). A pole of
order two is also a member (`fast_double`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.WickModel (Params)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainPilot.KS (Physical)
open QED.OrderNine
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

variable {g : ℝ} {n : ℕ} {Φ Ψ : ℝ → ℂ → ℂ}

theorem Fast.mono {k : ℕ} (h : Fast n g Φ) (hk : k ≤ n) : Fast k g Φ :=
  fun i hi => h i (hi.trans hk)

theorem Fast.add (h : Fast n g Φ) (h' : Fast n g Ψ) : Fast n g fun ε s => Φ ε s + Ψ ε s :=
  fun i hi => by simpa only [mul_add] using (h i hi).add (h' i hi)

theorem Fast.mul_mild (h : Fast n g Φ) (h' : Mild g Ψ) : Fast n g fun ε s => Φ ε s * Ψ ε s :=
  fun i hi => by simpa only [mul_assoc] using (h i hi).mul h'

theorem Fast.const_mul (h : Fast n g Φ) (z : ℂ) : Fast n g fun ε s => z * Φ ε s := by
  simpa only [mul_comm z] using h.mul_mild (Mild.const z)

theorem Fast.zero : Fast n g fun _ _ => 0 := fun i _ => by
  simpa only [mul_zero] using Mild.const (g := g) 0

theorem Fast.mul {k : ℕ} (h : Fast n g Φ) (h' : Fast k g Ψ) :
    Fast (n + k) g fun ε s => Φ ε s * Ψ ε s := fun i hi => by
  have := (h (min i n) (min_le_right _ _)).mul (h' (i - min i n) (by omega))
  convert this using 3 with ε s
  rw [mul_mul_mul_comm, ← pow_add]
  congr 2
  omega

/-- A photon function times a power of a denominator is bounded and holomorphic. -/
theorem Fast.den (h : Fast n g Φ) (M : ℝ) :
    Mild g fun ε s => (s + (M : ℂ) ^ 2 - (ε : ℂ) * I) ^ n * Φ ε s := by
  have hs (k : ℕ) (hk : k ≤ n) : Mild g fun ε s => (s ^ k * Φ ε s) *
      (((M : ℂ) ^ 2 - (ε : ℂ) * I) ^ (n - k) * (n.choose k : ℂ)) :=
    (h k hk).mul (Mild.of_eps (f := fun ε : ℝ => ((M : ℂ) ^ 2 - (ε : ℂ) * I) ^ (n - k) *
      (n.choose k : ℂ)) (by fun_prop))
  have key : ∀ S : Finset ℕ, (∀ k ∈ S, k ≤ n) → Mild g fun ε s => ∑ k ∈ S, (s ^ k * Φ ε s) *
      (((M : ℂ) ^ 2 - (ε : ℂ) * I) ^ (n - k) * (n.choose k : ℂ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using Mild.const (g := g) 0
    | insert k S hk ih =>
      intro hS
      simp only [Finset.sum_insert hk]
      exact (hs k (hS k (Finset.mem_insert_self k S))).add
        (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))
  convert key (Finset.range (n + 1)) (fun k hk => Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    using 3 with ε s
  rw [add_sub_assoc, add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The photon line on the path -/

section Path

variable {Ω : Type*} [TopologicalSpace Ω] {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e : Fin m → ℕ}
  {R : Route Ω} {j j' : Fin m} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} {M : ℝ}

theorem Tilt.fast_aux (hq : Ray R a j r q) (hs : Safe R r q M) (hΦ : Fast n (M ^ 2) Φ)
    {N : (Fin 4 → ℂ) → ℂ} (hN : Continuous N)
    (H : Tilt R a e fun ω w => N (lc r (q ω) w) * ((denC M (R.ε ω) (lc r (q ω) w))⁻¹) ^ n) :
    Tilt R a e fun ω w => N (lc r (q ω) w) *
      Φ (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) := by
  have hc (ω : Ω) : Continuous (lc r (q ω)) := (differentiable_lc r (q ω)).continuous
  have T := H.mul (Tilt.mild hq hs (hΦ.den M))
  rw [add_zero] at T
  have key (ω : Ω) (w : CLoops) (h : denC M (R.ε ω) (lc r (q ω) w) ≠ 0) :
      N (lc r (q ω) w) * Φ (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) =
        N (lc r (q ω) w) * ((denC M (R.ε ω) (lc r (q ω) w))⁻¹) ^ n *
          ((dotC (lc r (q ω) w) (lc r (q ω) w) + (M : ℂ) ^ 2 - (R.ε ω : ℂ) * I) ^ n *
            Φ (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w))) := by
    change _ = _ * (denC M (R.ε ω) (lc r (q ω) w) ^ n * _)
    rw [mul_assoc, ← mul_assoc (_ ^ n) (_ ^ n), ← mul_pow, inv_mul_cancel₀ h, one_pow, one_mul]
  refine T.congr (fun ω => ?_) (fun ω hω h τ v z hz => ?_) fun ω τ v =>
    key ω _ (hs.flat_ne ω τ v)
  · have h0 : Measurable (Φ (R.ε ω)) := by simpa using (hΦ 0 (Nat.zero_le n)).meas (R.ε ω)
    exact (hN.comp (hc ω)).measurable.mul
      (h0.comp ((differentiable_dotC.continuous).comp (hc ω)).measurable)
  · filter_upwards [((continuous_denC _ _).comp (hc ω)).continuousAt.eventually_ne
        (hs.ne hω hz τ v)] with w e1
    exact key ω w e1

/-- **A covariant photon line** has the exponent four on the path, which may be divided between two
classes with the same row. -/
theorem Tilt.photonFun (hq : Ray R a j r q) (hq' : Ray R a j' r q) (hs : Safe R r q M)
    {A : PhotonFun} (hA : A.Decays (M ^ 2)) (s t : Fin 4) :
    Tilt R a (Pi.single j 2 + Pi.single j' 2) fun ω w =>
      A.tensor (R.ε ω) (lc r (q ω) w) s t := by
  have h1 := Tilt.inv hq hs
  have h2 := Tilt.inv hq' hs
  have hl (ν : Fin 4) : Tilt R a (Pi.single j 1) fun ω w => lowerC (lc r (q ω) w) ν *
      (denC M (R.ε ω) (lc r (q ω) w))⁻¹ := by
    simpa only [zero_add, lowerC] using
      Tilt.affine hq hs 0 fun κ => (Minkowski.metric ν κ : ℂ)
  have hlc (ν : Fin 4) : Continuous fun k : Fin 4 → ℂ => lowerC k ν := by unfold lowerC; fun_prop
  refine Tilt.add ?_ ?_
  · refine Tilt.fast_aux (N := fun _ => (Minkowski.metric s t : ℂ)) hq hs hA.1 continuous_const ?_
    simpa only [pow_two] using (h1.mul h2).const_mul (Minkowski.metric s t : ℂ)
  · refine Tilt.fast_aux (N := fun k => lowerC k s * lowerC k t) hq hs hA.2
      ((hlc s).mul (hlc t)) ?_
    have := ((hl s).mul (hl t)).mul h2
    rw [← Pi.single_add] at this
    convert this using 3 with ω w
    ring

end Path

/-! ### Members of the class -/

/-- Equality where a denominator with a mass above the bound does not vanish is enough. -/
theorem mild_congr_den {M N : ℝ} (hM : g < M ^ 2) (hN : g < N ^ 2) (h : Mild g Φ)
    (hm : ∀ ε, Measurable (Ψ ε)) (he : ∀ (ε : ℝ) (s : ℂ), s + (M : ℂ) ^ 2 - (ε : ℂ) * I ≠ 0 →
      s + (N : ℂ) ^ 2 - (ε : ℂ) * I ≠ 0 → Ψ ε s = Φ ε s) : Mild g Ψ := by
  have ne {K : ℝ} (hK : g < K ^ 2) (ε : ℝ) (s : ℂ) (hs : 0 < ε ∧ s.im ≤ 0 ∨ -g ≤ s.re) :
      s + (K : ℂ) ^ 2 - (ε : ℂ) * I ≠ 0 := by
    intro h0
    rcases hs with ⟨hε, hs⟩ | hs
    · have := congrArg Complex.im h0
      simp [← ofReal_pow] at this
      linarith
    · have := congrArg Complex.re h0
      simp [← ofReal_pow] at this
      linarith
  have e (ε : ℝ) (s : ℂ) (hs : 0 < ε ∧ s.im ≤ 0 ∨ -g ≤ s.re) : Ψ ε s = Φ ε s :=
    he ε s (ne hM ε s hs) (ne hN ε s hs)
  have hc (K ε : ℝ) : Continuous fun s : ℂ => s + (K : ℂ) ^ 2 - (ε : ℂ) * I := by fun_prop
  refine ⟨hm, fun ε h0 h1 s hs => ?_, fun ε h0 h1 => ?_, ?_, ?_⟩
  · have hs' := hs.imp (⟨h0, ·⟩ : s.im ≤ 0 → 0 < ε ∧ s.im ≤ 0) id
    refine (h.diff ε h0 h1 s hs).congr_of_eventuallyEq ?_
    filter_upwards [(hc M ε).continuousAt.eventually_ne (ne hM ε s hs'),
      (hc N ε).continuousAt.eventually_ne (ne hN ε s hs')] with s' h2 h3 using he ε s' h2 h3
  · obtain ⟨K, hK⟩ := h.bdd ε h0 h1
    exact ⟨K, fun s hs => by rw [e ε s (hs.imp (⟨h0, ·⟩) id)]; exact hK s hs⟩
  · obtain ⟨K, hK⟩ := h.flat
    exact ⟨K, fun ε h0 h1 s hs => by rw [e ε s (.inr hs)]; exact hK ε h0 h1 s hs⟩
  · exact h.cont.congr fun x hx => e x.1 x.2 (.inr hx.2)

variable {X : Params}

/-- **The regulated photon** is in the class. -/
theorem fast_photC (h : Physical X) : Fast 2 ((X.mγ / 2) ^ 2) (photC X) := by
  have h1 := quarter_photon h
  have h2 := h1.trans (pow_lt_pow_left₀ h.hL h.hγ.le two_ne_zero)
  intro i hi
  have hm (ε : ℝ) : Measurable fun s : ℂ => s ^ i * photC X ε s := by unfold photC; fun_prop
  have key (i : ℕ) (Φ₁ Φ₂ : ℝ → ℂ → ℂ) (h3 : Mild ((X.mγ / 2) ^ 2) fun ε s =>
      ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2) * (Φ₁ ε s * Φ₂ ε s))
      (hm : ∀ ε, Measurable fun s : ℂ => s ^ i * photC X ε s)
      (h4 : ∀ ε s, Φ₁ ε s * Φ₂ ε s = s ^ i * ((s + (X.mγ : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ *
        (s + (X.Λ : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹)) :
      Mild ((X.mγ / 2) ^ 2) fun ε s => s ^ i * photC X ε s := by
    refine mild_congr_den h1 h2 h3 hm fun ε s h5 h6 => ?_
    rw [h4, photC, inv_sub_inv h5 h6]
    field_simp
    ring
  have hr1 := Mild.ratio h1
  have hr2 := Mild.ratio h2
  have hp1 := Mild.pole h1
  have hp2 := Mild.pole h2
  interval_cases i
  · exact key 0 _ _ ((Mild.const _).mul (hp1.mul hp2)) hm fun ε s => by ring
  · exact key 1 _ _ ((Mild.const _).mul (hr1.mul hp2)) hm fun ε s => by ring
  · exact key 2 _ _ ((Mild.const _).mul (hr1.mul hr2)) hm fun ε s => by ring

/-- **The metric part of the renormalized photon** is in the class. -/
theorem fast_gain (h : Physical X) (D : Ct) :
    Fast 2 ((X.mγ / 2) ^ 2) fun ε s => photC X ε s * gainC X D ε s :=
  (fast_photC h).mul_mild (mild_gainC h D)

/-- **The longitudinal part of the renormalized photon** is in the class. -/
theorem fast_gauge (h : Physical X) (D : Ct) :
    Fast 3 ((X.mγ / 2) ^ 2) fun ε s => photC X ε s ^ 2 * transC X D ε s := by
  have := (((fast_photC h).mul (fast_photC h)).mul_mild (mild_transC h D)).mono
    (k := 3) (by norm_num)
  simpa only [pow_two] using this

/-- A pole of order two is in the class. -/
theorem fast_double {M : ℝ} (hM : g < M ^ 2) :
    Fast 2 g fun ε s => ((s + (M : ℂ) ^ 2 - (ε : ℂ) * I) ^ 2)⁻¹ := by
  have h1 : Fast 1 g fun ε s => (s + (M : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ := fun i hi => by
    interval_cases i
    · simpa only [pow_zero, one_mul] using Mild.pole hM
    · simpa only [pow_one] using Mild.ratio hM
  simpa only [← pow_two, inv_pow] using h1.mul h1

/-- A photon line without longitudinal part. -/
theorem PhotonFun.decays_scalar (h : Fast 2 g Φ) : (PhotonFun.scalar Φ).Decays g := ⟨h, Fast.zero⟩

/-- A longitudinal photon line. -/
theorem PhotonFun.decays_long (h : Fast 3 g Ψ) :
    (PhotonFun.mk (fun _ _ => 0) Ψ).Decays g := ⟨Fast.zero, h⟩

end QED.FourLoop.SetThree

end
