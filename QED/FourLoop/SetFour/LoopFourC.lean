/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRestB

/-!
# Group IV(c): the closed loop of the graphs

In the graphs of IV(c) the external photon and three photons are attached to the closed loop, and
nothing else. So the loop depends only on the order `i` of the three photons, not on the place of
the additional photon or of the counterterm on the open line.

* `fourE`: the loop at the momentum transfer `Δ` with propagators of mass `M`;
* `ringE_chordC`, `ringE_currentC`, `ringE_massC`: it is the loop of every graph of IV(c);
* `fourE_scale`: the loop of mass `M` in units of `M`;
* `fourSoft`, `hasDerivAt_fourE`: its derivative in the momentum transfer at zero.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.ChainPilot.Mixed (basis Linear)
open QED.ChainPilot.Marked (Rule)
open QED.FourLoop.InnerLight (propAt sqC)

namespace QED.FourLoop.LoopC

open QED.FourLoop.Ring QED.FourLoop.LoopB

/-! ### The loop -/

/-- The momenta of the three photons which leave the loop, at the momentum transfer `Δ`. -/
def threeE (Δ k₁ k₃ : Fin 4 → ℂ) : Fin 3 → Fin 4 → ℂ := ![k₁, k₃ - k₁, Δ - k₃]

/-- **The loop of the graphs of IV(c)** with the photons in the order `i`, at the momentum transfer
`Δ`. The propagators have the mass `M` and the denominators `q² + s`. -/
noncomputable def fourE (i : Fin 6) (M : ℝ) (s : ℂ) (Δ k₁ k₃ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u : Fin 4) : ℂ :=
  let r := fun j => threeE Δ k₁ k₃ (source i j)
  trace (gammaE u * propAt M s (L - (r 0 + r 1 + r 2)) *
    (gammaE (a (source i 0)) * propAt M s (L - (r 1 + r 2))) *
    (gammaE (a (source i 1)) * propAt M s (L - r 2)) *
    (gammaE (a (source i 2)) * propAt M s L))

private theorem ringProd_four (N S : Fin 4 → Mat) :
    ringProd N S = N 0 * S 0 * (N 1 * S 1) * (N 2 * S 2) * (N 3 * S 3) := by
  simp [ringProd, List.ofFn_succ, Matrix.mul_assoc]

private theorem flow_away {w l : ℕ} (k : Fin w → Linear l) (x : Fin w) :
    ruleFlow k (.gauge (away x)) = -k x := by
  change Fin.addCases (motive := fun _ => Linear l) (fun j => -k j) k (x.castAdd w) = -k x
  exact Fin.addCases_left x

private theorem trace_four {w l : ℕ} (e : Fin 3 → Fin w) (k : Fin w → Linear l) (q : Fin l)
    (i : Fin 6) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ) (z : Fin l → Fin 4 → ℂ) (d : Fin (w + w) → Fin 4)
    (u : Fin 4) {k₁ k₃ : Fin 4 → ℂ} {a : Fin 3 → Fin 4}
    (hk : ∀ j, formE Δ 0 z (k (e j)) = threeE Δ k₁ k₃ j)
    (ha : ∀ j, d ((e j).castAdd w) = a j) :
    (ringProd (fun j => siteE u d (loopFour e i j)) fun j => propAt M s (formE Δ 0 z
      (basis (.inl q) + ∑ t, if j < t then ruleFlow k (loopFour e i t) else 0))).trace =
        fourE i M s Δ k₁ k₃ (z q) a u := by
  have hf (j : Fin 3) : formE Δ 0 z (ruleFlow k (loopFour e i j.succ)) =
      -threeE Δ k₁ k₃ (source i j) := by
    rw [← hk, ← map_neg]
    congr 1
    fin_cases j <;> exact flow_away k _
  have hs (j : Fin 3) : siteE u d (loopFour e i j.succ) = gammaE (a (source i j)) := by
    rw [← ha]
    fin_cases j <;> rfl
  have h1 := hf 0
  have h2 := hf 1
  have h3 := hf 2
  have g1 := hs 0
  have g2 := hs 1
  have g3 := hs 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2 h3 g1 g2 g3
  change formE Δ 0 z (ruleFlow k (loopFour e i 3)) = _ at h3
  change siteE u d (loopFour e i 3) = _ at g3
  rw [ringProd_four, g1, g2, g3]
  simp only [Fin.sum_univ_four, map_add, formE_loop, fourE]
  simp only [show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
    show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
    show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
    show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
    ite_true, ite_false, map_zero, h1, h2, h3, zero_add, add_zero]
  congr 6 <;> abel

/-- **The loop of the graphs without counterterm.** -/
theorem ringE_chordC (i : Fin 6) (c : Fin 8) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ)
    (z : Fin 4 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) (ν u : Fin 4) :
    ringE (chordC i c) M s Δ z (endsFour a ν) u =
      fourE i M s Δ (z 0) (z 0 + z 1) (z 2) a u := by
  refine trace_four Fin.castSucc threeAndOne 2 i M s Δ z (endsFour a ν) u (fun j => ?_) fun j => ?_
  · fin_cases j <;>
      simp [threeAndOne, threeE, map_sub, formE_loop, formE_in, formE_out, sub_sub]
  · fin_cases j <;> rfl

private theorem trace_three (i : Fin 6) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ)
    (z : Fin 3 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u : Fin 4) :
    (ringProd (fun j => siteE u (Fin.append a a) (loopFour id i j)) fun j =>
      propAt M s (formE Δ 0 z (basis (.inl 2) + ∑ t, if j < t then
        ruleFlow threeMomenta (loopFour id i t) else 0))).trace =
          fourE i M s Δ (z 0) (z 0 + z 1) (z 2) a u := by
  refine trace_four id threeMomenta 2 i M s Δ z (Fin.append a a) u (fun j => ?_) fun j => ?_
  · fin_cases j <;>
      simp [threeMomenta, threeE, map_sub, formE_loop, formE_in, formE_out, sub_sub]
  · exact Fin.append_left ..

/-- **The loop of the graphs with a vertex counterterm.** -/
theorem ringE_currentC (i : Fin 6) (v : Fin 3) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ)
    (z : Fin 3 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ringE (currentC i v) M s Δ z (Fin.append a a) u =
      fourE i M s Δ (z 0) (z 0 + z 1) (z 2) a u := trace_three i M s Δ z a u

/-- **The loop of the graphs with a counterterm on a line.** -/
theorem ringE_massC (i : Fin 6) (v : Fin 2) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ)
    (z : Fin 3 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ringE (massC i v) M s Δ z (Fin.append a a) u =
      fourE i M s Δ (z 0) (z 0 + z 1) (z 2) a u := trace_three i M s Δ z a u

/-! ### The mass of the loop as unit -/

/-- A propagator of mass `M` in units of `M`. -/
theorem propAt_scale {M : ℝ} (hM : M ≠ 0) (v : Fin 4 → ℂ) :
    propAt M (massAt M 0) v = (M : ℂ)⁻¹ • propAt 1 (massAt 1 0) ((M : ℂ)⁻¹ • v) := by
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  have h1 : sqC ((M : ℂ)⁻¹ • v) + massAt 1 0 = (M : ℂ)⁻¹ ^ 2 * (sqC v + massAt M 0) := by
    simp only [sqC, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, massAt]
    push_cast
    field_simp
    ring
  have h2 : numE 1 ((M : ℂ)⁻¹ • v) = (M : ℂ)⁻¹ • numE M v := by
    have h : slashE ((M : ℂ)⁻¹ • v) = (M : ℂ)⁻¹ • slashE v := by
      simp only [slashE, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rw [numE, numE, h, smul_sub, smul_smul, inv_mul_cancel₀ hM', ofReal_one]
  rw [propAt, propAt, h1, h2, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

/-- **The loop of mass `M` in units of `M`.** -/
theorem fourE_scale (i : Fin 6) {M : ℝ} (hM : M ≠ 0) (Δ k₁ k₃ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u : Fin 4) : fourE i M (massAt M 0) Δ k₁ k₃ L a u = (M : ℂ)⁻¹ ^ 4 *
      fourE i 1 (massAt 1 0) ((M : ℂ)⁻¹ • Δ) ((M : ℂ)⁻¹ • k₁) ((M : ℂ)⁻¹ • k₃) ((M : ℂ)⁻¹ • L)
        a u := by
  have h (j : Fin 3) : threeE ((M : ℂ)⁻¹ • Δ) ((M : ℂ)⁻¹ • k₁) ((M : ℂ)⁻¹ • k₃) j =
      (M : ℂ)⁻¹ • threeE Δ k₁ k₃ j := by
    fin_cases j <;> simp [threeE, smul_sub]
  simp only [fourE, h, ← smul_add, ← smul_sub, propAt_scale hM, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### The derivative in the momentum transfer -/

/-- The derivative of the loop of mass `M` in the component `ρ` of the momentum transfer, at zero
momentum transfer and Euclidean momenta. -/
noncomputable def fourSoft (i : Fin 6) (M : ℝ) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ℂ := (M : ℂ)⁻¹ ^ 5 * softRing (currentC i 0)
      ![M⁻¹ • k₁, M⁻¹ • k₃ - M⁻¹ • k₁, M⁻¹ • L] (Fin.append a a) u ρ

theorem castE_smul (c : ℝ) (k : E4) : castE (c • k) = (c : ℂ) • castE k := by
  funext μ
  simp [castE]

theorem castE_sub (k l : E4) : castE (k - l) = castE k - castE l := by
  funext μ
  simp [castE]

/-- **The derivative of the loop** in the momentum transfer at zero. -/
theorem hasDerivAt_fourE (i : Fin 6) {M : ℝ} (hM : M ≠ 0) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : HasDerivAt (fun t : ℝ => fourE i M (massAt M 0) (castE (t • Pi.single ρ 1))
      (castE k₁) (castE k₃) (castE L) a u) (fourSoft i M k₁ k₃ L a u ρ) 0 := by
  set z : Fin 3 → E4 := ![M⁻¹ • k₁, M⁻¹ • k₃ - M⁻¹ • k₁, M⁻¹ • L] with hz
  have h := hasDerivAt_ringE (currentC i 0) z (Fin.append a a) u ρ
  have e (t : ℝ) : fourE i M (massAt M 0) (castE (t • Pi.single ρ 1)) (castE k₁) (castE k₃)
      (castE L) a u = (M : ℂ)⁻¹ ^ 4 * ringE (currentC i 0) 1 (massAt 1 0)
        (castE ((M⁻¹ * t) • Pi.single ρ 1)) (fun j => castE (z j)) (Fin.append a a) u := by
    rw [ringE_currentC, fourE_scale i hM]
    have h1 : castE (z 0) + castE (z 1) = castE (M⁻¹ • k₃) := by
      simp [hz, castE_sub]
    rw [h1, mul_smul, castE_smul M⁻¹ (t • _)]
    simp [hz, castE_smul]
  simp only [e]
  have h0 : HasDerivAt (fun t : ℝ => M⁻¹ * t) M⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul M⁻¹
  have h' : HasDerivAt (fun t : ℝ => ringE (currentC i 0) 1 (massAt 1 0) (castE (t • Pi.single ρ 1))
      (fun j => castE (z j)) (Fin.append a a) u) (softRing (currentC i 0) z (Fin.append a a) u ρ)
        (M⁻¹ * 0) := by
    rw [mul_zero]
    exact h
  refine ((h'.scomp (0 : ℝ) h0).const_mul ((M : ℂ)⁻¹ ^ 4)).congr_deriv ?_
  rw [fourSoft, ← hz, Complex.real_smul]
  push_cast
  ring

end QED.FourLoop.LoopC

end
