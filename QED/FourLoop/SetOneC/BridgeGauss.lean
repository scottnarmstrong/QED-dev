/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeFlux

/-!
# The integral of the two classes over the triangle at positive momenta

For `0 < K` and `0 < L` the integral of the two classes over the triangle is reduced to two
integrals with simpler integrands (`auxOne`, `auxTwo`), to an integral over the edge
`a + d = 1` (`edgeDens`) and to two logarithms. This file has the pointwise identity
(`divergence_eq`); the integrals are in `BridgeEdge`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The first auxiliary integrand. -/
def auxOne (K L : ℝ) (p : ℝ × ℝ) : ℝ :=
  rootA K p L / (2 * L) * (64 * (K + L - 2) +
    64 * (4 - (K + L) ^ 2) * (p.1 * p.2 * rootA K p L) / (L + K * (p.1 * p.2 * rootA K p L) ^ 2) -
      32 * K * (p.1 * p.2 * rootA K p L))

/-- The second auxiliary integrand. -/
def auxTwo (K L : ℝ) (p : ℝ × ℝ) : ℝ :=
  16 * (2 - K) * (2 - L) * (1 - p.1 - p.2) * rootA K p L ^ 2 /
    (L * (L - K * (p.1 * p.2 * rootA K p L) ^ 2))

/-- The integrand on the edge `a + d = 1`. -/
def edgeDens (K L x : ℝ) : ℝ :=
  (1 - 4 * (x * (1 - x))) * (K * (x * (1 - x)) * rootA K (x, 1 - x) L ^ 2 -
    (K + L) * rootA K (x, 1 - x) L) / L

/-- The vertex class on the triangle in terms of the variable `t = a d q`. -/
theorem vertexDens_eq (K L a d : ℝ) : vertexDens K L (a, d) =
    32 / 3 * vertexNum K L a d (a * d * rootA K (a, d) L) / (coefN d K + a * (1 - a) * L) +
      4 * anglePrim K L (a * d * rootA K (a, d) L) := by
  have e1 : coefN (1 - d) K = coefN d K := by unfold coefN; ring
  have e2 : (1 - a) * (1 - (1 - a)) = a * (1 - a) := by ring
  have t1 : crossT a K L (1 - d) (a * d) = a * d * rootA K (a, d) L := by
    simp only [crossT, rootA, e1]
  have t2 : crossT a K L d (-(a * d)) = -(a * d * rootA K (a, d) L) := by
    simp only [crossT, rootA, neg_sq]
    ring
  have t3 : crossT (1 - a) K L (1 - d) (-(a * d)) = -(a * d * rootA K (a, d) L) := by
    simp only [crossT, rootA, neg_sq, e1, e2]
    ring
  have t4 : crossT (1 - a) K L d (a * d) = a * d * rootA K (a, d) L := by
    simp only [crossT, rootA, e2]
  simp only [vertexDens, crossPrim, t1, t2, t3, t4, e1, e2, anglePrim_neg, crossPoly, vertexNum]
  ring

/-- The first component of the field. -/
def fluxP (K L a d : ℝ) : ℝ :=
  (fluxP0 K L a d (rootA K (a, d) L) + fluxP1 K L a d (rootA K (a, d) L) /
      (L + K * (a * d * rootA K (a, d) L) ^ 2)) / (3 * K * L) -
    12 * K / L * ((1 - a - d) * anglePrim K L (a * d * rootA K (a, d) L))

/-- The second component of the field. -/
def fluxQ (K L a d : ℝ) : ℝ :=
  (fluxQ0 K L a d (rootA K (a, d) L) + fluxQ1 K L a d (rootA K (a, d) L) /
      (L + K * (a * d * rootA K (a, d) L) ^ 2)) / (3 * K * L)

/-- The derivative of the root in the first weight. -/
def rootFst (K L a d : ℝ) : ℝ :=
  rootA K (a, d) L ^ 2 * (2 * K * a * d ^ 2 * rootA K (a, d) L - (1 - 2 * a) * L) /
    (L - K * (a * d * rootA K (a, d) L) ^ 2)

/-- The derivative of the root in the second weight. -/
def rootSnd (K L a d : ℝ) : ℝ :=
  rootA K (a, d) L ^ 2 * (2 * K * a ^ 2 * d * rootA K (a, d) L - (1 - 2 * d) * K) /
    (L - K * (a * d * rootA K (a, d) L) ^ 2)

/-- The derivative of the first component in the first weight. -/
def fluxP' (K L a d : ℝ) : ℝ :=
  (fluxP0x K L a d (rootA K (a, d) L) + fluxP0q K L a d (rootA K (a, d) L) * rootFst K L a d +
    ((fluxP1x K L a d (rootA K (a, d) L) + fluxP1q K L a d (rootA K (a, d) L) * rootFst K L a d) *
      (L + K * (a * d * rootA K (a, d) L) ^ 2) - fluxP1 K L a d (rootA K (a, d) L) *
      (2 * K * (a * d * rootA K (a, d) L) * (d * rootA K (a, d) L + a * d * rootFst K L a d))) /
      (L + K * (a * d * rootA K (a, d) L) ^ 2) ^ 2) / (3 * K * L) -
    12 * K / L * (-anglePrim K L (a * d * rootA K (a, d) L) + (1 - a - d) *
      (angleSlope K L (a * d * rootA K (a, d) L) *
        (d * rootA K (a, d) L + a * d * rootFst K L a d)))

/-- The derivative of the second component in the second weight. -/
def fluxQ' (K L a d : ℝ) : ℝ :=
  (fluxQ0x K L a d (rootA K (a, d) L) + fluxQ0q K L a d (rootA K (a, d) L) * rootSnd K L a d +
    ((fluxQ1x K L a d (rootA K (a, d) L) + fluxQ1q K L a d (rootA K (a, d) L) * rootSnd K L a d) *
      (L + K * (a * d * rootA K (a, d) L) ^ 2) - fluxQ1 K L a d (rootA K (a, d) L) *
      (2 * K * (a * d * rootA K (a, d) L) * (a * rootA K (a, d) L + a * d * rootSnd K L a d))) /
      (L + K * (a * d * rootA K (a, d) L) ^ 2) ^ 2) / (3 * K * L)

section Point

variable {K L : ℝ} (hK : 0 < K) (hL : 0 < L)

section

variable {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d ≤ 1)
include hK hL ha hd had

theorem hasDerivAt_fluxP : HasDerivAt (fun a => fluxP K L a d) (fluxP' K L a d) a := by
  have dq : HasDerivAt (fun a => rootA K (a, d) L) (rootFst K L a d) a :=
    hasDerivAt_rootA_fst hK.le hL ha hd had
  have dt : HasDerivAt (fun a => a * d * rootA K (a, d) L)
      (d * rootA K (a, d) L + a * d * rootFst K L a d) a :=
    (((hasDerivAt_id' a).mul_const d).fun_mul dq).congr_deriv (by ring)
  have dp : HasDerivAt (fun a => L + K * (a * d * rootA K (a, d) L) ^ 2)
      (2 * K * (a * d * rootA K (a, d) L) * (d * rootA K (a, d) L + a * d * rootFst K L a d)) a :=
    (((dt.fun_pow 2).const_mul K).const_add L).congr_deriv (by simp; ring)
  have p0 := (plus_pos hL hK.le (a * d * rootA K (a, d) L)).ne'
  have de : HasDerivAt (fun a => 1 - a - d) (-1) a :=
    ((hasDerivAt_id' a).const_sub 1).sub_const d
  have dA := (hasDerivAt_anglePrim hK.le hL (a * d * rootA K (a, d) L)).comp a dt
  refine ((((hasDerivAt_fluxP0 (K := K) (L := L) (d := d) dq).fun_add
    ((hasDerivAt_fluxP1 (K := K) (L := L) (d := d) dq).fun_div dp p0)).div_const _).fun_sub
      ((de.fun_mul dA).const_mul (12 * K / L))).congr_deriv ?_
  simp only [fluxP', Function.comp_apply]
  ring

theorem hasDerivAt_fluxQ : HasDerivAt (fun d => fluxQ K L a d) (fluxQ' K L a d) d := by
  have dq : HasDerivAt (fun d => rootA K (a, d) L) (rootSnd K L a d) d :=
    hasDerivAt_rootA_snd hK.le hL ha hd had
  have dt : HasDerivAt (fun d => a * d * rootA K (a, d) L)
      (a * rootA K (a, d) L + a * d * rootSnd K L a d) d :=
    (((hasDerivAt_id' d).const_mul a).fun_mul dq).congr_deriv (by ring)
  have dp : HasDerivAt (fun d => L + K * (a * d * rootA K (a, d) L) ^ 2)
      (2 * K * (a * d * rootA K (a, d) L) * (a * rootA K (a, d) L + a * d * rootSnd K L a d)) d :=
    (((dt.fun_pow 2).const_mul K).const_add L).congr_deriv (by simp; ring)
  have p0 := (plus_pos hL hK.le (a * d * rootA K (a, d) L)).ne'
  exact ((hasDerivAt_fluxQ0 (K := K) (L := L) (a := a) dq).fun_add
    ((hasDerivAt_fluxQ1 (K := K) (L := L) (a := a) dq).fun_div dp p0)).div_const _

/-- **The integrand is a divergence**, up to the two auxiliary functions. -/
theorem divergence_eq : 48 * K / L * (densA K L (a, d) / 8 + vertexDens K L (a, d) / 16) +
    auxOne K L (a, d) + auxTwo K L (a, d) = fluxP' K L a d + fluxQ' K L a d := by
  have q0 := rootA_pos hK.le hL ha hd had
  have g0 := gapA_pos hK.le hL ha hd had
  have rel := rootA_eq hK.le hL ha hd had
  have m0 := minus_pos hK.le hL ha hd had
  have p0 := plus_pos hL hK.le (a * d * rootA K (a, d) L)
  have em := rootA_mul_gapA hK.le hL ha hd had
  have D0 : 0 < coefN d K + a * (1 - a) * L := by linarith [den_pos hK.le hL ha hd had]
  have eD : 1 / (coefN d K + a * (1 - a) * L) =
      rootA K (a, d) L / (L + K * (a * d * rootA K (a, d) L) ^ 2) := by
    rw [div_eq_div_iff D0.ne' p0.ne']
    unfold coefN
    linear_combination rel
  have eg : 1 / gapA K (a, d) L =
      rootA K (a, d) L / (L - K * (a * d * rootA K (a, d) L) ^ 2) := by
    rw [← em]
    field_simp
  have key := flux_identity rfl rfl rel
  have v1 : vertexDens K L (a, d) = 32 / 3 * vertexNum K L a d (a * d * rootA K (a, d) L) *
      (rootA K (a, d) L / (L + K * (a * d * rootA K (a, d) L) ^ 2)) +
      4 * anglePrim K L (a * d * rootA K (a, d) L) := by
    rw [vertexDens_eq, ← eD]
    ring
  have v2 : densA K L (a, d) = (1 - a - d) * numerA K a d (rootA K (a, d) L) *
      rootA K (a, d) L * (rootA K (a, d) L / (L - K * (a * d * rootA K (a, d) L) ^ 2)) +
      primA (a, d) (rootA K (a, d) L) := by
    rw [← eg, densA, poleA]
    ring
  rw [v1, v2]
  unfold auxOne auxTwo fluxP' fluxQ' rootFst rootSnd angleSlope numerA primA
  simp only
  generalize rootA K (a, d) L = q at *
  generalize anglePrim K L (a * d * q) = R
  generalize vertexNum K L a d (a * d * q) = V at *
  generalize fluxP0x K L a d q = P0x at *
  generalize fluxP0q K L a d q = P0q at *
  generalize fluxP1x K L a d q = P1x at *
  generalize fluxP1q K L a d q = P1q at *
  generalize fluxP1 K L a d q = P1 at *
  generalize fluxQ0x K L a d q = Q0x at *
  generalize fluxQ0q K L a d q = Q0q at *
  generalize fluxQ1x K L a d q = Q1x at *
  generalize fluxQ1q K L a d q = Q1q at *
  generalize fluxQ1 K L a d q = Q1 at *
  have em' : L - K * (a * d * q) ^ 2 ≠ 0 := m0.ne'
  have ep' : L + K * (a * d * q) ^ 2 ≠ 0 := p0.ne'
  rw [← sub_eq_zero]
  have hK' := hK.ne'
  have hL' := hL.ne'
  have fin : ∀ X N M : ℝ, N = 0 → M ≠ 0 → X * M = N → X = 0 := fun X N M h1 h2 h3 =>
    (mul_eq_zero.1 (h3.trans h1)).resolve_right h2
  refine fin _ _ (3 * K * L * (L - K * (a * d * q) ^ 2) * (L + K * (a * d * q) ^ 2) ^ 2) key
    (by positivity) ?_
  generalize hm : L - K * (a * d * q) ^ 2 = m at *
  generalize hp : L + K * (a * d * q) ^ 2 = p at *
  field_simp
  ring

end

end Point

end

end QED.FourLoop.DressedLoop.Bridge

end
