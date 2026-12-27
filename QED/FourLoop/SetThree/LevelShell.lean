/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongSelf
public import QED.FourLoop.SetThree.WardGamma

/-!
# The one-loop self-energy with its counterterm near the mass shell

* `Loop₁.selfOne_lipschitz`: on the rotated contour the self-energy of one loop at the momentum
  `(E, 0, 0, 0)` differs from its value at `E = m` by at most a constant times `|E - m|`;
* `selfOne_contour`: for the data `Plain` it is the sum of the graph with one photon and its
  counterterm, integrated over the contour;
* `plain_zero`: between the projections `1 + γ⁰` it is at most a constant times `|E - m|`. The
  value zero at `E = m` is the mass condition of order `e²` (`contour_shell`).
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ThreeLoop (noLoopRemainder)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Rows.Step (out back outCt backCt extCt line)

namespace QED.FourLoop.SetThree.Ward

/-! ### The dependence on the energy -/

/-- The difference of two propagators at rest energies `E` and `E'`. -/
theorem epC_rest_sub {m E E' : ℝ} {l : Fin 4 → ℂ} (h : denC m 0 (rest₀ E + l) ≠ 0)
    (h' : denC m 0 (rest₀ E' + l) ≠ 0) : epC m 0 (rest₀ E + l) - epC m 0 (rest₀ E' + l) =
      epC m 0 (rest₀ E + l) * (((E - E' : ℝ) : ℂ) • gamma 0) * epC m 0 (rest₀ E' + l) := by
  have e : ((E - E' : ℝ) : ℂ) • gamma 0 = inv m (rest₀ E' + l) - inv m (rest₀ E + l) := by
    have a := slashC_eq m (rest₀ E) l
    have b := slashC_eq m (rest₀ E') l
    have c : inv m (rest₀ E' + l) - inv m (rest₀ E + l) =
        inv m (rest₀ E') - inv m (rest₀ E) := by
      rw [← sub_eq_zero]
      have := a.symm.trans b
      rw [← sub_eq_zero] at this
      rw [← neg_eq_zero, ← this]
      abel
    rw [c, inv_rest, inv_rest, ofReal_sub, sub_smul]
    abel
  rw [e, mul_sub, sub_mul, (inverse_epC h).1, one_mul, mul_assoc, (inverse_epC h').2, mul_one]

section Lipschitz
variable {ι : Type*} [Fintype ι] (X : Loop₁ ι)

/-- **The self-energy of one loop is Lipschitz at the mass shell.** -/
theorem Loop₁.selfOne_lipschitz (hd : |X.m + X.d| < X.b₀) : ∃ S, 0 ≤ S ∧ ∀ᶠ E in 𝓝 X.m, ∀ i j,
    ‖(X.selfOne (rest₀ E) - X.selfOne (rest₀ X.m)) i j‖ ≤ S * |E - X.m| := by
  obtain ⟨C, hC, h1⟩ := epC_decay X.nonneg X.lt
  obtain ⟨K, hK⟩ := X.tame.shifted
  obtain ⟨G, hG, hg⟩ := entry_bound (gamma 0)
  choose a ha hA using fun i => entry_bound (X.A i)
  choose b hb hB using fun i => entry_bound (X.B i)
  obtain ⟨T, hT, ht⟩ := entry_bound (X.d₁ • gamma 0)
  have hc : ∀ᶠ E in 𝓝 X.m, |E + X.d| < X.b₀ :=
    ((continuous_id.add continuous_const).abs.tendsto X.m).eventually_lt_const hd
  -- the bound of the integrand
  let R := ∑ i, ‖X.c i‖ * (4 * (4 * (a i * (4 * (4 * (C * G) * C))) * b i))
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (by have := ha i; have := hb i; positivity)
  have hK0 : 0 ≤ K := le_trans (integral_nonneg fun x => by positivity) (hK 0).2
  refine ⟨R * K + T, by positivity, ?_⟩
  filter_upwards [hc] with E hE i j
  have el (E' : ℝ) (y : Pt) : rest₀ E' + X.l y = turn (E' + X.d) y := by
    rw [rest₀, Loop₁.l, turn_add, zero_add]
  have dn (E' : ℝ) (h : |E' + X.d| < X.b₀) (y : Pt) : denC X.m 0 (rest₀ E' + X.l y) ≠ 0 := by
    rw [el]; exact den_turn_ne X.nonneg X.lt h.le y
  have dc (E' : ℝ) (h : |E' + X.d| < X.b₀) (k : ι) :
      Dec 0 fun y => X.A k * epC X.m 0 (rest₀ E' + X.l y) * X.B k :=
    ((X.dec h.le 0).const_mul _).mul_const _
  have i1 := X.avg_integrable (dc E hE)
  have i2 := X.avg_integrable (dc X.m hd)
  have hstep : stepValue X.m X.d₁ X.dm (rest₀ E) - stepValue X.m X.d₁ X.dm (rest₀ X.m) =
      ((E - X.m : ℝ) : ℂ) • (X.d₁ • gamma 0) := by
    have hs (E' : ℝ) : slashC (rest₀ E') = -((E' : ℂ) • gamma 0) := by
      simp [slashC, rest₀, turn, Fin.sum_univ_succ, Minkowski.metric]
    simp only [stepValue, hs, ofReal_sub]
    module
  have hint : (X.avg (fun k y => X.A k * epC X.m 0 (rest₀ E + X.l y) * X.B k) -
      X.avg fun k y => X.A k * epC X.m 0 (rest₀ X.m + X.l y) * X.B k) i j =
      ∫ y, ∑ k, (X.D y * X.c k) * (X.A k * (epC X.m 0 (rest₀ E + X.l y) *
        (((E - X.m : ℝ) : ℂ) • gamma 0) * epC X.m 0 (rest₀ X.m + X.l y)) * X.B k) i j := by
    rw [Loop₁.avg, Loop₁.avg, ← matInt_sub i1 i2, matInt, Matrix.of_apply]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub, ← sub_mul, ← mul_sub, epC_rest_sub (dn E hE y) (dn X.m hd y),
      Matrix.smul_apply, smul_eq_mul]
  have hb1 : ‖(X.avg (fun k y => X.A k * epC X.m 0 (rest₀ E + X.l y) * X.B k) -
      X.avg fun k y => X.A k * epC X.m 0 (rest₀ X.m + X.l y) * X.B k) i j‖ ≤
        R * K * |E - X.m| := by
    rw [hint]
    have hbd (y : Pt) : ‖∑ k, (X.D y * X.c k) * (X.A k * (epC X.m 0 (rest₀ E + X.l y) *
        (((E - X.m : ℝ) : ℂ) • gamma 0) * epC X.m 0 (rest₀ X.m + X.l y)) * X.B k) i j‖ ≤
          (R * |E - X.m|) * (‖X.D y‖ * (1 + ‖y + 0‖)⁻¹) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [R, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have b1 (s t : Fin 4) : ‖epC X.m 0 (rest₀ E + X.l y) s t‖ ≤ C := by
        rw [el]
        exact (h1 _ hE.le y s t).trans (mul_le_of_le_one_right hC
          (inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])))
      have b2 (s t : Fin 4) : ‖epC X.m 0 (rest₀ X.m + X.l y) s t‖ ≤ C * (1 + ‖y‖)⁻¹ := by
        rw [el]; exact h1 _ hd.le y s t
      have b3 (s t : Fin 4) : ‖(((E - X.m : ℝ) : ℂ) • gamma 0) s t‖ ≤ |E - X.m| * G := by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg s t) (abs_nonneg _)
      have b4 := norm_mul_le_four (norm_mul_le_four (hA k)
        (norm_mul_le_four (norm_mul_le_four b1 b3) b2)) (hB k) i j
      rw [norm_mul, norm_mul, add_zero]
      refine (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (le_of_eq ?_)
      ring
    refine (norm_integral_le_of_norm_le ((hK 0).1.const_mul _) (.of_forall hbd)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hK 0).2 (by positivity)).trans (le_of_eq ?_)
    ring
  rw [Loop₁.selfOne, Loop₁.selfOne, add_sub_add_comm, hstep, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add hb1 ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (ht i j) (abs_nonneg _)

end Lipschitz

/-! ### The graph with one photon -/

variable {Y : Loop₁ Duo} {X : Params} {D E : Ct}

/-- **The one-loop self-energy with its counterterm is the sum of the integrals over the
contour.** -/
theorem selfOne_contour (hY : Plain Y X E) (p : Fin 4 → ℝ) :
    contourSum X E 1 Y.d p = Y.selfOne (cv p) := by
  have h1 : (1 / I) • contour selfLoop X E (plainPhi X) Y.d p p 0 =
      Y.avg fun i y => Y.A i * epC Y.m 0 (cv p + Y.l y) * Y.B i := by
    have hk (y : Pt) : (1 / I * I ^ 1 : ℂ) •
        (⟨1, 1, ![out 0, back 0]⟩ : LineGraph).ker X E (fun _ => .scalar (lightFun X)) 0
          (fun _ => Y.l y) p p 0 =
        ∑ i, (Y.D y * Y.c i) • (Y.A i * epC Y.m 0 (cv p + Y.l y) * Y.B i) := by
      rw [ker_plain ![out 0, back 0] (c := (I * X.e) ^ 2 * (1 / I))
        (fun i => gamma i.2 * epC X.m 0 (cv p + Y.l y) * gamma i.1)
        (fun i => by line_word ![(false, ![true])])]
      simp only [hY.mass, hY.left, hY.right, hY.factor, hY.photon, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hI : (1 / I : ℂ) = -I := by simp
      rw [loopFactor, pairUnit, hI]
      unit_ring
    refine Matrix.ext fun s t => ?_
    have e := (volume_preserving_funUnique (Fin 1) Pt).symm.integral_comp
      (MeasurableEquiv.funUnique (Fin 1) Pt).symm.measurableEmbedding fun ℓ : Fin 1 → Pt =>
        (⟨1, 1, ![out 0, back 0]⟩ : LineGraph).ker X E (fun _ => .scalar (lightFun X)) 0
          (shiftPt I (fun _ => Y.d) ℓ) p p 0 s t
    change 1 / I * (I ^ 1 * ∫ ℓ : Fin 1 → Pt, (⟨1, 1, ![out 0, back 0]⟩ : LineGraph).ker X E
      (fun _ => .scalar (lightFun X)) 0 (shiftPt I (fun _ => Y.d) ℓ) p p 0 s t) = ∫ y, _
    refine (congrArg (fun z : ℂ => 1 / I * (I ^ 1 * z)) e.symm).trans ?_
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact congrFun (congrFun (hk y) s) t
  have h2 : (1 / I) • contour (selfTree 0) X E (plainPhi X) Y.d p p 0 =
      stepValue Y.m Y.d₁ Y.dm (cv p) := by
    rw [contour_tree 0 Y.d 0, loop_tree, hY.mass, hY.kinetic, hY.scalar, stepValue, slashC_cv,
      ct₂, ctₘ]
    push_cast
    rfl
  rw [contourSum, selfList, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_cons, List.sum_nil, add_zero, h1, h2, Loop₁.selfOne, add_comm]

/-- **The mass condition of order `e²` near the shell**, between the projections on the spinors at
rest. -/
theorem plain_zero (h : Physical X) (hd : lower X D) (hY : Plain Y X D) {β : ℝ} (hβ : 0 < β)
    (h1 : β < X.mγ / 2 / X.m) (h2 : 2 * β < 2) (hY' : Y.d = -(X.m * β)) :
    ∃ S : ℝ, ∀ᶠ E in 𝓝 X.m, ∀ i j,
      ‖(Y.selfOne (rest₀ E) * (1 + gamma 0)) i j‖ ≤ S * |E - X.m| ∧
        ‖((1 + gamma 0) * Y.selfOne (rest₀ E)) i j‖ ≤ S * |E - X.m| := by
  have hm := h.hm
  have hYm := hY.mass
  -- the same data with a bound of the energies that contains the shell
  let Z : Loop₁ Duo := { Y with
    b₀ := X.m * (1 - β / 2)
    nonneg := mul_nonneg hm.le (by linarith)
    lt := by rw [hYm]; nlinarith }
  have hZ : |Z.m + Z.d| < Z.b₀ := by
    change |Y.m + Y.d| < X.m * (1 - β / 2)
    rw [hYm, hY', abs_lt]
    constructor <;> nlinarith
  obtain ⟨S, hS, hl⟩ := Z.selfOne_lipschitz hZ
  replace hl : ∀ᶠ E in 𝓝 X.m, ∀ i j,
      ‖(Y.selfOne (rest₀ E) - Y.selfOne (rest₀ X.m)) i j‖ ≤ S * |E - X.m| := by
    rw [← hYm]; exact hl
  have hrest : cv (restMomentum X.m) = rest₀ X.m := by
    funext μ
    fin_cases μ <;> simp [cv, rest₀, turn, restMomentum] <;> rfl
  have hY2 : Plain Y X (noLoopRemainder D (dressedLineShare X D).1) := by
    refine { hY with current := ?_, kinetic := ?_, scalar := ?_ }
    · exact hY.current.trans (by simp [ct₁, noLoopRemainder, Graded.Counterterms.withLevel])
    · exact hY.kinetic.trans (by simp [ct₂, noLoopRemainder, Graded.Counterterms.withLevel])
    · exact hY.scalar.trans (by simp [ctₘ, noLoopRemainder, Graded.Counterterms.withLevel])
  obtain ⟨a, ha⟩ := (contour_shell h hd (share_onShell h hd) hβ h1 h2 one_le_two).self_of_nhds
    (by simp [Minkowski.dot, restMomentum, Fin.sum_univ_succ, Minkowski.metric]; ring)
  rw [← hY', selfOne_contour hY2, hrest] at ha
  have hg : gamma 0 * gamma 0 = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]
  have z1 : Y.selfOne (rest₀ X.m) * (1 + gamma 0) = 0 := by
    rw [ha, smul_mul_assoc, inv_rest_mul X.m X.m (by rw [mul_add, hg, mul_one, add_comm])]
    simp
  have z2 : (1 + gamma 0) * Y.selfOne (rest₀ X.m) = 0 := by
    rw [ha, mul_smul_comm, mul_inv_rest X.m X.m (by rw [add_mul, hg, one_mul, add_comm])]
    simp
  obtain ⟨G, hG, hg'⟩ := entry_bound ((1 : Mat) + gamma 0)
  refine ⟨4 * (S * G), ?_⟩
  filter_upwards [hl] with E hE i j
  constructor
  · rw [← sub_zero (Y.selfOne (rest₀ E) * _), ← z1, ← sub_mul]
    exact (norm_mul_le_four hE hg' i j).trans (le_of_eq (by ring))
  · rw [← sub_zero (_ * Y.selfOne (rest₀ E)), ← z2, ← mul_sub]
    exact (norm_mul_le_four hg' hE i j).trans (le_of_eq (by ring))

end QED.FourLoop.SetThree.Ward

end
