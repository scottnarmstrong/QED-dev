/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumOuter
public import QED.FourLoop.SetOneC.NumOuterEnds
public import QED.FourLoop.SetOneC.NumSystem
public import QED.FourLoop.SetOneC.NumConst
public import QED.FourLoop.SetOneC.NumFlow
public import QED.FourLoop.SetOneC.NumFlow
public import QED.FourLoop.SetOneC.NumFlow
public import QED.FourLoop.SetOneC.NumFlow
public import QED.Quadrature.BoundaryDerivative

/-!
# Group I(c), decimals: the first-order system

`systemStatement`: the fifteen outer functions satisfy the first-order system of `NumSystem` for
all `K > 0`. `system_of_innerDerivs` derives it from the derivatives of the inner functions off
the diagonal, `innerDerivs` proves these.

The derivative of an outer function is the integral of the `K`-derivative of its integrand. By the
relations between the integrands this is a combination of the integrands and of the `L`-derivative
of a function which vanishes at both ends. The integral of `E - J(L) / 2` occurs in the
combinations; it is zero (`has_Zero`), since its derivative is zero and it tends to zero for
`K → 0`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Outer

open QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K : ℝ}

/-! ### Integrals with values -/

/-- The integral over `(0, ∞)` exists and has the value `v`. -/
def Has (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ ∫ L in Ioi (0 : ℝ), f L = v

theorem Has.add {f g : ℝ → ℝ} {v w : ℝ} (h : Has f v) (h' : Has g w) :
    Has (fun L => f L + g L) (v + w) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

theorem Has.mul_left {f : ℝ → ℝ} {v : ℝ} (h : Has f v) (c : ℝ) :
    Has (fun L => c * f L) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

/-- **The integral of a relation**: the primitive contributes nothing. -/
theorem relation {F comb cert : ℝ → ℝ} {v : ℝ} (hc : Small cert) (hf : Has comb v)
    (hd : ∀ L, 0 < L → K ≠ L → DifferentiableAt ℝ cert L)
    (H : IntegrableOn (fun L => comb L + deriv cert L) (Ioi 0) ∧
      HasDerivAt F (∫ L in Ioi (0 : ℝ), (comb L + deriv cert L)) K) : HasDerivAt F v K := by
  have hi : IntegrableOn (deriv cert) (Ioi 0) :=
    (H.1.sub hf.1).congr (Eventually.of_forall fun L => by simp)
  have h0 := QED.Quadrature.Boundary.integral_deriv_off_point (p := K) hc.cont
    (fun L hL hne => (hd L hL hne.symm).hasDerivAt) hi hc.zero hc.far
  refine H.2.congr_deriv ?_
  rw [integral_add hf.1 hi, h0, hf.2]
  ring

theorem has_One : Has (intOne K) (1 / 4) := Const.integral_inv_sq

theorem has_J : Has (intJ K) (2 * log 2) := Const.integral_loopJ_div

section

variable (hK : 0 < K)

include hK

omit hK in
theorem has_K : Has (intK K) (loopJ K * (1 / 4)) := by
  have h := (has_One (K := K)).mul_left (loopJ K)
  have e : intK K = fun L => loopJ K * intOne K L := funext fun L => (mul_one_div _ _).symm
  rwa [e]

theorem has_E : Has (intE K) (outE K) := ⟨integrable_e hK.le, rfl⟩
theorem has_N2 : Has (intN2 K) (outN2 K) := ⟨integrable_n2 hK.le, rfl⟩
theorem has_N1 : Has (intN1 K) (outN1 K) := ⟨integrable_n1 hK.le, rfl⟩
theorem has_NL : Has (intNL K) (outNl K) := ⟨integrable_nl hK.le, rfl⟩
theorem has_U0 : Has (intU0 K) (outU0 K) := ⟨integrable_u0 hK.le, rfl⟩
theorem has_U1 : Has (intU1 K) (outU1 K) := ⟨integrable_u1 hK.le, rfl⟩
theorem has_V0 : Has (intV0 K) (outV0 K) := ⟨integrable_v0 hK.le, rfl⟩
theorem has_V1 : Has (intV1 K) (outV1 K) := ⟨integrable_v1 hK.le, rfl⟩
theorem has_F : Has (intF K) (outF K) := ⟨integrable_f hK.le, rfl⟩
theorem has_QL : Has (intQL K) (outQl K) := ⟨integrable_ql hK.le, rfl⟩
theorem has_X : Has (intX K) (outXx K) := ⟨integrable_xx hK, rfl⟩
theorem has_Q0 : Has (intQ0 K) (outQ0 K) := ⟨integrable_q0 hK.le, rfl⟩
theorem has_B0 : Has (intB0 K) (outB0 K) := ⟨integrable_b0 hK.le, rfl⟩
theorem has_S : Has (intS K) (outSg K) := ⟨integrable_sg hK.le, rfl⟩

end

/-! ### The integral of `E - J(L) / 2` -/

section

variable (hK : 0 < K) (hD : ∀ x L : ℝ, 0 < x → 0 < L → x ≠ L → InnerDerivs x L)

include hK hD

/-- **The integral of `E - J(L) / 2` is zero.** -/
theorem has_Zero : Has (intZero K) 0 := by
  refine ⟨integrable_zero hK.le, ?_⟩
  set Z : ℝ → ℝ := fun x => ∫ L in Ioi (0 : ℝ), intZero x L with hZ
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Z 0 x := fun x hx => by
    have hz : Has (combZero x) 0 :=
      ⟨integrableOn_zero, integral_zero _ _⟩
    exact relation (small_certZero hx) hz
      (fun L hL hne => (relZero hx hL hne (hD x L hx hL hne)).1)
      (hasDerivAt_outZero hx hD fun L hL hne => (relZero hx hL hne (hD x L hx hL hne)).2)
  have hc : ∀ x ∈ Ioi (0 : ℝ), Z K = Z x := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hK hx
  have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), |Z K| ≤ 2 * (15 * ratio 1 * (2 + 1 / 4)) * x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    rw [hc x hx.1]
    refine (outer_le fun L hL => bound_zero hx.1.le hx.2.le hL).trans_eq ?_
    ring
  have ht : Tendsto (fun x : ℝ => 2 * (15 * ratio 1 * (2 + 1 / 4)) * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using near_id.const_mul (2 * (15 * ratio 1 * (2 + 1 / 4)))
  exact abs_nonpos_iff.1 (ge_of_tendsto ht hb)

/-! ### The rows of the system -/

/-- Row 0 of the system. -/
theorem row_J : HasDerivAt loopJ (sysRow K (outer K) 0) K := by
  refine (hD K (K + 1) hK (by linarith) (by linarith)).KJ.congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val, derJ]
  ring

/-- Row 1 of the system. -/
theorem row_E : HasDerivAt outE (sysRow K (outer K) 1) K := by
  have h : Has (combE K) _ :=
    (has_N2 hK).mul_left (-1/(2*K))
  refine (relation (small_certE hK) h (fun L hL hne => (relE hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outE hK hD fun L hL hne =>
      (relE hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]

/-- Row 2 of the system. -/
theorem row_N2 : HasDerivAt outN2 (sysRow K (outer K) 2) K := by
  have h : Has (combN2 K) _ :=
    (((has_One.mul_left (-24/((K + 4)*(K + 16)))).add (has_J.mul_left (4/(K*(K + 4)*(K +
    16))))).add ((has_N2 hK).mul_left (-2*(K + 10)/((K + 4)*(K + 16))))).add ((has_E hK).mul_left
    (2*(K ^ 2 + 6*K - 4)/(K*(K + 4)*(K + 16))))
  refine (relation (small_certN2 hK) h (fun L hL hne => (relN2 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outN2 hK hD fun L hL hne =>
      (relN2 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 3 of the system. -/
theorem row_N1 : HasDerivAt outN1 (sysRow K (outer K) 3) K := by
  have h : Has (combN1 K) _ :=
    ((has_J.mul_left (2/(3*K))).add ((has_N2 hK).mul_left (-(K - 8)/(3*K)))).add ((has_E
    hK).mul_left (2*(K - 2)/(3*K)))
  refine (relation (small_certN1 hK) h (fun L hL hne => (relN1 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outN1 hK hD fun L hL hne =>
      (relN1 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 4 of the system. -/
theorem row_NL : HasDerivAt outNl (sysRow K (outer K) 4) K := by
  have h : Has (combNL K) _ :=
    has_K.mul_left (4)
  refine (relation (small_certNL hK) h (fun L hL hne => (relNL hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outNl hK hD fun L hL hne =>
      (relNL hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp

/-- Row 5 of the system. -/
theorem row_U0 : HasDerivAt outU0 (sysRow K (outer K) 5) K := by
  have h : Has (combU0 K) _ :=
    ((((((has_V1 hK).mul_left (-3/(K*(K + 4)))).add ((has_N1 hK).mul_left (-3/(K*(K + 4))))).add
    ((has_U0 hK).mul_left (-1/(K + 4)))).add ((has_E hK).mul_left (6/(K + 4)))).add ((has_U1
    hK).mul_left (6/(K + 4)))).add ((has_Zero hK hD).mul_left (2/(K*(K + 4))))
  refine (relation (small_certU0 hK) h (fun L hL hne => (relU0 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outU0 hK hD fun L hL hne =>
      (relU0 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 6 of the system. -/
theorem row_U1 : HasDerivAt outU1 (sysRow K (outer K) 6) K := by
  have h : Has (combU1 K) _ :=
    (((((((((has_F hK).mul_left (3/(2*K*(K + 4)*(K + 16)))).add (has_J.mul_left ((K - 8)/(K*(K +
    4)*(K + 16))))).add ((has_N1 hK).mul_left (-15/(K*(K + 4)*(K + 16))))).add ((has_U1
    hK).mul_left (-(K ^ 2 - 30*K + 32)/(K*(K + 4)*(K + 16))))).add ((has_U0 hK).mul_left (-(7*K -
    8)/(K*(K + 4)*(K + 16))))).add ((has_E hK).mul_left (4*(5*K - 4)/(K*(K + 4)*(K + 16))))).add
    ((has_V0 hK).mul_left (3/(2*K*(K + 4)*(K + 16))))).add ((has_Zero hK hD).mul_left (12/(K*(K +
    4)*(K + 16))))).add ((has_V1 hK).mul_left (3*(K - 12)/(2*K*(K + 4)*(K + 16))))
  refine (relation (small_certU1 hK) h (fun L hL hne => (relU1 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outU1 hK hD fun L hL hne =>
      (relU1 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 7 of the system. -/
theorem row_V0 : HasDerivAt outV0 (sysRow K (outer K) 7) K := by
  have h : Has (combV0 K) _ :=
    ((has_E hK).mul_left (4)).add ((has_U1 hK).mul_left (4))
  refine (relation (small_certV0 hK) h (fun L hL hne => (relV0 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outV0 hK hD fun L hL hne =>
      (relV0 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]

/-- Row 8 of the system. -/
theorem row_V1 : HasDerivAt outV1 (sysRow K (outer K) 8) K := by
  have h : Has (combV1 K) _ :=
    (((((((((has_F hK).mul_left ((K - 8)/(K*(K + 4)*(K + 16)))).add (has_J.mul_left (-24/((K +
    4)*(K + 16))))).add ((has_N1 hK).mul_left (-16*(K + 1)/(K*(K + 4)*(K + 16))))).add ((has_U1
    hK).mul_left (48*K/((K + 4)*(K + 16))))).add ((has_U0 hK).mul_left (-6*(K - 4)/((K + 4)*(K +
    16))))).add ((has_E hK).mul_left (24*(K + 2)/((K + 4)*(K + 16))))).add ((has_V0 hK).mul_left
    ((K - 8)/(K*(K + 4)*(K + 16))))).add ((has_Zero hK hD).mul_left (12/((K + 4)*(K + 16))))).add
    ((has_V1 hK).mul_left ((K - 26)/((K + 4)*(K + 16))))
  refine (relation (small_certV1 hK) h (fun L hL hne => (relV1 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outV1 hK hD fun L hL hne =>
      (relV1 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 9 of the system. -/
theorem row_F : HasDerivAt outF (sysRow K (outer K) 9) K := by
  have h : Has (combF K) _ :=
    (((has_U1 hK).mul_left (-8)).add ((has_U0 hK).mul_left (2))).add ((has_V1 hK).mul_left (-1))
  refine (relation small_certF h (fun L hL hne => (relF hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outF hK hD fun L hL hne =>
      (relF hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 10 of the system. -/
theorem row_QL : HasDerivAt outQl (sysRow K (outer K) 10) K := by
  have h : Has (combQL K) _ :=
    ((((((((has_N1 hK).mul_left (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2))).add ((has_NL hK).mul_left (1/(K
    ^ 2*(K + 4))))).add ((has_U1 hK).mul_left (4*(K - 2)/(K*(K + 4) ^ 2)))).add ((has_QL
    hK).mul_left (-2*(K + 3)/(K*(K + 4))))).add ((has_U0 hK).mul_left (4/(K*(K + 4) ^ 2)))).add
    ((has_E hK).mul_left (4*(K - 2)/(K*(K + 4) ^ 2)))).add ((has_Zero hK hD).mul_left (-8/(K ^
    2*(K + 4) ^ 2)))).add ((has_V1 hK).mul_left (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)))
  refine (relation (small_certQL hK) h (fun L hL hne => (relQL hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outQl hK hD fun L hL hne =>
      (relQL hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 11 of the system. -/
theorem row_X : HasDerivAt outXx (sysRow K (outer K) 11) K := by
  have h : Has (combX K) _ :=
    ((((((((((has_N1 hK).mul_left (4*(K - 1)/(K ^ 2*(K + 4)))).add ((has_X hK).mul_left (-(K +
    2)/(K*(K + 4))))).add ((has_NL hK).mul_left (-1/K ^ 2))).add ((has_U1 hK).mul_left (-2*(K -
    12)/(K*(K + 4))))).add ((has_QL hK).mul_left (4/K))).add ((has_U0 hK).mul_left (-6/(K*(K +
    4))))).add ((has_E hK).mul_left (-2*(K - 12)/(K*(K + 4))))).add ((has_V0 hK).mul_left (-1/(K
    ^ 2*(K + 4))))).add ((has_Zero hK hD).mul_left (-2*(K - 4)/(K ^ 2*(K + 4))))).add ((has_V1
    hK).mul_left (4*(K - 1)/(K ^ 2*(K + 4))))
  refine (relation (small_certX hK) h (fun L hL hne => (relX hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outXx hK hD fun L hL hne =>
      (relX hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 12 of the system. -/
theorem row_Q0 : HasDerivAt outQ0 (sysRow K (outer K) 12) K := by
  have h : Has (combQ0 K) _ :=
    ((((((((((((((has_F hK).mul_left (-1/(2*K ^ 2*(K + 4) ^ 2))).add ((has_Q0 hK).mul_left (-2*(K
    + 1)/(K*(K + 4))))).add (has_J.mul_left (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)))).add ((has_N2
    hK).mul_left ((K + 16)/(6*K ^ 2*(K + 4))))).add ((has_N1 hK).mul_left (-(7*K + 16)/(K ^ 2*(K
    + 4) ^ 3)))).add ((has_NL hK).mul_left (-2/(K ^ 2*(K + 4) ^ 2)))).add ((has_U1 hK).mul_left
    (6/(K + 4) ^ 3))).add (has_K.mul_left (2/(K*(K + 4))))).add ((has_QL hK).mul_left (1/(K*(K +
    4))))).add ((has_U0 hK).mul_left (4/(K*(K + 4) ^ 3)))).add ((has_E hK).mul_left (-(K ^ 3 -
    24*K ^ 2 - 24*K + 64)/(3*K ^ 2*(K + 4) ^ 3)))).add ((has_V0 hK).mul_left (-1/(2*K ^ 2*(K + 4)
    ^ 2)))).add ((has_Zero hK hD).mul_left (2*(3*K + 8)/(K ^ 2*(K + 4) ^ 3)))).add ((has_V1
    hK).mul_left (-(K ^ 2 + 16*K + 24)/(2*K ^ 2*(K + 4) ^ 3)))
  refine (relation (small_certQ0 hK) h (fun L hL hne => (relQ0 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outQ0 hK hD fun L hL hne =>
      (relQ0 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 13 of the system. -/
theorem row_B0 : HasDerivAt outB0 (sysRow K (outer K) 13) K := by
  have h : Has (combB0 K) _ :=
    ((((has_V0 hK).mul_left (-1/K)).add ((has_X hK).mul_left (1))).add ((has_QL hK).mul_left
    (4))).add ((has_U0 hK).mul_left (1))
  refine (relation small_certB0 h (fun L hL hne => (relB0 hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outB0 hK hD fun L hL hne =>
      (relB0 hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

/-- Row 14 of the system. -/
theorem row_S : HasDerivAt outSg (sysRow K (outer K) 14) K := by
  have h : Has (combS K) _ :=
    ((((((((has_N1 hK).mul_left ((K - 8)/(2*K*(K + 4)))).add ((has_NL hK).mul_left
    (-1/(2*K)))).add ((has_U1 hK).mul_left (12/(K + 4)))).add ((has_U0 hK).mul_left (-2/(K +
    4)))).add ((has_E hK).mul_left (12/(K + 4)))).add ((has_Zero hK hD).mul_left (4/(K*(K +
    4))))).add ((has_V1 hK).mul_left ((K - 8)/(2*K*(K + 4))))).add ((has_QL hK).mul_left (1))
  refine (relation (small_certS hK) h (fun L hL hne => (relS hK hL hne (hD K L hK hL hne)).1)
    (hasDerivAt_outSg hK hD fun L hL hne =>
      (relS hK hL hne (hD K L hK hL hne)).2)).congr_deriv ?_
  simp only [sysRow, outer, Matrix.cons_val]
  field_simp
  ring

end

/-- **The first-order system**, from the derivatives of the inner functions. -/
theorem system_of_innerDerivs
    (hD : ∀ x L : ℝ, 0 < x → 0 < L → x ≠ L → InnerDerivs x L) : SystemStatement := by
  intro K hK i
  fin_cases i
  exacts [row_J hK hD, row_E hK hD, row_N2 hK hD, row_N1 hK hD, row_NL hK hD, row_U0 hK hD,
    row_U1 hK hD, row_V0 hK hD, row_V1 hK hD, row_F hK hD, row_QL hK hD,
    row_X hK hD, row_Q0 hK hD, row_B0 hK hD, row_S hK hD]

end

/-- **The first-order system.** -/
theorem systemStatement : SystemStatement :=
  system_of_innerDerivs fun _ _ hx hL hne => innerDerivs hx hL hne

end QED.FourLoop.DressedLoop.Num.Outer

end
