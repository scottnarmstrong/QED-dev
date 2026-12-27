/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongFamily
import QED.GradedProof.X0Sep
import QED.GradedProof.X1CFactor
import QED.TwoLoop.ClassLimitVP
import QED.TwoLoop.JointIntegralInvariance

/-!
# The longitudinal part of the renormalized photon does not contribute

The part of the renormalized photon proportional to `k_a k_b` (`longPhoton`) is inserted on one
photon of the light-by-light diagrams, for an electron at rest and a small momentum transfer.

* `integrable_long`: at every prescription `0 < ε ≤ 1` each diagram has an energy-first integral.
* `tendsto_long`: the sum over the six diagrams and the three photons tends to zero for `ε → 0⁺`.

For a fixed order of the two other photons, the three places of the longitudinal photon on the
closed loop add up to the difference of two triangles and `ε` times a remainder
(`onPhoton_ward`). The flavour sums of the triangles are integrable (`integrable_triangle`), and the
two triangles differ by a shift of the momentum of the closed loop (`shift_triangle`). The integrals
of the remainders are bounded uniformly in the prescription (`bounded_remainder`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Ends)
open QED.ChainPilot.KS (Physical)
open QED.OrderNine QED.TwoLoop
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.FourLoop.Ring hiding Distinct
open QED.WickModel (Params)
open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom)
open QED.GradedProof.VP2 (tr3 IsOddG isOddG_gamma)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul jointEnergyFirstIntegral_add)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.GradedProof.X1C (jointEnergyFirstIntegral_finsetSum)

/-! ### Bounded integrals -/

/-- The rotated integrals of a family of the class `Tilt` are bounded. -/
theorem Tilt.bounded {Ω : Type*} [TopologicalSpace Ω] {m : ℕ} {a : Fin m → Fin 3 → ℤ}
    {e : Fin m → ℕ} {R : Route Ω} {G : Ω → CLoops → ℂ} (H : Tilt R a e G)
    (hc : BasisCrit a e 5) : ∃ K, ∀ ω, 0 < R.ε ω →
      ‖jointEnergyFirstIntegral 3 (fun ℓ => G ω fun s => cv (ℓ s))‖ ≤ K := by
  obtain ⟨K, _, hK⟩ := H.turned_le
  refine ⟨∫ ℓ : Fin 3 → Fin 4 → ℝ, K * majF a e ℓ, fun ω hω => ?_⟩
  rw [H.integral_eq hc hω, norm_mul, norm_pow, norm_I, one_pow, one_mul]
  exact norm_integral_le_of_norm_le ((integrable_majF_four a e hc).const_mul K)
    (Eventually.of_forall (hK ω))

/-! ### The flavours -/

variable {X : Params} (h : Physical X) (D : Ct)

include h in
theorem flavour_one : ∑ f : Fields, (flavors X).coeff f = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [flavors, Lepton.leptonFlavors, Sum.elim_inl, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.sum_univ_three]
  exact h.ha

include h in
theorem flavour_two : ∑ f : Fields, (flavors X).coeff f * (flavors X).mass f ^ 2 = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [flavors, Lepton.leptonFlavors, Sum.elim_inl, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.sum_univ_three]
  have := h.hb
  change 1 * X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0
  linarith

include h in
theorem flavour_mass (f : Fields) : X.m ≤ (flavors X).mass f := by
  rcases f with f | ⟨f, _⟩
  · fin_cases f
    · exact le_rfl
    · exact h.h₁.le
    · exact h.h₂.le
  · exact f.elim0

/-! ### The lines of the closed loop -/

/-- The rows of the four triangles. -/
def cornerRow (a b j : Fin 3) (n : Fin 4) : Fin 3 → Fin 3 → ℤ :=
  ![![loopRow, loopRow - lightRow j - lightRow b, loopRow - lightRow j],
    ![loopRow, loopRow - lightRow j - lightRow b, loopRow],
    ![loopRow, loopRow - lightRow b, loopRow],
    ![loopRow - lightRow b - lightRow a, loopRow - lightRow b, loopRow]] n

/-- The parts of the momentum transfer in the lines of the four triangles. -/
def cornerOff (a b j : Fin 3) (n : Fin 4) : Fin 3 → ℝ :=
  ![![-1, 0 - lightOff j - lightOff b, 0 - lightOff j],
    ![-1, 0 - lightOff j - lightOff b, 0],
    ![-1, 0 - lightOff b, 0],
    ![0 - lightOff b - lightOff a, 0 - lightOff b, 0]] n

variable {a b j : Fin 3} (hd : Distinct a b j)

theorem lineR_corner (ω : Corner (topQ X)) (ℓ : Fin 3 → Momentum) (n : Fin 4) (i : Fin 3) :
    lineR X ω (cornerRow a b j n i) 0 (cornerOff a b j n i) ℓ =
      triCorner (outP X ω) (inP X) ℓ a b j n i := by
  fin_cases n <;> fin_cases i <;>
    simp only [cornerRow, cornerOff, triCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, lineR_sub, lineR_photon, lineR_loop, lineR_first]

theorem off_one (a : Fin 3) : |0 - lightOff a| ≤ 1 := by
  fin_cases a <;> simp [lightOff]

theorem off_two (hab : a ≠ b) : |0 - lightOff a - lightOff b| ≤ 1 := by
  revert hab
  fin_cases a <;> fin_cases b <;> simp [lightOff]

theorem row_loop : ∀ a b j n i, Distinct a b j → |cornerRow a b j n i 0| ≤ 1 := by
  decide +kernel

include h hd in
theorem safe_corner {M : ℝ} (hM : X.m ≤ M) (n : Fin 4) (i : Fin 3) : Safe (shellRoute X)
    (cornerRow a b j n i) (shellLine X 0 (cornerOff a b j n i)) M := by
  refine safe_loop h (row_loop a b j n i hd) ?_ hM
  have h0 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h1 : |(0 : ℝ)| ≤ 1 := by norm_num
  fin_cases n <;> fin_cases i
  · exact h0
  · exact off_two hd.2.2.symm
  · exact off_one j
  · exact h0
  · exact off_two hd.2.2.symm
  · exact h1
  · exact h0
  · exact off_one b
  · exact h1
  · exact off_two hd.1.symm
  · exact off_one b
  · exact h1

/-! ### The triangles -/

include h hd in
/-- **The flavour sums of the triangles are integrable.** -/
theorem integrable_triangle (t : Ends) (u : Fin 3 → Id) (n : Fin 4) {ω : Corner (topQ X)}
    (hω : 0 < ω.1.1) : jointEnergyFirstIntegrable 3 fun ℓ =>
      triangle (atEps X ω) D (outP X ω) (inP X) t ℓ u a b j n := by
  have key {a' : Fin 6 → Fin 3 → ℤ} {s : Fin 3 → Fin 6} (hs : Seat a' j s) {c : Fin 3 → Fin 6}
      (hr : ∀ i, cornerRow a b j n i = a' (c i))
      (hc : ∀ i, BasisCrit a' (triExp ![4, 4, 7, 0, 0, 0] c i) 5) :
      jointEnergyFirstIntegrable 3 fun ℓ =>
        triangle (atEps X ω) D (outP X ω) (inP X) t ℓ u a b j n := by
    have T := triangle_integrable (R := shellRoute X) (r := cornerRow a b j n)
      (q := fun i => shellLine X 0 (cornerOff a b j n i)) (fun i => ray_shell (.inl (hr i)) 0 _)
      ![Dirac.gamma t.2.2, upGamma (u a), upGamma (u b)] ((tilt_outer D h hs t u 1).mono hs.high.ge)
      (fun i => by
        fin_cases i
        · exact isOddG_gamma _
        · exact isOddG_upGamma _
        · exact isOddG_upGamma _) hc (flavors X).coeff (flavors X).mass X.m (flavour_one h)
      (flavour_two h) (fun i => safe_corner h hd le_rfl n i)
      (fun i f => safe_corner h hd (flavour_mass h f) n i) (ω := ω) hω
    refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun ℓ => ?_)).mp T
    rw [outerC_real]
    refine congrArg _ (Finset.sum_congr rfl fun f _ => congrArg _ (congrArg _ (funext fun i => ?_)))
    exact congrArg (electronPropagator ((flavors X).mass f) ω.1.1) (lineR_corner ω ℓ n i)
  have hA := seat_A a b j hd
  have hC := seat_C a b j hd
  fin_cases n
  · exact key hA (c := ![3, 4, 5]) (fun i => by fin_cases i <;> rfl) (crit_triangleA hd)
  · exact key hA (c := ![3, 4, 3]) (fun i => by fin_cases i <;> rfl) (crit_triangleA' hd)
  · exact key hC (c := ![3, 4, 3]) (fun i => by fin_cases i <;> rfl) (crit_triangleC' hd)
  · exact key hC (c := ![5, 4, 3]) (fun i => by fin_cases i <;> rfl) (crit_triangleC hd)

/-- The shift of the momentum of the closed loop by the momentum of the photon `j`. -/
def shiftMatrix (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], loopRow - lightRow j]

theorem det_shift : ∀ j, (shiftMatrix j).det = 1 := by decide +kernel

include hd in
/-- **The first and the last triangle** differ by a shift of the momentum of the closed loop. -/
theorem shift_triangle (P : Params) (p' p : Momentum) (t : Ends) (u : Fin 3 → Id) :
    jointEnergyFirstIntegral 3 (fun ℓ => triangle P D p' p t ℓ u a b j 0) =
      jointEnergyFirstIntegral 3 fun ℓ => triangle P D p' p t ℓ u a b j 3 := by
  rw [← JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add 3
    (fun ℓ => triangle P D p' p t ℓ u a b j 3) (shiftMatrix j) (by rw [det_shift]; exact isUnit_one)
    ![0, 0, (0 - lightOff j) • (p' - p)]]
  refine congrArg _ (funext fun ℓ => ?_)
  set ℓ' : Fin 3 → Momentum := (fun s => ∑ r, shiftMatrix j s r • ℓ r) +
    ![0, 0, (0 - lightOff j) • (p' - p)] with hℓ
  have e0 : ℓ' 0 = ℓ 0 := by
    change (∑ r, shiftMatrix j 0 r • ℓ r) + (0 : Momentum) = ℓ 0
    rw [Fin.sum_univ_three]
    change (1 : ℤ) • ℓ 0 + (0 : ℤ) • ℓ 1 + (0 : ℤ) • ℓ 2 + 0 = ℓ 0
    simp
  have e1 : ℓ' 1 = ℓ 1 := by
    change (∑ r, shiftMatrix j 1 r • ℓ r) + (0 : Momentum) = ℓ 1
    rw [Fin.sum_univ_three]
    change (0 : ℤ) • ℓ 0 + (1 : ℤ) • ℓ 1 + (0 : ℤ) • ℓ 2 + 0 = ℓ 1
    simp
  have e2 : ℓ' 2 = ℓ 2 - photonMomentum p' p ℓ j := by
    change (∑ r, (loopRow - lightRow j) r • ℓ r) + (0 - lightOff j) • (p' - p) = _
    rw [Fin.sum_univ_three]
    ext μ
    fin_cases j <;> simp [loopRow, lightRow, lightOff, photonMomentum] <;> ring
  have hK : photonMomentum p' p ℓ' = photonMomentum p' p ℓ := by
    unfold photonMomentum
    rw [e0, e1]
  have hq := photon_sum p' p ℓ a b j hd
  have hc : triCorner p' p ℓ' a b j 3 = triCorner p' p ℓ a b j 0 := by
    change ![ℓ' 2 - photonMomentum p' p ℓ' b - photonMomentum p' p ℓ' a,
      ℓ' 2 - photonMomentum p' p ℓ' b, ℓ' 2] = ![ℓ 2 - (p' - p),
        ℓ 2 - photonMomentum p' p ℓ j - photonMomentum p' p ℓ b, ℓ 2 - photonMomentum p' p ℓ j]
    rw [hK, e2, ← hq]
    congr 1
    abel
  have ho : Ring.outer P D j p' p t ℓ' u = Ring.outer P D j p' p t ℓ u := by
    unfold Ring.outer openLine
    rw [hK]
  unfold triangle
  rw [hc, ho]

/-! ### The remainders -/

section Remainder

/-- One line of the closed loop with the pole `(k² + M² - i ε)⁻¹`. -/
noncomputable def poleC (X : Params) (M : ℝ) (r : Fin 3 → ℤ) (y : ℝ) (ω : Corner (topQ X))
    (w : CLoops) : ℂ := (denC M ω.1.1 (sideC X ω r 0 y w))⁻¹

/-- An electron line of the closed loop. -/
noncomputable def lineS (X : Params) (M : ℝ) (r : Fin 3 → ℤ) (y : ℝ) (ω : Corner (topQ X))
    (w : CLoops) : Spin4 := epC M ω.1.1 (sideC X ω r 0 y w)

/-- The vertex of the longitudinal photon, with one photon function. -/
noncomputable def slashV (X : Params) (j : Fin 3) (ω : Corner (topQ X)) (w : CLoops) : Spin4 :=
  lightC X ω w j • slashC (sideC X ω (lightRow j) 0 (lightOff j) w)

/-- A remainder: the factor outside of the loop, two poles, and a trace. -/
noncomputable def leftC (X : Params) (D : Ct) (j : Fin 3) (t : Ends) (u : Fin 3 → Id) (a b : Fin 3)
    (p₁ p₂ : Corner (topQ X) → CLoops → ℂ) (N : Fin 3 → Corner (topQ X) → CLoops → Spin4)
    (ω : Corner (topQ X)) (w : CLoops) : ℂ :=
  outerC X D ω j t u w 0 * (p₁ ω w * p₂ ω w *
    tr3 ![Dirac.gamma t.2.2, upGamma (u a), upGamma (u b)] fun i => N i ω w)

include h in
theorem tilt_left {a' : Fin 6 → Fin 3 → ℤ} {s : Fin 3 → Fin 6} (hs : Seat a' j s) (t : Ends)
    (u : Fin 3 → Id) {p₁ p₂ : Corner (topQ X) → CLoops → ℂ}
    {N : Fin 3 → Corner (topQ X) → CLoops → Spin4} {e₁ e₂ : Fin 6 → ℕ} {e : Fin 3 → Fin 6 → ℕ}
    (h1 : Tilt (shellRoute X) a' e₁ p₁) (h2 : Tilt (shellRoute X) a' e₂ p₂)
    (hN : ∀ i, Cell (shellRoute X) a' (e i) (N i)) :
    Tilt (shellRoute X) a' (![4, 4, 3, 0, 0, 0] + (e₁ + e₂ + (e 0 + e 1 + e 2)))
      (leftC X D j t u a b p₁ p₂ N) := by
  have k (A : Spin4) := Cell.const (R := shellRoute X) (a := a') A
  have T := (((((((k (Dirac.gamma t.2.2)).mul (hN 0)).mul (k (upGamma (u a)))).mul (hN 1)).mul
    (k (upGamma (u b)))).mul (hN 2)).trace)
  simp only [zero_add, add_zero] at T
  exact ((tilt_outer D h hs t u 0).mono hs.low.ge).mul ((h1.mul h2).mul T)

variable (ω : Corner (topQ X)) (ℓ : Fin 3 → Momentum) (M : ℝ) (r : Fin 3 → ℤ) (y : ℝ)

theorem poleC_cv : poleC X M r y ω (fun s => cv (ℓ s)) =
    (propDenom M ω.1.1 (lineR X ω r 0 y ℓ))⁻¹ := by
  rw [poleC, sideC_cv, denC_real]

theorem lineS_cv : lineS X M r y ω (fun s => cv (ℓ s)) =
    electronPropagator M ω.1.1 (lineR X ω r 0 y ℓ) := by
  rw [lineS, sideC_cv, epC_cv]

theorem slashV_cv : slashV X j ω (fun s => cv (ℓ s)) = lightC X ω (fun s => cv (ℓ s)) j •
    Dirac.slash (photonMomentum (outP X ω) (inP X) ℓ j) := by
  rw [slashV, sideC_cv, slashC_cv, lineR_photon]

include h hd in
/-- Every remainder is the value of a family of the class `Tilt` with an integrable majorant. -/
theorem left_family (t : Ends) (u : Fin 3 → Id) {M : ℝ} (hM : X.m ≤ M) (n : Fin 3) :
    ∃ (a' : Fin 6 → Fin 3 → ℤ) (e : Fin 6 → ℕ) (G : Corner (topQ X) → CLoops → ℂ),
      Tilt (shellRoute X) a' e G ∧ BasisCrit a' e 5 ∧ ∀ ω ℓ, G ω (fun s => cv (ℓ s)) =
        Ring.outer (atEps X ω) D j (outP X ω) (inP X) t ℓ u *
          leftover (outP X ω) (inP X) t ℓ u a b j M ω.1.1 n := by
  have hγ := h.hγ
  have hL := h.hL
  have ho0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have ho1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hP {a' : Fin 6 → Fin 3 → ℤ} (c : Fin 6) {r : Fin 3 → ℤ} {y : ℝ} (hr : r = a' c)
      (hr0 : |r 0| ≤ 1) (hy : |y| ≤ 1) :
      Tilt (shellRoute X) a' (Pi.single c 2) (poleC X M r y) :=
    Tilt.inv (ray_shell (.inl hr) 0 y) (safe_loop h hr0 hy hM)
  have hS {a' : Fin 6 → Fin 3 → ℤ} (c : Fin 6) {r : Fin 3 → ℤ} {y : ℝ} (hr : r = a' c)
      (hr0 : |r 0| ≤ 1) (hy : |y| ≤ 1) :
      Cell (shellRoute X) a' (Pi.single c 1) (lineS X M r y) :=
    Cell.propagator (ray_shell (.inl hr) 0 y) (safe_loop h hr0 hy hM)
  have hV {a' : Fin 6 → Fin 3 → ℤ} {s : Fin 3 → Fin 6} (hs : Seat a' j s) :
      Cell (shellRoute X) a' (Pi.single 2 3) (slashV X j) := by
    have := Cell.photon_slash (X := X) (photon_ray' hs j) (photon_side h (by linarith) j)
      (photon_side h (by linarith) j)
    rwa [hs.last] at this
  have row1 := row_loop a b j 0 1 hd
  have row2 := row_loop a b j 0 2 hd
  have row3 := row_loop a b j 2 1 hd
  have row4 := row_loop a b j 3 0 hd
  have row0 := row_loop a b j 0 0 hd
  have off0 := off_two hd.2.2.symm
  have off1 := off_two hd.2.2
  have off2 := off_two hd.1.symm
  have rowB : |(loopRow - lightRow b - lightRow j) 0| ≤ 1 := by
    rw [sub_right_comm]
    exact row1
  fin_cases n
  · refine ⟨rowsA a b j, ![4, 4, 6, 3, 1, 2], leftC X D j t u a b
      (poleC X M (loopRow - lightRow j) (0 - lightOff j)) (poleC X M loopRow 0)
      ![lineS X M loopRow (-1),
        lineS X M (loopRow - lightRow j - lightRow b) (0 - lightOff j - lightOff b), slashV X j],
      ?_, crit_remainderA hd, fun ω ℓ => ?_⟩
    · refine (tilt_left h D (seat_A a b j hd) t u (hP 5 rfl row2 (off_one j)) (hP 3 rfl row0 ho0)
        (e := ![Pi.single 3 1, Pi.single 4 1, Pi.single 2 3]) fun i => ?_).mono ?_
      · fin_cases i
        · exact hS 3 rfl row0 ho1
        · exact hS 4 rfl row1 off0
        · exact hV (seat_A a b j hd)
      · decide
    · rw [← outerC_real, outerC_succ]
      simp only [leftC, leftover, tr3, Fin.zero_eta, Matrix.cons_val, poleC_cv, lineS_cv,
        slashV_cv, lineR_sub, lineR_loop, lineR_photon, lineR_first, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, mul_inv]
      ring
  · refine ⟨rowsB a b j, ![4, 4, 6, 2, 2, 2], leftC X D j t u a b
      (poleC X M (loopRow - lightRow b - lightRow j) (0 - lightOff b - lightOff j))
      (poleC X M (loopRow - lightRow b) (0 - lightOff b))
      ![lineS X M loopRow (-1), slashV X j, lineS X M loopRow 0],
      ?_, crit_remainderB hd, fun ω ℓ => ?_⟩
    · refine (tilt_left h D (seat_B a b j hd) t u (hP 4 rfl rowB off1) (hP 5 rfl row3 (off_one b))
        (e := ![Pi.single 3 1, Pi.single 2 3, Pi.single 3 1]) fun i => ?_).mono ?_
      · fin_cases i
        · exact hS 3 rfl row0 ho1
        · exact hV (seat_B a b j hd)
        · exact hS 3 rfl row0 ho0
      · decide
    · rw [← outerC_real, outerC_succ]
      simp only [leftC, leftover, tr3, Fin.mk_one, Matrix.cons_val, poleC_cv, lineS_cv,
        slashV_cv, lineR_sub, lineR_loop, lineR_photon, lineR_first, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_inv]
      ring
  · refine ⟨rowsC a b j, ![4, 4, 6, 3, 1, 2], leftC X D j t u a b
      (poleC X M loopRow (-1))
      (poleC X M (loopRow - lightRow b - lightRow a) (0 - lightOff b - lightOff a))
      ![slashV X j, lineS X M (loopRow - lightRow b) (0 - lightOff b), lineS X M loopRow 0],
      ?_, crit_remainderC hd, fun ω ℓ => ?_⟩
    · refine (tilt_left h D (seat_C a b j hd) t u (hP 3 rfl row0 ho1) (hP 5 rfl row4 off2)
        (e := ![Pi.single 2 3, Pi.single 4 1, Pi.single 3 1]) fun i => ?_).mono ?_
      · fin_cases i
        · exact hV (seat_C a b j hd)
        · exact hS 4 rfl row3 (off_one b)
        · exact hS 3 rfl row0 ho0
      · decide
    · rw [← outerC_real, outerC_succ]
      simp only [leftC, leftover, tr3, Fin.reduceFinMk, Matrix.cons_val, poleC_cv, lineS_cv,
        slashV_cv, lineR_sub, lineR_loop, lineR_photon, lineR_first, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_inv]
      ring

include h hd in
/-- **The remainders** have energy-first integrals, which are bounded uniformly in the
prescription and in the momentum transfer. -/
theorem bounded_remainder (t : Ends) (u : Fin 3 → Id) (n : Fin 3) :
    ∃ K, ∀ ω : Corner (topQ X), 0 < ω.1.1 → jointEnergyFirstIntegrable 3 (fun ℓ =>
        remainder (atEps X ω) D (outP X ω) (inP X) t ℓ u a b j n) ∧
      ‖jointEnergyFirstIntegral 3 fun ℓ =>
        remainder (atEps X ω) D (outP X ω) (inP X) t ℓ u a b j n‖ ≤ K := by
  choose a' e G hG hc hv using fun f : Fields => left_family h D hd t u (flavour_mass h f) n
  choose K hK using fun f => (hG f).bounded (hc f)
  refine ⟨∑ f, ‖((flavors X).coeff f : ℂ)‖ * K f, fun ω hω => ?_⟩
  have e0 : (fun ℓ => remainder (atEps X ω) D (outP X ω) (inP X) t ℓ u a b j n) =
      fun ℓ => ∑ f : Fields, ((flavors X).coeff f : ℂ) * G f ω fun s => cv (ℓ s) := by
    funext ℓ
    simp only [hv]
    unfold remainder
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _
  have hi (f : Fields) : jointEnergyFirstIntegrable 3 fun ℓ =>
      ((flavors X).coeff f : ℂ) * G f ω fun s => cv (ℓ s) :=
    jointEnergyFirstIntegrable_const_mul _ ((hG f).integrable (hc f) hω)
  rw [e0]
  refine ⟨jointEnergyFirstIntegrable_sum' _ fun f _ => hi f, ?_⟩
  rw [jointEnergyFirstIntegral_finsetSum _ _ fun f _ => hi f]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [ClassLimit.jointEnergyFirstIntegral_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hK f ω hω) (norm_nonneg _)

end Remainder

/-! ### The diagrams -/

/-- The orders `o` of the two other photons: the first one. -/
def firstOf (j : Fin 3) (o : Fin 2) : Fin 3 :=
  (![![1, 2], ![0, 2], ![0, 1]] : Fin 3 → Fin 2 → Fin 3) j o

/-- The orders `o` of the two other photons: the second one. -/
def secondOf (j : Fin 3) (o : Fin 2) : Fin 3 :=
  (![![2, 1], ![2, 0], ![1, 0]] : Fin 3 → Fin 2 → Fin 3) j o

/-- The diagram with the order `o` and the photon `j` at the place `n` from the end. -/
def placeOf (j : Fin 3) (x : Fin 2 × Fin 3) : Fin 6 :=
  (![![![4, 2, 0], ![5, 3, 1]], ![![1, 0, 2], ![3, 5, 4]], ![![0, 1, 3], ![2, 4, 5]]] :
    Fin 3 → Fin 2 → Fin 3 → Fin 6) j x.1 x.2

theorem distinct_of : ∀ j o, Distinct (firstOf j o) (secondOf j o) j := by decide

theorem source_place : ∀ j o n, source (placeOf j (o, n)) =
    (![![firstOf j o, secondOf j o, j], ![firstOf j o, j, secondOf j o],
      ![j, firstOf j o, secondOf j o]] : Fin 3 → Fin 3 → Fin 3) n := by decide

theorem place_bijective : ∀ j, Function.Bijective (placeOf j) := by decide +kernel

section Diagram

variable (t : Ends) {ω : Corner (topQ X)} (hω : 0 < ω.1.1)

/-- The diagram `i` with the longitudinal part of the renormalized photon on the photon `j`. -/
noncomputable def longGraph (X : Params) (D : Ct) (t : Ends) (ω : Corner (topQ X)) (i : Fin 6)
    (j : Fin 3) : (Fin 3 → Momentum) → ℂ :=
  onPhoton (atEps X ω) D i j (longPhoton (atEps X ω) D) (outP X ω) (inP X) t

include h hω in
theorem place_integral (j : Fin 3) (o : Fin 2) (n : Fin 3) :
    let T (u : Fin 3 → Id) (m : Fin 4) := fun ℓ : Fin 3 → Momentum =>
      triangle (atEps X ω) D (outP X ω) (inP X) t ℓ u (firstOf j o) (secondOf j o) j m
    let E (u : Fin 3 → Id) := fun ℓ : Fin 3 → Momentum =>
      remainder (atEps X ω) D (outP X ω) (inP X) t ℓ u (firstOf j o) (secondOf j o) j n
    jointEnergyFirstIntegrable 3 (longGraph X D t ω (placeOf j (o, n)) j) ∧
      jointEnergyFirstIntegral 3 (longGraph X D t ω (placeOf j (o, n)) j) =
        ∑ u : Fin 3 → Id, (jointEnergyFirstIntegral 3 (T u n.castSucc) -
          jointEnergyFirstIntegral 3 (T u n.succ) +
            ω.1.1 * I * jointEnergyFirstIntegral 3 (E u)) := by
  intro T E
  have hd := distinct_of j o
  have hT (u m) : jointEnergyFirstIntegrable 3 (T u m) := integrable_triangle h D hd t u m hω
  have hE (u) : jointEnergyFirstIntegrable 3 (E u) :=
    ((bounded_remainder h D hd t u n).choose_spec ω hω).1
  have e0 : longGraph X D t ω (placeOf j (o, n)) j = fun ℓ => ∑ u : Fin 3 → Id,
      ((T u n.castSucc ℓ + -1 * T u n.succ ℓ) + ω.1.1 * I * E u ℓ) := by
    funext ℓ
    refine (onPhoton_ward (P := atEps X ω) D (outP X ω) (inP X) t ℓ hω hd n
      (source_place j o n)).trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [neg_one_mul, ← sub_eq_add_neg]
  have h1 (u) : jointEnergyFirstIntegrable 3 fun ℓ => T u n.castSucc ℓ + -1 * T u n.succ ℓ :=
    jointEnergyFirstIntegrable_add (hT u _) (jointEnergyFirstIntegrable_const_mul _ (hT u _))
  have h2 (u) : jointEnergyFirstIntegrable 3 fun ℓ => ω.1.1 * I * E u ℓ :=
    jointEnergyFirstIntegrable_const_mul _ (hE u)
  rw [e0]
  refine ⟨jointEnergyFirstIntegrable_sum' _ fun u _ =>
    jointEnergyFirstIntegrable_add (h1 u) (h2 u), ?_⟩
  rw [jointEnergyFirstIntegral_finsetSum _ _ fun u _ =>
    jointEnergyFirstIntegrable_add (h1 u) (h2 u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [jointEnergyFirstIntegral_add (h1 u) (h2 u), jointEnergyFirstIntegral_add (hT u _)
    (jointEnergyFirstIntegrable_const_mul _ (hT u _)),
    ClassLimit.jointEnergyFirstIntegral_const_mul, ClassLimit.jointEnergyFirstIntegral_const_mul]
  ring

include h hω in
/-- **Integrability.** -/
theorem integrable_long (i : Fin 6) (j : Fin 3) :
    jointEnergyFirstIntegrable 3 (longGraph X D t ω i j) := by
  obtain ⟨⟨o, n⟩, rfl⟩ := (place_bijective j).2 i
  exact (place_integral h D t hω j o n).1

end Diagram

include h in
/-- The sum over the diagrams is at most a constant times the prescription. -/
theorem bounded_long (t : Ends) : ∃ K, ∀ ω : Corner (topQ X), 0 < ω.1.1 →
    ‖∑ i : Fin 6, ∑ j : Fin 3, jointEnergyFirstIntegral 3 (longGraph X D t ω i j)‖ ≤
      ω.1.1 * K := by
  choose K hK using fun (j : Fin 3) (o : Fin 2) (u : Fin 3 → Id) (n : Fin 3) =>
    bounded_remainder h D (distinct_of j o) t u n
  refine ⟨∑ j, ∑ o, ∑ u, ∑ n, K j o u n, fun ω hω => ?_⟩
  rw [Finset.sum_comm]
  have e0 (j : Fin 3) : ∑ i : Fin 6, jointEnergyFirstIntegral 3 (longGraph X D t ω i j) =
      ∑ o, ∑ u : Fin 3 → Id, ∑ n, ω.1.1 * I * jointEnergyFirstIntegral 3 fun ℓ =>
        remainder (atEps X ω) D (outP X ω) (inP X) t ℓ u (firstOf j o) (secondOf j o) j n := by
    rw [← (place_bijective j).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_congr rfl fun n _ => (place_integral h D t hω j o n).2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hs := shift_triangle D (distinct_of j o) (atEps X ω) (outP X ω) (inP X) t u
    simp only [Fin.sum_univ_three]
    change jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 0) -
      jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 1) + _ +
      (jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 1) -
        jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 2) + _) +
      (jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 2) -
        jointEnergyFirstIntegral 3 (fun ℓ => triangle _ _ _ _ _ ℓ _ _ _ _ 3) + _) = _
    rw [hs]
    ring
  simp only [e0, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun o _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))))
  rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hω.le]
  exact mul_le_mul_of_nonneg_left (hK j o u n ω hω).2 hω.le

include h in
/-- **The longitudinal part of the renormalized photon does not contribute.** For an electron at
rest and a squared momentum transfer `0 < Q < topQ X`, every light-by-light diagram with the
longitudinal part on one photon has an energy-first integral at `0 < ε ≤ 1`, and the sum over the
diagrams and the photons tends to zero for `ε → 0⁺`. -/
theorem tendsto_long {Q : ℝ} (hQ : 0 < Q) (hQ' : Q < topQ X) (t : Ends) :
    (∀ ε, 0 < ε → ε ≤ 1 → ∀ i j, jointEnergyFirstIntegrable 3
      (onPhoton { X with ε := ε } D i j (longPhoton { X with ε := ε } D) (boostMomentum X.m Q)
        (restMomentum X.m) t)) ∧
    Tendsto (fun ε => ∑ i : Fin 6, ∑ j : Fin 3, jointEnergyFirstIntegral 3
      (onPhoton { X with ε := ε } D i j (longPhoton { X with ε := ε } D) (boostMomentum X.m Q)
        (restMomentum X.m) t)) (𝓝[>] 0) (𝓝 0) := by
  have hC {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
      ((ε, Q) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (topQ X) := ⟨⟨h0.le, h1⟩, hQ.le, hQ'.le⟩
  refine ⟨fun ε h0 h1 i j => integrable_long h D t (ω := ⟨(ε, Q), hC h0 h1⟩) h0 i j, ?_⟩
  obtain ⟨K, hK⟩ := bounded_long h D t
  refine squeeze_zero_norm' (a := fun ε => ε * K) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h0 h1
    exact hK ⟨(ε, Q), hC h0 h1.2⟩ h0
  · have : Tendsto (fun ε : ℝ => ε * K) (𝓝 0) (𝓝 (0 * K)) := tendsto_id.mul_const K
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

end QED.FourLoop.Link

end
