/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexInner
public import QED.FourLoop.SetThree.CounterVertexTwo
import QED.ChainProof.SetECtFacInst

/-!
# The graphs with two photons and one counterterm: the values

The value at rest of the 54 graphs with two photons and one counterterm of level `0`, from the sums
of their projected integrands.

* `PairSums`, `pairSums`: for each of the two skeletons and all counterterms, the projected
  integrands of the 27 graphs add up to the traces with the coefficients `5 δ₁ - 4 δ₂` and
  `δ_m - δ₂`.
* `labTwo`, `densTwo`: the labels of the traces of the two skeletons, and their densities at
  `d = 4`.
* `integrable_kernTwo`: the labels with photon functions of the class are integrable over the
  shifted contour.
* `restValue_two`: the value at rest of the 54 graphs, summed over a finite set of assignments of
  photon functions to the two photons.
* `pairFormula`: **`PairFormula`**, the 54 graphs with two photons and one counterterm.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.IBPCert QED.ThreeLoopE
open QED.Algebra.DiracTrace (dotV)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetEThree
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-- The coefficients of the traces with `0` and `1` mass insertions, for one counterterm of level
`0` on the graphs with two photons. -/
noncomputable def pairCoef (X : Params) (E : Ct) : Fin 2 → ℂ :=
  ![5 * levV X E 0 - 4 * levK X E 0, levM X E 0 - levK X E 0]

/-- The projected integrands of the 27 graphs on each skeleton add up to the traces of the skeleton,
for all counterterms. -/
def PairSums (X : Params) : Prop :=
  ∀ (E : Ct) (s : Fin 2), SumsTwo X E s (pairWord s) (pairCoef X E)

theorem pairSums {X : Params} (hm : X.m ≠ 0) : PairSums X := fun E s => sums_pair hm E s

/-! ### Labels and densities -/

/-- The labels of the traces with `n` mass insertions on the skeleton `s`. -/
noncomputable def labTwo (s n : Fin 2) : LinComb :=
  ![![f2aV0pTarget ++ ctF2aV0pRem, f2aV1pTarget ++ ctF2aV1pRem],
    ![f2bV0pTarget ++ ctF2bV0pRem, f2bV1pTarget ++ ctF2bV1pRem]] s n

private theorem linComb_append (J : List ℤ → ℂ) (d : ℂ) (S T : LinComb) :
    LinComb.eval J d (S ++ T) = LinComb.eval J d S + LinComb.eval J d T := by
  induction S with
  | nil => simp
  | cons t S ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

/-- At `d = 4` they are the traces of the skeletons. -/
theorem target2_eq (s n : Fin 2) (k₁ k₂ : Fin 4 → ℂ) :
    seCtTarget2 s n k₁ k₂ = LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (labTwo s n) := by
  generalize hJ : seCtEvalKira (seCtDen2 s k₁ k₂) = J
  fin_cases s <;> fin_cases n <;>
  · refine Eq.trans ?_ (linComb_append _ _ _ _).symm
    simp only [seCtTarget2] at hJ ⊢
    rw [hJ]
    refine congrArg _ ?_
    simp only [ctF2aV0Rem, ctF2aV1Rem, ctF2bV0Rem, ctF2bV1Rem, ctF2aV0pRem, ctF2aV1pRem,
      ctF2bV0pRem, ctF2bV1pRem, LinComb.eval_cons, LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    push_cast
    ring

/-- The densities of the skeleton `s` with `n` mass insertions. -/
noncomputable def densTwo (s n : Fin 2) : ℝ → ℝ → ℂ :=
  ![ctTwoA (![2, 3] n) (labTwo 0 n) 4, ctTwoB (![2, 3] n + 1) (![2, 3] n) (labTwo 1 n) 4] s

theorem densTwo_sum (n : Fin 2) (x y : ℝ) :
    (![ctV0Two 4, ctV1Two 4] : Fin 2 → ℝ → ℝ → ℂ) n x y = densTwo 0 n x y + densTwo 1 n x y := by
  revert n
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The integral of the labels against the weights of the photons. -/
theorem labTwo_weight {c : ℝ} {w v : ℝ → ℝ} (hw : PhotonWeight c w) (hv : PhotonWeight c v)
    {β : Fin 2 → ℝ} (hβ : LowContour c β) (s n : Fin 2)
    (hint : Integrable fun ℓ => twoKern s (labTwo s n) (poleTwo c) (poleTwo c) (shiftPt I β ℓ)) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * densTwo s n p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ ℓ, twoKern s (labTwo s n) (photonOf w) (photonOf v) (shiftPt I β ℓ) =
        (Real.pi : ℂ) ^ 4 * twoW w v (densTwo s n) := by
  have hn : (![2, 3] n : ℤ) ∈ [(1 : ℤ), 2, 3] := by clear * -; revert n; decide
  have hA : (ctPad2 (labTwo 0 n)).all
      (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, ![2, 3] n, ![2, 3] n, ![2, 3] n]) = true := by
    clear * -
    revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoA (2, f2aV0pTarget ++ ctF2aV0pRem)
      (.tail _ (.tail _ (.head _))), ctOk_twoA (3, f2aV1pTarget ++ ctF2aV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have hB : (ctPad2 (labTwo 1 n)).all
      (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, ![2, 3] n + 1, ![2, 3] n]) = true := by
    clear * -
    revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoB (2, f2bV0pTarget ++ ctF2bV0pRem)
      (.tail _ (.tail _ (.head _))), ctOk_twoB (3, f2bV1pTarget ++ ctF2bV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩
  revert s
  exact Fin.forall_fin_two.2 ⟨fun hint => twoA_weight hn hA hw hv hβ hint,
    fun hint => twoB_weight hn hB hw hv hβ hint⟩

/-! ### The labels on the contour -/

/-- The constant factor of the graphs with two photons, for photon functions with the factors
`q`. -/
noncomputable def twoQ (X : Params) (q : Fin 2 → ℂ) : ℂ :=
  1 / 48 * (Mixed.norm 2 * twoK X * (q 0 * q 1))

section Value

variable {X : Params} {E : Ct}

private theorem ae_sum {ι : Type*} [Fintype ι] {f : ι → Word 2} {a : Fin 2 → ℂ} {s : Fin 2}
    (hs : SumsTwo X E s f a) {lam c : ℝ} {β : Fin 2 → ℝ} (hβ : LowShift lam β)
    (hc : lam ^ 2 < c) {Φ : Fin 2 → ℝ → ℂ → ℂ} {g : Fin 2 → ℂ → ℂ} {q : Fin 2 → ℂ}
    (hq : ∀ i, ∀ z : ℂ, -c < z.re → Φ i 0 ((X.m : ℂ) ^ 2 * z) = q i * g i z) :
    ∀ᵐ ℓ, ∑ r, linkProj X.m ((f r).graph.ker X E (fun i => .scalar (Φ i)) 0
        fun i => (X.m : ℂ) • -shiftPt I β ℓ i) =
      twoQ X q * ∑ n, a n * twoKern s (labTwo s n) (g 0) (g 1) (shiftPt I β ℓ) := by
  have hc0 : 0 < c := (sq_nonneg _).trans_lt hc
  filter_upwards [ae_den_two hc0 (lowContour_of hβ hc) s] with ℓ hℓ
  have h := hs Φ (fun i => -shiftPt I β ℓ i) (by simpa only [neg_neg] using hℓ)
  simp only [twoC, Pi.neg_apply, neg_neg, hq _ _ (contour_re hβ hc ℓ _)] at h
  change ∑ r, projTwo X E Φ (fun i => -shiftPt I β ℓ i) (f r) = _
  have e : ∑ n, a n * twoKern s (labTwo s n) (g 0) (g 1) (shiftPt I β ℓ) =
      (lineFun (g 0) (shiftPt I β ℓ 0) * lineFun (g 1) (shiftPt I β ℓ 1)) *
        ∑ n, a n * seCtTarget2 s n (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [twoKern, target2_eq]
    ring
  rw [e, twoQ, lineFun, lineFun]
  linear_combination 1 / 48 * h

/-- A photon function with a pole of order two at `-m² c`. -/
private theorem pole_fun {m c G : ℝ} (hm : 0 < m) (hc : (G / m) ^ 2 < c) :
    ∃ Φ : ℝ → ℂ → ℂ, (PhotonFun.scalar Φ).Decays (G ^ 2) ∧
      ∀ z : ℂ, Φ 0 ((m : ℂ) ^ 2 * z) = ((m : ℂ) ^ 4)⁻¹ * poleTwo c z := by
  have hc0 : 0 < c := (sq_nonneg _).trans_lt hc
  refine ⟨_, PhotonFun.decays_scalar (fast_double (M := m * Real.sqrt c) ?_), fun z => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hc0.le]
    rw [div_pow, div_lt_iff₀ (pow_pos hm 2)] at hc
    linarith
  · have h : ((m * Real.sqrt c : ℝ) : ℂ) ^ 2 = (m : ℂ) ^ 2 * c := by
      rw [← ofReal_pow, mul_pow, Real.sq_sqrt hc0.le]
      push_cast
      ring
    simp only [h, ofReal_zero, zero_mul, sub_zero, poleTwo]
    rw [← mul_inv]
    congr 1
    ring

private theorem twoQ_ne (hm : 0 < X.m) (he : X.e ≠ 0) {q : Fin 2 → ℂ} (hq : ∀ i, q i ≠ 0) :
    twoQ X q ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hI : I ≠ 0 := I_ne_zero
  have h : Mixed.norm 2 ≠ 0 := by
    unfold Mixed.norm
    push_cast
    exact inv_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hπ))
  have hk : twoK X ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero hI h2))
    (pow_ne_zero _ (mul_ne_zero (div_ne_zero one_ne_zero hI) (inv_ne_zero h1)))
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h hk) (mul_ne_zero (hq 0) (hq 1)))

/-- Counterterms that do not depend on the level. -/
private def flat (x y : ℝ) : Ct := ⟨fun _ _ => x, fun _ _ => x, fun _ _ => y, fun _ => 0⟩

/-- For each number of mass insertions there are counterterms for which only the traces with this
number occur. -/
private theorem exists_single (X : Params) (he : X.e ≠ 0) (n : Fin 2) :
    ∃ (E : Ct) (z : ℂ), z ≠ 0 ∧ pairCoef X E = Pi.single n z := by
  have he' : (X.e : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 he)
  revert n
  refine Fin.forall_fin_two.2 ⟨⟨flat 1 1, (X.e : ℂ) ^ 2, he', ?_⟩,
    ⟨flat 0 1, (X.e : ℂ) ^ 2, he', ?_⟩⟩
  · funext i
    fin_cases i <;> simp [pairCoef, levV, levK, levM, flat]
    ring
  · funext i
    fin_cases i <;> simp [pairCoef, levV, levK, levM, flat]

/-- **Absolute convergence of the labels** with photon functions of the class, over the shifted
contour. -/
theorem integrable_kernTwo (hS : PairSums X) (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) {β : Fin 2 → ℝ} (hβ : LowShift (G / X.m) β)
    {Φ : Fin 2 → ℝ → ℂ → ℂ} (hΦ : ∀ i, (PhotonFun.scalar (Φ i)).Decays (G ^ 2))
    {g : Fin 2 → ℂ → ℂ} {q : Fin 2 → ℂ} (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ∀ z : ℂ, -c < z.re → Φ i 0 ((X.m : ℂ) ^ 2 * z) = q i * g i z) (s n : Fin 2) :
    Integrable fun ℓ => twoKern s (labTwo s n) (g 0) (g 1) (shiftPt I β ℓ) := by
  obtain ⟨E, z, hz, hE⟩ := exists_single X he n
  have hs := hS E s
  rw [hE] at hs
  have h3 := (restValue_sum hm hG (pairWord s) (fit_pair s) E (fun _ i => .scalar (Φ i))
    (fun _ i => hΦ i) hβ 1).1
  have h4 := (integral_units hm β fun w =>
    ∑ r, linkProj X.m ((pairWord s r).graph.ker X E (fun i => .scalar (Φ i)) 0 w)).1 h3
  have h5 := h4.congr (ae_sum hs hβ hc hq)
  have hq' : twoQ X q * z ≠ 0 := mul_ne_zero (twoQ_ne hm he hq0) hz
  refine (h5.const_mul (twoQ X q * z)⁻¹).congr (.of_forall fun ℓ => ?_)
  simp only
  rw [Finset.sum_eq_single n (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp),
    Pi.single_eq_same, ← mul_assoc (twoQ X q), inv_mul_cancel_left₀ hq']

/-- The densities of the two skeletons, against the weights `w` of the photons. -/
noncomputable def pairInt (X : Params) (E : Ct) (w : Fin 2 → ℝ → ℝ) : ℂ :=
  pairCoef X E 0 * twoW (w 0) (w 1) (ctV0Two 4) + pairCoef X E 1 * twoW (w 0) (w 1) (ctV1Two 4)

/-- The integral of the projected integrands of the 54 graphs over the contour, for one assignment
of photon functions. The photon function `i` is `q i` times the function with the weight `w i`. -/
theorem integral_pair (hS : PairSums X) (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) {β : Fin 2 → ℝ} (hβ : LowShift (G / X.m) β) (E : Ct)
    {Φ : Fin 2 → ℝ → ℂ → ℂ} (hΦ : ∀ i, (PhotonFun.scalar (Φ i)).Decays (G ^ 2))
    {w : Fin 2 → ℝ → ℝ} (hw : ∀ i, PhotonWeight c (w i)) {q : Fin 2 → ℂ} (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ∀ z : ℂ, -c < z.re →
      Φ i 0 ((X.m : ℂ) ^ 2 * z) = q i * photonOf (w i) z) :
    ∑ s, ∫ ℓ : Fin 2 → Fin 4 → ℝ, ∑ r, linkProj X.m
        ((pairWord s r).graph.ker X E (fun i => .scalar (Φ i)) 0
        (lowPt X.m β ℓ)) =
      (X.m : ℂ) ^ 8 * (twoQ X q * ((Real.pi : ℂ) ^ 4 * pairInt X E w)) := by
  obtain ⟨Ψ, k1, k2⟩ := pole_fun hm hc
  have hk := integrable_kernTwo hS hm he hG hc hβ (Φ := fun _ => Ψ) (fun _ => k1)
    (g := fun _ => poleTwo c) (q := fun _ => ((X.m : ℂ) ^ 4)⁻¹)
    (fun _ => inv_ne_zero (pow_ne_zero 4 (ofReal_ne_zero.2 hm.ne'))) fun _ z _ => k2 z
  have hi := integrable_kernTwo hS hm he hG hc hβ hΦ (g := fun i => photonOf (w i)) hq0 hq
  have hL (s n : Fin 2) := labTwo_weight (hw 0) (hw 1) (lowContour_of hβ hc) s n (hk s n)
  have h1 (s : Fin 2) : ∫ ℓ : Fin 2 → Fin 4 → ℝ, ∑ r, linkProj X.m ((pairWord s r).graph.ker X E
      (fun i => .scalar (Φ i)) 0 (lowPt X.m β ℓ)) = (X.m : ℂ) ^ 8 * (twoQ X q *
        ((Real.pi : ℂ) ^ 4 * ∑ n, pairCoef X E n * twoW (w 0) (w 1) (densTwo s n))) := by
    refine (integral_units hm β fun w => ∑ r, linkProj X.m ((pairWord s r).graph.ker X E
      (fun i => .scalar (Φ i)) 0 w)).2.trans (congrArg _ ?_)
    rw [integral_congr_ae (ae_sum (hS E s) hβ hc hq), integral_const_mul,
      integral_finsetSum _ fun n _ => (hi s n).const_mul _]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, (hL s n).2]
    ring
  have h2 (n : Fin 2) : twoW (w 0) (w 1) ((![ctV0Two 4, ctV1Two 4] : Fin 2 → ℝ → ℝ → ℂ) n) =
      twoW (w 0) (w 1) (densTwo 0 n) + twoW (w 0) (w 1) (densTwo 1 n) := by
    unfold twoW
    rw [← integral_add (hL 0 n).1 (hL 1 n).1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [densTwo_sum, mul_add]
  have h3 := h2 0
  have h4 := h2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4
  rw [Fin.sum_univ_two, h1, h1, pairInt, h3, h4]
  simp only [Fin.sum_univ_two]
  ring

/-- **The value at rest of the 54 graphs**, summed over the finite set `κ` of assignments of photon
functions to the two photons. -/
theorem restValue_two (hS : PairSums X) (hm : 0 < X.m) (he : X.e ≠ 0) {G c : ℝ} (hG : 0 < G)
    (hc : (G / X.m) ^ 2 < c) (E : Ct) {κ : Type*} [Fintype κ] {Φ : κ → Fin 2 → ℝ → ℂ → ℂ}
    (hΦ : ∀ j i, (PhotonFun.scalar (Φ j i)).Decays (G ^ 2)) {w : κ → Fin 2 → ℝ → ℝ}
    (hw : ∀ j i, PhotonWeight c (w j i)) {q : κ → Fin 2 → ℂ} (hq0 : ∀ j i, q j i ≠ 0)
    (hq : ∀ j i, ∀ z : ℂ, -c < z.re →
      Φ j i 0 ((X.m : ℂ) ^ 2 * z) = q j i * photonOf (w j i) z) (z : ℂ) {Y : ℝ → VertexFun}
    (hY : ∀ ε p' p μ, Y ε p' p μ = z • ∑ x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4), ∑ j,
      (pairWord x.1 x.2).graph.amp X E (fun i => .scalar (Φ j i)) ε p' p μ) :
    HasRestValue X Y (I * (X.e : ℂ)⁻¹ * (z * (I ^ 2 * ∑ j,
      (X.m : ℂ) ^ 8 * (twoQ X (q j) * ((Real.pi : ℂ) ^ 4 * pairInt X E (w j)))))) := by
  obtain ⟨β, hβ⟩ := LineGraph.exists_lowShift (n := 2) (div_pos hG hm)
  have h := (restValue_sum hm hG
    (fun r : κ × Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4) => pairWord r.2.1 r.2.2)
    (fun r => fit_pair r.2.1 r.2.2) E (fun r i => .scalar (Φ r.1 i)) (fun r i => hΦ r.1 i) hβ
      z).2 Y fun ε p' p μ => by
        rw [hY, Finset.sum_comm]
        exact congrArg _ (Fintype.sum_prod_type
          fun r : κ × Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4) => (pairWord r.2.1 r.2.2).graph.amp X E
            (fun i => .scalar (Φ r.1 i)) ε p' p μ).symm
  have hi (j : κ) (s : Fin 2) := (restValue_sum hm hG (pairWord s) (fit_pair s) E
    (fun _ i => .scalar (Φ j i)) (fun _ i => hΦ j i) hβ 1).1
  have e : ∫ ℓ : Fin 2 → Fin 4 → ℝ, ∑ r : κ × Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4),
      linkProj X.m
        ((pairWord r.2.1 r.2.2).graph.ker X E (fun i => .scalar (Φ r.1 i)) 0 (lowPt X.m β ℓ)) =
      ∑ j, (X.m : ℂ) ^ 8 * (twoQ X (q j) * ((Real.pi : ℂ) ^ 4 * pairInt X E (w j))) := by
    rw [← Finset.sum_congr rfl fun j _ =>
      integral_pair hS hm he hG hc hβ E (hΦ j) (hw j) (hq0 j) (hq j)]
    rw [← Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun s _ => hi j s,
      ← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ => hi j s]
    refine integral_congr_ae (.of_forall fun ℓ => ?_)
    simp only [Fintype.sum_prod_type]
  rw [← e]
  exact h

end Value

/-! ### The formula -/

section Formula

variable {X : Params}

/-- The rows without a marked photon, in terms of the words. -/
theorem plainRows_two (E : Ct) (ε : ℝ) (p' p : Fin 4 → ℝ) (μ : Id) :
    plainRows pairGraphs X E ε p' p μ = (1 / I) • ∑ x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4),
      ∑ _ : Unit, (pairWord x.1 x.2).graph.amp X E (fun _ => .scalar (lightFun X)) ε p' p μ := by
  ext s t
  rw [plainRows, Matrix.of_apply, sum_table (S := pairGraphs)
    (f := fun x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4) => pairWord x.1 x.2) pair_table fun x =>
      x.value { X with ε := ε } E (fun _ => light { X with ε := ε }) p' p (s, t, μ)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.univ_unique,
    Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact ((pairWord r.1 r.2).graph.amp_eq X E _ ε (fun _ q a b => light_tensor X ε q a b)
    p' p (s, t, μ)).symm

/-- The photon functions with the photon `j` marked. -/
noncomputable def markFun (X : Params) (D : Ct) (j : Fin 2) : Fin 2 → ℝ → ℂ → ℂ :=
  Function.update (fun _ => lightFun X) j (metricFun X D)

/-- The rows with one marked photon, in terms of the words. -/
theorem markedRows_two (D E : Ct) (ε : ℝ) (p' p : Fin 4 → ℝ) (μ : Id) :
    markedRows pairGraphs X D E ε p' p μ = (1 / I) • ∑ x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4),
      ∑ j : Fin 2, (pairWord x.1 x.2).graph.amp X E (fun i => .scalar (markFun X D j i))
        ε p' p μ := by
  ext s t
  rw [markedRows, Matrix.of_apply, sum_table (S := pairGraphs)
    (f := fun x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4) => pairWord x.1 x.2) pair_table fun x =>
      ∑ k, x.value { X with ε := ε } E
        (x.onPhoton { X with ε := ε } k (metricPhoton { X with ε := ε } D)) p' p (s, t, μ)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  refine ((pairWord r.1 r.2).graph.amp_eq X E _ ε (fun k q a b => ?_) p' p (s, t, μ)).symm
  by_cases h : k = j
  · subst h
    simp only [LineGraph.onPhoton, markFun, Function.update_self]
    exact metric_tensor X D ε q a b
  · simp only [LineGraph.onPhoton, markFun, Function.update_of_ne h]
    exact light_tensor X ε q a b

/-- The constant of the graphs with two photons. -/
private theorem two_const (hm : 0 < X.m) (he : X.e ≠ 0) (q : Fin 2 → ℂ) (s : ℂ) :
    I * (X.e : ℂ)⁻¹ * (1 / I * (I ^ 2 * ((X.m : ℂ) ^ 8 *
      (twoQ X (fun i => 1 / I * (q i / (X.m : ℂ) ^ 2)) * ((Real.pi : ℂ) ^ 4 * s))))) =
        I * (q 0 * q 1) * (loopUnit X : ℂ) ^ 2 / 48 * s := by
  have h1 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  unfold twoQ twoK Mixed.norm loopUnit
  push_cast
  field_simp
  ring_nf

/-- The weights with the photon `j` marked. -/
noncomputable def markWeight (X : Params) (j : Fin 2) : Fin 2 → ℝ → ℝ :=
  Function.update (fun _ => plainWeight X) j (metricWeight X)

/-- **The 54 graphs with two photons and one counterterm.** -/
theorem pairFormula (h : Physical X) (he : X.e ≠ 0) {D : Ct}
    (hd : lower X D) {E : Ct} (hE : E.d₁ electron 0 = E.d₂ electron 0) : PairFormula X D E := by
  have hS : PairSums X := pairSums h.hm.ne'
  obtain ⟨c, hc, hc'⟩ := exists_rate_gt h
  have hG : 0 < X.mγ / 2 := half_pos h.hγ
  have hI : (1 : ℂ) / I ≠ 0 := div_ne_zero one_ne_zero I_ne_zero
  have h1 : (X.m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 h.hm.ne')
  have h2 : (loopUnit X : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact ofReal_ne_zero.2 (div_ne_zero (pow_ne_zero 2 he) (by positivity))
  have k0 : pairCoef X E 0 = kineticPart X E 0 := by
    have : levV X E 0 = levK X E 0 := by rw [levV, levK, hE]
    simp only [pairCoef, Matrix.cons_val_zero, this, ← levK_eq]
    ring
  have k1 : pairCoef X E 1 = massPart X E 0 := by
    simp only [pairCoef, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← levM_eq]
  constructor
  · have h3 := restValue_two hS h.hm he hG hc' E (κ := Unit) (Φ := fun _ _ => lightFun X)
      (fun _ _ => decays_light h) (w := fun _ _ => plainWeight X)
      (fun _ _ => photonWeight_plain h hc) (q := fun _ _ => 1 / I * (1 / (X.m : ℂ) ^ 2))
      (fun _ _ => mul_ne_zero hI (div_ne_zero one_ne_zero h1))
      (fun _ _ z hz => lightFun_unit h hc hz) (1 / I) (plainRows_two E)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h3
    rw [two_const h.hm he fun _ => 1, pairInt, k0, k1] at h3
    simpa only [mul_one] using h3
  · let u : Fin 2 → Fin 2 → ℂ := fun j => Function.update (fun _ => 1) j (4 * loopUnit X)
    have h3 := restValue_two hS h.hm he hG hc' E (κ := Fin 2) (Φ := markFun X D)
      (fun j i => by
        by_cases hj : i = j
        · subst hj
          simpa only [markFun, Function.update_self] using decays_metric h D
        · simpa only [markFun, Function.update_of_ne hj] using decays_light h)
      (w := markWeight X) (fun j i => by
        by_cases hj : i = j
        · subst hj
          simpa only [markWeight, Function.update_self] using photonWeight_metric h hc
        · rw [markWeight, Function.update_of_ne hj]
          exact photonWeight_plain h hc)
      (q := fun j i => 1 / I * (u j i / (X.m : ℂ) ^ 2)) (fun j i => by
        refine mul_ne_zero hI (div_ne_zero ?_ h1)
        by_cases hj : i = j
        · subst hj
          simpa only [u, Function.update_self] using mul_ne_zero (by norm_num) h2
        · simp only [u, Function.update_of_ne hj, ne_eq, one_ne_zero, not_false_eq_true])
      (fun j i z hz => by
        by_cases hj : i = j
        · subst hj
          simpa only [u, markFun, markWeight, Function.update_self] using
            metricFun_unit h he hd hc hz
        · simpa only [u, markFun, markWeight, Function.update_of_ne hj] using
            lightFun_unit h hc hz) (1 / I) (markedRows_two D E)
    have h4 : I * (X.e : ℂ)⁻¹ * (1 / I * (I ^ 2 * ∑ j, (X.m : ℂ) ^ 8 *
        (twoQ X (fun i => 1 / I * (u j i / (X.m : ℂ) ^ 2)) *
          ((Real.pi : ℂ) ^ 4 * pairInt X E (markWeight X j))))) =
        ∑ j, I * (u j 0 * u j 1) * (loopUnit X : ℂ) ^ 2 / 48 * pairInt X E (markWeight X j) := by
      rw [← Finset.sum_congr rfl fun j _ => two_const h.hm he (u j) _]
      simp only [Finset.mul_sum]
    rw [h4, Fin.sum_univ_two] at h3
    simp only [pairInt, k0, k1, u, markWeight, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h3
    convert h3 using 1
    ring

end Formula

end QED.FourLoop.Rows

end
