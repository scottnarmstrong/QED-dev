/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueWords
public import QED.FourLoop.SetOneD.ValuePhoton

/-!
# The Euclidean graphs in units of the electron mass

The Euclidean integral of a graph with a single closed loop is written in units of the electron
mass and in the variables of `loopIntegrand` (`graph_units`). With the prescription limit this gives
the value of every graph at spacelike momentum (`graph_value`).
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex MeasureTheory Filter Topology
open QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Plane (point)
open QED.FourLoop.DressedLoop.PolarizationValue QED.FourLoop.Turn
open QED.FourLoop.QuenchedLoop.Rows
open QED.ChainProof.SetANestedAt (spVec)
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4 QED.TwoLoop

variable {n : ℕ} (b : Fin 4)

/-! ### Parity -/

/-- The chirality matrix, up to sign. -/
def chiral : Mat := Matrix.diagonal ![1, 1, -1, -1]

theorem chiral_sq : chiral * chiral = 1 := by
  rw [chiral, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem chiral_gamma (μ : Fin 4) : chiral * gamma μ * chiral = -gamma μ := by
  ext i j
  rw [chiral, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gamma]

theorem slashC_smul (c : ℂ) (v : CVec) : slashC (c • v) = c • slashC v := by
  simp only [slashC, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem dotC_smul (c : ℂ) (v : CVec) : dotC (c • v) (c • v) = c ^ 2 * dotC v v := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem point_smul (U : ℂ) (c : ℝ) (v : Vec) :
    point (turnPlane U) 0 (c • v) = (c : ℂ) • point (turnPlane U) 0 v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [point, turnPlane, Matrix.mulVec_diagonal, cv, mul_left_comm]

theorem chiral_slash (v : CVec) : chiral * slashC v * chiral = -slashC v := by
  simp only [slashC, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    chiral_gamma, smul_neg, Finset.sum_neg_distrib]

/-- The propagator at the opposite momentum. -/
theorem line_neg (M : ℝ) (v : Vec) :
    euclidLine M (-v) = chiral * euclidLine M v * chiral := by
  have h : point (turnPlane I) 0 (-v) = (-1 : ℂ) • point (turnPlane I) 0 v := by
    have := point_smul I (-1) v
    rwa [neg_one_smul, ofReal_neg, ofReal_one] at this
  rw [euclidLine, euclidLine, h, epC, epC, denC, denC, dotC_smul, numC, numC, slashC_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, chiral_slash, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, chiral_sq]
  norm_num

/-- The sign of a letter under parity. -/
def flip : Letter n → ℂ
  | .mass => 1
  | _ => -1

theorem letter_neg (ν : Fin n → Fin 4) (a : Letter n) :
    letterMatrixAt b ν a = flip a • (chiral * letterMatrixAt b ν a * chiral) := by
  cases a <;> simp [letterMatrixAt, flip, chiral_gamma, chiral_sq]

theorem lineAfter_smul (c : ℝ) (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    lineAfter (c • x) (c • k) (c • q) l = c • lineAfter x k q l := by
  simp only [lineAfter, smul_add, Finset.smul_sum, smul_ite, smul_zero, Pi.smul_apply]

theorem product_neg (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) : wordProductAt b M (-x) (-k) (-q) ν done l =
      (l.map flip).prod • (chiral * wordProductAt b M x k q ν done l * chiral) := by
  induction l generalizing done with
  | nil => simp [wordProductAt, chiral_sq]
  | cons a l ih =>
    have h : lineAfter (-x) (-k) (-q) (done ++ [a]) = -lineAfter x k q (done ++ [a]) := by
      simpa only [neg_one_smul] using lineAfter_smul (-1) x k q (done ++ [a])
    rw [wordProductAt, wordProductAt, ih, h, line_neg, List.map_cons, List.prod_cons]
    conv_lhs => rw [letter_neg]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine congrArg₂ _ (by ring) ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc chiral chiral, chiral_sq, Matrix.one_mul,
      ← Matrix.mul_assoc chiral chiral, chiral_sq, Matrix.one_mul]

theorem perm_letters {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r) :
    l.Perm (letters n r) := by
  simpa [loopWords, List.mem_permutations'] using h

theorem flip_word {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r) :
    (l.map flip).prod = -1 := by
  have h2 : ∀ L : List (Fin n), ((L.flatMap fun i => [Letter.light i, Letter.light i]).map
      flip).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
      simp [flip]
  rw [((perm_letters h).map flip).prod_eq, letters, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, h2, List.map_replicate, List.prod_replicate]
  simp [flip]

theorem length_word {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r) :
    l.length = 2 * n + 1 + r := by
  have h2 : ∀ L : List (Fin n), (L.flatMap fun i => [Letter.light i, Letter.light i]).length =
      2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [(perm_letters h).length_eq, letters, List.length_append, List.length_cons, h2,
    List.length_finRange, List.length_replicate]

/-- **Parity of the traces.** -/
theorem trace_neg {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r) (M : ℝ) (x k : Vec)
    (q : Fin n → Vec) : wordTraceAt b M (-x) (-k) (-q) l = wordTraceAt b M x k q l := by
  refine Finset.sum_congr rfl fun ν _ => congrArg _ ?_
  have h0 : lineAfter (-x) (-k) (-q) ([] : List (Letter n)) = -lineAfter x k q [] := by
    simpa only [neg_one_smul] using lineAfter_smul (-1) x k q ([] : List (Letter n))
  have hg : gamma b = -(chiral * gamma b * chiral) := by rw [chiral_gamma, neg_neg]
  rw [product_neg, flip_word h, h0, line_neg]
  conv_lhs => rw [hg]
  have e : -(chiral * gamma b * chiral) * (chiral * euclidLine M (lineAfter x k q []) * chiral) *
      ((-1 : ℂ) • (chiral * wordProductAt b M x k q ν [] l * chiral)) =
      chiral * ((gamma b * euclidLine M (lineAfter x k q []) * wordProductAt b M x k q ν [] l) *
        chiral) := by
    simp only [Matrix.neg_mul, neg_smul, one_smul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc chiral chiral, chiral_sq, Matrix.one_mul,
      ← Matrix.mul_assoc chiral chiral, chiral_sq, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, chiral_sq, Matrix.mul_one]

/-! ### Units -/

theorem line_scale {m : ℝ} (hm : m ≠ 0) (M : ℝ) (v : Vec) :
    euclidLine (m * M) (m • v) = (m : ℂ)⁻¹ • euclidLine M v := by
  have hc : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  rw [euclidLine, euclidLine, point_smul, epC, epC, denC, denC, dotC_smul, numC, numC, slashC_smul]
  have h1 : (m : ℂ) ^ 2 * dotC (point (turnPlane I) 0 v) (point (turnPlane I) 0 v) +
      ((m * M : ℝ) : ℂ) ^ 2 - ((0 : ℝ) : ℂ) * I = (m : ℂ) ^ 2 *
        (dotC (point (turnPlane I) 0 v) (point (turnPlane I) 0 v) + (M : ℂ) ^ 2 -
          ((0 : ℝ) : ℂ) * I) := by push_cast; ring
  have h2 : ((m * M : ℝ) : ℂ) • (1 : Mat) - (m : ℂ) • slashC (point (turnPlane I) 0 v) =
      (m : ℂ) • ((M : ℂ) • (1 : Mat) - slashC (point (turnPlane I) 0 v)) := by
    rw [smul_sub, smul_smul, ofReal_mul]
  rw [h1, h2, mul_inv, smul_smul, smul_smul]
  congr 1
  field_simp

theorem product_scale {m : ℝ} (hm : m ≠ 0) (M : ℝ) (x k : Vec) (q : Fin n → Vec)
    (ν : Fin n → Fin 4) (l done : List (Letter n)) :
    wordProductAt b (m * M) (m • x) (m • k) (m • q) ν done l =
      ((m : ℂ)⁻¹) ^ l.length • wordProductAt b M x k q ν done l := by
  induction l generalizing done with
  | nil => simp [wordProductAt]
  | cons a l ih =>
    rw [wordProductAt, wordProductAt, ih, lineAfter_smul, line_scale hm, List.length_cons,
      pow_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem trace_scale {m : ℝ} (hm : m ≠ 0) {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r)
    (M : ℝ) (x k : Vec) (q : Fin n → Vec) :
    wordTraceAt b (m * M) (m • x) (m • k) (m • q) l =
      ((m : ℂ)⁻¹) ^ (2 * n + 2 + r) * wordTraceAt b M x k q l := by
  rw [wordTraceAt, wordTraceAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [product_scale b hm, lineAfter_smul, line_scale hm, length_word h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The sum over the flavours of the traces of a word, in units of the electron mass. -/
def unitTrace (X : Params) (r : ℕ) (k x : Vec) (q : Fin n → Vec) (l : List (Letter n)) : ℂ :=
  ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r * wordTraceAt b (relMass X f) x k q l

theorem flavour_scale {X : Params} (hm : 0 < X.m) {r : ℕ} {l : List (Letter n)}
    (h : l ∈ loopWords n r) (k x : Vec) (q : Fin n → Vec) :
    flavourTrace b X r (-(X.m • k)) (-X.m • x) (-X.m • q) l =
      ((X.m : ℂ)⁻¹) ^ (2 * n + 2) * unitTrace b X r k x q l := by
  have hc : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  rw [flavourTrace, unitTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hf : (flavors X).mass f = X.m * relMass X f := by
    rw [relMass, mul_div_cancel₀ _ hm.ne']
  rw [neg_smul, neg_smul, trace_neg b h, hf, trace_scale b hm.ne' h, pow_add _ (2 * n + 2) r]
  have : (X.m : ℂ)⁻¹ ^ r * (X.m : ℂ) ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
  push_cast
  rw [← mul_neg, mul_pow]
  linear_combination ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
    (X.m : ℂ)⁻¹ ^ (2 * n + 2) * wordTraceAt b (relMass X f) x k q l * this

theorem photon_scale {X : Params} (hm : 0 < X.m) (v : Vec) :
    hardPhoton X (sq4 (-X.m • v)) = (X.m ^ 2)⁻¹ * softPhoton X (sq4 v) := by
  have h1 : sq4 (-X.m • v) = X.m ^ 2 * sq4 v := by
    simp only [sq4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 (c : ℝ) : (X.m ^ 2 * sq4 v + c ^ 2)⁻¹ =
      (X.m ^ 2)⁻¹ * (sq4 v + c ^ 2 / X.m ^ 2)⁻¹ := by
    rw [← mul_inv, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hm.ne')]
  rw [hardPhoton, softPhoton, h1, h2, h2, mul_sub]

/-! ### The integral of a graph -/

/-- The integrand of a word in units of the electron mass, with regulated photons. -/
def unitGraph (X : Params) (r : ℕ) (κ : ℝ) (l : List (Letter n)) (z : Vec × (Fin n → Vec)) : ℂ :=
  ((∏ j, softPhoton X (sq4 (z.2 j)) : ℝ) : ℂ) * unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l

theorem spVec_units {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    spVec (m ^ 2 * κ ^ 2) = m • ![0, κ, 0, 0] := by
  rw [spVec, ← mul_pow, Real.sqrt_sq (by positivity)]
  funext i
  fin_cases i <;> simp

theorem turn_units {X : Params} (hm : 0 < X.m) {B : Env n n 0 0} {w : Word n n} {p r : ℕ}
    {l : List (Letter n)} (h : Spells B w p l) (hl : l ∈ loopWords n r) {κ : ℝ} (hκ : 0 < κ)
    (x : Loops (n+1)) :
    onTurn I X unitMass B w (before p) (spVec (X.m ^ 2 * κ ^ 2)) ![b,b] (-X.m • x) =
      ((X.e : ℂ) ^ (2 * n + 2 + 2 * r) * (1 / I) ^ n * ((X.m : ℂ)⁻¹) ^ (4 * n + 2)) *
        unitGraph b X r κ l (x 0, Fin.tail x) := by
  rw [turn_word b X h hl (by simp [spVec]), spVec_units hm hκ]
  have ht : Fin.tail (-X.m • x) = -X.m • Fin.tail x := rfl
  have h0 : (-X.m • x) 0 = -X.m • x 0 := rfl
  have hs (j : Fin n) : (-X.m • x) j.succ = -X.m • x j.succ := rfl
  simp only [hs, photon_scale hm]
  rw [ht, h0, flavour_scale b hm hl, unitGraph, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp only [Fin.tail]
  push_cast
  ring

/-- **The Euclidean integral of a graph in units of the electron mass.** -/
theorem graph_units {X : Params} (hX : Regulated X) {B : Env n n 0 0} {w : Word n n} {p r : ℕ}
    {l : List (Letter n)} (h : Spells B w p l) (hl : l ∈ loopWords n r) {κ : ℝ} (hκ : 0 < κ)
    (hi : Integrable (onTurn I X unitMass B w (before p) (spVec (X.m ^ 2 * κ ^ 2)) ![b,b])) :
    Integrable (unitGraph b X r κ l) ∧
      ∫ x, onTurn I X unitMass B w (before p) (spVec (X.m ^ 2 * κ ^ 2)) ![b,b] x =
        ((X.e : ℂ) ^ (2 * n + 2 + 2 * r) * (1 / I) ^ n * (X.m : ℂ) ^ 2) *
          ∫ z, unitGraph b X r κ l z := by
  have hm := hX.hm
  have hc : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.he
  set H := onTurn I X unitMass B w (before p) (spVec (X.m ^ 2 * κ ^ 2)) ![b,b]
  let c : ℂ := (X.e : ℂ) ^ (2 * n + 2 + 2 * r) * (1 / I) ^ n * ((X.m : ℂ)⁻¹) ^ (4 * n + 2)
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ ?_))
      (pow_ne_zero _ (inv_ne_zero hc))
    exact one_div_ne_zero I_ne_zero
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec) 0
  have hp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Vec) 0
  have hH : (fun x => H (-X.m • x)) = fun x => c * unitGraph b X r κ l (e x) :=
    funext fun x => turn_units b hm h hl hκ x
  have hi' : Integrable fun x => H (-X.m • x) := hi.comp_smul (neg_ne_zero.mpr hm.ne')
  rw [hH] at hi'
  have hj : Integrable fun x => unitGraph b X r κ l (e x) := by
    refine (hi'.const_mul c⁻¹).congr (Eventually.of_forall fun x => ?_)
    exact inv_mul_cancel_left₀ hc0 _
  refine ⟨(hp.integrable_comp_emb e.measurableEmbedding).mp hj, ?_⟩
  have hs := Measure.integral_comp_smul (volume : Measure (Loops (n+1))) H (-X.m)
  have hd : Module.finrank ℝ (Loops (n+1)) = 4 * (n + 1) := by
    simp [Module.finrank_pi_fintype, mul_comm]
  have h4 : |((-X.m) ^ (4 * (n + 1)))⁻¹| = (X.m ^ (4 * (n + 1)))⁻¹ := by
    rw [Even.neg_pow ⟨2 * (n + 1), by ring⟩, abs_of_pos (by positivity)]
  rw [hH, integral_const_mul, hp.integral_comp e.measurableEmbedding, hd, h4,
    Complex.real_smul] at hs
  have hr : ∫ x, H x = ((X.m : ℂ) ^ (4 * (n + 1))) * (c * ∫ z, unitGraph b X r κ l z) := by
    rw [hs]
    push_cast
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hc)]
  rw [hr]
  have hq : (X.m : ℂ) ^ (4 * (n + 1)) * ((X.m : ℂ)⁻¹) ^ (4 * n + 2) = (X.m : ℂ) ^ 2 := by
    rw [show 4 * (n + 1) = 2 + (4 * n + 2) by ring, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hc, one_pow, mul_one]
  linear_combination (X.e : ℂ) ^ (2 * n + 2 + 2 * r) * (1 / I) ^ n *
    (∫ z, unitGraph b X r κ l z) * hq

/-- **The value of a graph at spacelike momentum.** -/
theorem graph_value {X : Params} (hX : Regulated X) {N : ℕ} {κ' : Fin N → Wick.VertexKind}
    {C : Contraction 0 2 κ'} (hc : IsOnePI C) (ho : gradedOrder κ' 0 ≤ 6) {B : Env n n 0 0}
    {w : Word n n} {Y : Layout C n 0 0 w.length} (hv : Valid B w Y 0)
    (hn : loopCount C = n+1) {p r : ℕ} (hx : Enters Y (before p)) {l : List (Letter n)}
    (h : Spells B w p l) (hl : l ∈ loopWords n r) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (unitGraph b X r κ l) ∧
      I * graphTerm X B w p (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -((((2 * Real.pi) ^ (4 * (n + 1)))⁻¹ * X.e ^ (2 * n + 2 + 2 * r) * X.m ^ 2 : ℝ) : ℂ) *
          ∫ z, unitGraph b X r κ l z := by
  have hw : 0 < w.length := by rw [h.len]; omega
  have hk : spVec (X.m ^ 2 * κ ^ 2) 0 = 0 := by simp [spVec]
  have hk' : |spVec (X.m ^ 2 * κ ^ 2) 0| < X.m := by rw [hk, abs_zero]; exact hX.hm
  have a := value_limit (μ := b) (ν := b) hX (unitMass_uniform X 3) hc ho hv hn hw hx hk'
  have g := graph_euclid (D := unitMass) hX (.of_one hc (by decide))
    (sufficient (flavors X) unitMass (unitMass_uniform X 3) hc (.inr (by omega))) hn hw hv
    (before_le p) hx hk ![b,b]
  have h1 : (0 : Fin 0 → Vec) = ![] := Subsingleton.elim _ _
  have h2 : (0 : Fin 0 → Idx) = ![] := Subsingleton.elim _ _
  have e := tendsto_nhds_unique a.2 (g.2.congr fun ε => by rw [VP2.val0, h1, h2])
  obtain ⟨i, v⟩ := graph_units b hX h hl hκ g.1
  refine ⟨i, ?_⟩
  rw [graphTerm, e, v, turnConst]
  have hI : I * (I ^ (n + 1) * (1 / I) ^ n) = -1 := by
    rw [pow_succ', mul_assoc, ← mul_pow, mul_one_div, div_self I_ne_zero, one_pow, mul_one,
      I_mul_I]
  push_cast
  linear_combination (((2 * (Real.pi : ℂ)) ^ (4 * (n + 1)))⁻¹ * (X.e : ℂ) ^ (2 * n + 2 + 2 * r) *
    (X.m : ℂ) ^ 2 * ∫ z, unitGraph b X r κ l z) * hI

end
end QED.FourLoop.QuenchedLoop.Euclid
end
