/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRestB
public import QED.FourLoop.SetFour.InnerConj

/-!
# The value of group IV(b) at fixed regulators is real

The rest momentum is imaginary in Euclidean components, so the integrand of `setIVbFlavour` is not
real. The reflection of all energies takes it into its complex conjugate.

* `conj_electronLine`, `conj_softRing`: the open line and the loop of a graph at the reflected
  momenta, with one sign for each index that is `0`;
* `conj_contraction_reg`: the contraction of the open line with `regTensor`;
* `integral_contraction_re`: the integral of the complex integrand is that of its real part.
-/

@[expose] public section

open Complex MeasureTheory Matrix ComplexConjugate
open QED.TotalProof.Lbl
open QED.ChainPilot.Marked (Rule)
open QED.FourLoop.InnerLight (propAt sqC conjS conjS_mul conjS_add conjS_smul conjS_one
  trace_conjS sign sign_mul_self conjS_gammaE tconj tconj_sub sqC_tconj conjS_slashE conj_sign)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The reflection -/

/-- The reflection of the energy. -/
def turnE (k : E4) : E4 :=
  fun μ => (if μ = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (k μ)

theorem turnE_apply (k : E4) (μ : Fin 4) : (turnE k μ : ℂ) = sign μ * k μ := by
  by_cases h : μ = 0 <;> simp [turnE, sign, h]

theorem turnE_turnE (k : E4) : turnE (turnE k) = k := by
  funext μ
  by_cases h : μ = 0 <;> simp [turnE, h]

theorem measurePreserving_turnE : MeasurePreserving turnE := by
  refine volume_preserving_pi fun μ : Fin 4 => ?_
  by_cases h : μ = 0
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · rw [ite_eq_right h]
    exact MeasurePreserving.id (volume : Measure ℝ)

/-- The reflection as a measurable equivalence. -/
def turnEquiv : E4 ≃ᵐ E4 where
  toFun := turnE
  invFun := turnE
  left_inv := turnE_turnE
  right_inv := turnE_turnE
  measurable_toFun := measurePreserving_turnE.measurable
  measurable_invFun := measurePreserving_turnE.measurable

theorem turnE_add (k q : E4) : turnE (k + q) = turnE k + turnE q := by
  funext μ
  by_cases h : μ = 0 <;> simp [turnE, h, add_comm]

/-- The reflection as a homomorphism. -/
def turnHomE : E4 →+ E4 := AddMonoidHom.mk' turnE turnE_add

theorem turnE_sub (k q : E4) : turnE (k - q) = turnE k - turnE q := map_sub turnHomE k q

theorem sqE_turnE (k : E4) : sqE (turnE k) = sqE k := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : μ = 0 <;> simp [turnE, h]

theorem tconj_castE (k : E4) : tconj (castE k) = castE (turnE k) := by
  funext μ
  simp only [tconj, castE, turnE_apply, conj_ofReal]

theorem tconj_restE (y : ℝ) : tconj (restE y) = restE y := by
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp [tconj, sign, restE]
  · fin_cases k <;> simp [tconj, restE]

theorem integral_turnE (f : E4 → ℂ) : ∫ k, f (turnE k) = ∫ k, f k :=
  measurePreserving_turnE.integral_comp turnEquiv.measurableEmbedding f

theorem integral_turnE_prod (f : E4 × E4 → ℂ) :
    ∫ k : E4 × E4, f (turnE k.1, turnE k.2) = ∫ k, f k :=
  (measurePreserving_turnE.prod measurePreserving_turnE).integral_comp
    (turnEquiv.prodCongr turnEquiv).measurableEmbedding f

/-! ### Matrices -/

theorem conjS_numE_mass (M : ℝ) (v : Fin 4 → ℂ) : conjS (numE M v) = numE M (tconj v) := by
  have e (w : Fin 4 → ℂ) : numE M w = (M : ℂ) • 1 + (-1 : ℂ) • slashE w := by
    simp [numE, sub_eq_add_neg]
  rw [e, e, conjS_add, conjS_smul, conjS_one, conjS_smul, conjS_slashE]
  simp

theorem conjS_propE (k : E4) : conjS (propE k) = propE (turnE k) := by
  rw [propE, propE, conjS_smul, conjS_numE_mass, tconj_castE, sqE_turnE, map_inv₀, conj_ofReal]

theorem conjS_propAt (y : ℝ) (v : Fin 4 → ℂ) :
    conjS (propAt y (massAt y 0) v) = propAt y (massAt y 0) (tconj v) := by
  rw [propAt, propAt, conjS_smul, conjS_numE_mass, sqC_tconj, map_inv₀, map_add]
  congr 3
  simp [massAt]

theorem conjS_openE (y : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) :
    conjS (openE y (massAt y 0) (restE y) (castE k₁) (castE k₃) a) =
      (∏ j, sign (a j)) •
        openE y (massAt y 0) (restE y) (castE (turnE k₁)) (castE (turnE k₃)) a := by
  simp only [openE, conjS_mul, conjS_gammaE, conjS_propAt, tconj_sub, tconj_restE, tconj_castE,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_three]
  congr 1
  ring

theorem conjS_pauliE (y : ℝ) (u ρ : Fin 4) :
    conjS (pauliE y u ρ) = (sign u * sign ρ) • pauliE y u ρ := by
  have h (A B : Mat) : conjS (A - B) = conjS A - conjS B := by
    have e : A - B = A + (-1 : ℂ) • B := by simp [sub_eq_add_neg]
    rw [e, conjS_add, conjS_smul]
    simp [sub_eq_add_neg]
  simp only [pauliE, conjS_mul, h, conjS_numE_mass, tconj_restE, conjS_gammaE, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm (sign ρ), ← smul_sub]

/-- **The open line at the reflected momenta.** -/
theorem conj_electronLine (y : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (electronLine y k₁ k₃ a u ρ) = (∏ j, sign (a j)) * sign u * sign ρ *
      electronLine y (turnE k₁) (turnE k₃) a u ρ := by
  rw [← trace_openE, ← trace_openE, ← trace_conjS, conjS_mul, conjS_openE, conjS_pauliE,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### The loop -/

/-- The sign of a site under the reflection. -/
noncomputable def siteSign {b : ℕ} (u : Fin 4) (d : Fin b → Fin 4) : Rule b → ℂ
  | .gauge a => sign (a.elim u d)
  | .current a => sign (a.elim u d)
  | .kinetic => 1

theorem conjS_siteE {b : ℕ} (u : Fin 4) (d : Fin b → Fin 4) (r : Rule b) :
    conjS (siteE u d r) = siteSign u d r • siteE u d r := by
  cases r <;> simp only [siteE, siteSign, conjS_gammaE, conjS_one, one_smul]

theorem conjS_ringProd {n : ℕ} (N S : Fin n → Mat) :
    conjS (ringProd N S) = ringProd (fun j => conjS (N j)) fun j => conjS (S j) := by
  induction n with
  | zero => simp [ringProd, conjS_one]
  | succ n ih =>
    have e (N S : Fin (n + 1) → Mat) : ringProd N S =
        N 0 * S 0 * ringProd (fun j => N j.succ) fun j => S j.succ := by
      simp only [ringProd, List.ofFn_succ, List.prod_cons]
    rw [e, e, conjS_mul, conjS_mul, ih]

/-- **The loop of a graph at the reflected momenta.** -/
theorem conj_softRing (H : Host) (ℓ : Fin H.l → E4) (d : Fin H.b → Fin 4) (u ρ : Fin 4) :
    conj (softRing H ℓ d u ρ) = (∏ j, siteSign u d (H.ringRule j)) * sign ρ *
      softRing H (fun j => turnE (ℓ j)) d u ρ := by
  have hl (j : Fin (H.c + 1)) : turnE (lineE H ℓ j) = lineE H (fun j => turnE (ℓ j)) j := by
    have h0 : turnHomE 0 = 0 := map_zero _
    change turnHomE (lineE H ℓ j) = _
    rw [lineE, map_realize, h0, lineE]
    rfl
  simp only [softRing, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← trace_conjS, conjS_ringProd]
  have h (j : Fin (H.c + 1)) : conjS (if j = s then
      propE (lineE H ℓ j) * gammaE ρ * propE (lineE H ℓ j) else propE (lineE H ℓ j)) =
      (if j = s then sign ρ else 1) • if j = s then
        propE (lineE H (fun j => turnE (ℓ j)) j) * gammaE ρ *
          propE (lineE H (fun j => turnE (ℓ j)) j) else
            propE (lineE H (fun j => turnE (ℓ j)) j) := by
    split_ifs
    · simp only [conjS_mul, conjS_propE, conjS_gammaE, hl, Matrix.smul_mul, Matrix.mul_smul]
    · rw [conjS_propE, hl, one_smul]
  have e (N S : Fin (H.c + 1) → Mat) (x z : Fin (H.c + 1) → ℂ) :
      ringProd (fun j => x j • N j) (fun j => z j • S j) =
        ((∏ j, x j) * ∏ j, z j) • ringProd N S := by
    have h1 := ringProd_smul_smul (fun j => x j * z j) 1 N S
    simp only [one_smul, one_pow, mul_one, Finset.prod_mul_distrib] at h1
    rw [← h1, ringProd, ringProd]
    congr 2
    funext j
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul]
  simp only [conjS_siteE, h]
  rw [e, Matrix.trace_smul, smul_eq_mul, Finset.prod_ite_eq' Finset.univ s,
    ite_eq_left (Finset.mem_univ s)]
  simp only [map_intCast]
  ring

theorem chordB_loop : ∀ i c, Finset.univ.val.map (chordB i c).ringRule =
    {.gauge none, .gauge (away 0), .gauge (away 1), .gauge (away 2), .gauge (away 3),
      .gauge (into 3)} := by decide +kernel

theorem massB_loop : ∀ i v, Finset.univ.val.map (massB i v).ringRule =
    {.gauge none, .gauge (away 0), .gauge (away 1), .gauge (away 2), .kinetic} := by
  decide +kernel

theorem sign_chordB (i : Fin 6) (c : Fin 10) (a : Fin 3 → Fin 4) (ν u : Fin 4) :
    ∏ j, siteSign u (endsFour a ν) ((chordB i c).ringRule j) = (∏ j, sign (a j)) * sign u := by
  have h := congrArg (fun s => (s.map (siteSign u (endsFour a ν))).prod) (chordB_loop i c)
  simp only [Multiset.map_map, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton] at h
  refine h.trans ?_
  change sign u * (sign (a 0) * (sign (a 1) * (sign (a 2) * (sign ν * sign ν)))) = _
  rw [sign_mul_self, Fin.prod_univ_three]
  ring

theorem sign_massB (i : Fin 6) (v : Fin 4) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ∏ j, siteSign u (Fin.append a a) ((massB i v).ringRule j) = (∏ j, sign (a j)) * sign u := by
  have h := congrArg (fun s => (s.map (siteSign u (Fin.append a a))).prod) (massB_loop i v)
  simp only [Multiset.map_map, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton] at h
  refine h.trans ?_
  change sign u * (sign (a 0) * (sign (a 1) * (sign (a 2) * 1))) = _
  rw [Fin.prod_univ_three]
  ring

/-- The sign of the five indices of a tensor under the reflection. -/
noncomputable def tensorSign (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  (∏ j, sign (a j)) * sign u * sign ρ

theorem conj_chordRing (k₁ k₃ L l : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (chordRing k₁ k₃ L l a u ρ) = tensorSign a u ρ *
      chordRing (turnE k₁) (turnE k₃) (turnE L) (turnE l) a u ρ := by
  have hz : (fun j => turnE ((![k₁, k₃ - k₁, L, l] : Fin 4 → E4) j)) =
      ![turnE k₁, turnE k₃ - turnE k₁, turnE L, turnE l] := by
    funext j; fin_cases j <;> simp [turnE_sub]
  simp only [chordRing, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  refine (conj_softRing (chordB i c) _ (endsFour a ν) u ρ).trans ?_
  rw [sign_chordB, hz, tensorSign]

theorem conj_massRing (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (massRing k₁ k₃ L a u ρ) = tensorSign a u ρ *
      massRing (turnE k₁) (turnE k₃) (turnE L) a u ρ := by
  have hz : (fun j => turnE ((![k₁, k₃ - k₁, L] : Fin 3 → E4) j)) =
      ![turnE k₁, turnE k₃ - turnE k₁, turnE L] := by
    funext j; fin_cases j <;> simp [turnE_sub]
  simp only [massRing, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  refine (conj_softRing (massB i v) _ (Fin.append a a) u ρ).trans ?_
  rw [sign_massB, hz, tensorSign]

/-! ### The tensor and the contraction -/

theorem conj_regTensor (μ Λ δ : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (regTensor μ Λ δ k₁ k₃ a u ρ) = tensorSign a u ρ *
      regTensor μ Λ δ (turnE k₁) (turnE k₃) a u ρ := by
  have h1 : conj (∫ x : E4 × E4, (photonE μ Λ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ) =
      tensorSign a u ρ * ∫ x : E4 × E4, (photonE μ Λ (sqE x.2) : ℂ) *
        chordRing (turnE k₁) (turnE k₃) x.1 x.2 a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE_prod (fun x : E4 × E4 =>
      tensorSign a u ρ * ((photonE μ Λ (sqE x.2) : ℂ) *
        chordRing (turnE k₁) (turnE k₃) x.1 x.2 a u ρ))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, conj_ofReal, conj_chordRing, sqE_turnE]
    ring
  have h2 : conj (∫ L, massRing k₁ k₃ L a u ρ) =
      tensorSign a u ρ * ∫ L, massRing (turnE k₁) (turnE k₃) L a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE (fun L =>
      tensorSign a u ρ * massRing (turnE k₁) (turnE k₃) L a u ρ)]
    exact integral_congr_ae (.of_forall fun x => conj_massRing ..)
  simp only [regTensor, massTensor, map_add, map_mul, map_inv₀, conj_ofReal, h1, h2]
  ring

theorem tensorSign_mul_self (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    tensorSign a u ρ * tensorSign a u ρ = 1 := by
  have h : (∏ j, sign (a j)) * ∏ j, sign (a j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => sign_mul_self _
  have hu := sign_mul_self u
  have hρ := sign_mul_self ρ
  rw [tensorSign]
  linear_combination (sign u * sign u * (sign ρ * sign ρ)) * h + (sign ρ * sign ρ) * hu + hρ

/-- **The contraction at the reflected momenta** is the complex conjugate. -/
theorem conj_contraction_reg (y μ Λ δ : ℝ) (k : E4 × E4) :
    conj (contraction y (regTensor μ Λ δ) k) =
      contraction y (regTensor μ Λ δ) (turnE k.1, turnE k.2) := by
  simp only [contraction, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  rw [conj_electronLine, conj_regTensor]
  have h := tensorSign_mul_self a u ρ
  simp only [tensorSign] at h ⊢
  linear_combination (electronLine y (turnE k.1) (turnE k.2) a u ρ *
    regTensor μ Λ δ (turnE k.1) (turnE k.2) a u ρ) * h

/-- **The integral is real.** -/
theorem integral_contraction_re (y μ Λ δ : ℝ)
    (h : Integrable fun k : E4 × E4 => (photonsE μ Λ k.1 k.2 : ℂ) *
      contraction y (regTensor μ Λ δ) k) :
    ∫ k : E4 × E4, (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (regTensor μ Λ δ) k =
      ((∫ k : E4 × E4,
        photonsE μ Λ k.1 k.2 * (contraction y (regTensor μ Λ δ) k).re : ℝ) : ℂ) := by
  set F : E4 × E4 → ℂ := fun k => (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (regTensor μ Λ δ) k
  have h1 : conj (∫ k, F k) = ∫ k, F k := by
    rw [← integral_conj, ← integral_turnE_prod F]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [F, map_mul, conj_ofReal, conj_contraction_reg, photonsE, ← turnE_sub, sqE_turnE]
  have h2 : ∫ k : E4 × E4, photonsE μ Λ k.1 k.2 * (contraction y (regTensor μ Λ δ) k).re =
      (∫ k, F k).re := by
    refine Eq.trans ?_ (integral_re h)
    exact integral_congr_ae (.of_forall fun k => (re_ofReal_mul _ _).symm)
  rw [h2]
  exact (conj_eq_iff_re.1 h1).symm

end QED.FourLoop.LoopB

end
