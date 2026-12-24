/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussShift
public import QED.ThreeLoopE.SetEGaussBound
import all QED.ThreeLoopE.SetEGaussBound

/-!
# The packed expansion of an integrand with shifted loop momenta

This file is independent of the family. `eExpand_table` is the soundness of `eExpand` for any table
of packed polynomials in place of the nine `Dᵢ`. `eDensS` is the table of the `Dᵢ` after the
substitution `k_a = Σ_b A a b (k'_b + w b p)`; here a `Dᵢ` can have a constant term.
`aeval_gE_shift` moves a value of the Gaussian mean to the new loop momenta.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-- The label sum with any nine polynomials `P i` in place of the `Dᵢ`. -/
@[expose] noncomputable def gScalP (P : Fin 9 → MvPolynomial (Fin 10) ℤ) (sg : List ℤ → ℤ)
    (kk : List ℤ → Fin 9 → ℕ) (T : LinComb) : MvPolynomial (Fin 10) ℤ :=
  (T.map fun t => C (sg t.1) * gDim t.2 * ∏ i, P i ^ kk t.1 i).sum

private theorem eSub_table {D : List DomPoly} {P : Fin 9 → MvPolynomial (Fin 10) ℤ}
    {ω : Fin 3 → ℕ} (hP : ∀ i : Fin 9, eVal (D.getD i []) = eRec ω (P i)) (sg : List ℤ → ℤ)
    {ν : List ℤ} {T : LinComb} (h : eMatOk ν T = true) :
    eSub D (eMVal (eMat sg ν T)) = eRec ω (gScalP P sg (gPow ν) T) := by
  have h' := eMatOk_spec h
  rw [eMVal, gScalP, eMat, List.map_map, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hk := (h' t ht).1
  have h1 := eVal_eCo (sg := sg t.1) (p := t.2) (j := 0) (by have := (h' t ht).2; omega)
  rw [zero_mul] at h1
  have hC : eRec ω (C (sg t.1)) = (sg t.1 : ERing) := (eRec ω).commutes _
  have h9 : domDigit 9 (eKey ν t.1) = 0 := by rw [eKey_digit hk]; simp
  have h10 : domDigit 10 (eKey ν t.1) = 0 := by rw [eKey_digit hk]; simp
  have h2 : ∀ i : Fin 9, eSub D (X i.castSucc.castSucc ^
      domDigit i.castSucc.castSucc (eKey ν t.1)) = eRec ω (P i ^ gPow ν t.1 i) := fun i => by
    have hi : ((i.castSucc.castSucc : Fin 11) : ℕ) = i := rfl
    rw [map_pow, map_pow, eSub, aeval_X, hi, ite_eq_left i.2, hP, eKey_digit hk, ite_eq_left i.2]
    rfl
  have h3 : eSub D (eMono (eKey ν t.1)) = eRec ω (∏ i, P i ^ gPow ν t.1 i) := by
    rw [eMono, map_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, map_prod,
      Finset.prod_congr rfl fun i _ => h2 i]
    change _ * eSub _ (X 9 ^ domDigit 9 (eKey ν t.1)) *
      eSub _ (X 10 ^ domDigit 10 (eKey ν t.1)) = _
    rw [h9, h10]; simp
  simp only [Function.comp_apply, map_mul]
  rw [h3, h1, map_mul, map_mul, eSub_dimP, hC, eRec_gDim, map_intCast, pow_zero, map_one]
  ring

/-- **The expansion of the integrand for any table of packed polynomials**, without dropped
terms. -/
theorem eExpand_table {D : List DomPoly} {P : Fin 9 → MvPolynomial (Fin 10) ℤ}
    (hP : ∀ i : Fin 9, eVal (D.getD i []) = eRec (fun _ => 0) (P i)) (sg : List ℤ → ℤ)
    {ν : List ℤ} {T : LinComb} (hT : eMatOk ν T = true) {vs : List (ℕ × ℕ)}
    (hD : eDensOk D vs = true) {R : DomPoly} (h : eExpand D true 0 vs (eMat sg ν T) = some R) :
    eFor (eVal R) = gScalP P sg (gPow ν) T := by
  rw [eDensOk, Bool.and_eq_true] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have hvs : ∀ p ∈ vs, p.1 < 9 ∧ ∀ t ∈ D.getD p.1 [], domDigit 10 t.1 ≤ p.2 := fun p hp => by
    have := List.all_eq_true.1 hD2 p hp
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, fun t ht =>
      Nat.le_of_ble_eq_true (List.all_eq_true.1 this.2 t ht)⟩
  have hsm : ∀ v, ∀ t ∈ D.getD v [], domSmall t.1 = true := fun v t ht => by
    by_cases hv : v < D.length
    · rw [List.getD_eq_getElem _ _ hv] at ht
      exact List.all_eq_true.1 (List.all_eq_true.1 hD1 _ (List.getElem_mem hv)) t ht
    · rw [List.getD_eq_default _ _ (not_lt.1 hv)] at ht; cases ht
  have key : eSub D (eMVal (eMat sg ν T)) - eVal R ∈ eLowS true 0 0 := by
    refine eRun_sound (V := ERing) (val := AddMonoidHom.id _)
      (Ev := (eSub D).toRingHom.toAddMonoidHom) (S := eLowS true 0)
      (A := fun v => AddMonoidHom.mulLeft (eVal (D.getD v [])))
      (good := fun c => ∃ sg p, p.length < 16 ∧ c = eCo sg 0 p) ?_
      (fun rem m c hk => eKeep_low c hk) 300 vs 0 _ R ?_ ?_ ?_ ?_ h
    · rintro _ ⟨sg, p, hp, rfl⟩
      have h1 := eVal_eCo (sg := sg) (p := p) (j := 0) (by omega)
      have h2 := eCo_mem (sg := sg) (p := p) (j := 0) (by omega)
      rw [zero_mul] at h1 h2
      refine ⟨?_, fun t ht => ?_⟩
      · change eSub _ _ = eVal _
        rw [h1, map_mul, eSub_dimP, map_mul, map_intCast, pow_zero, map_one]
      · obtain ⟨i, hi, h⟩ := h2 t ht
        rw [h]; exact small_d i hi
    · intro p _ rem b hb
      exact eMul_val (fun m c => eKeep_low c) (hsm p.1) (eSmall_spec hb)
    · intro p hp rem y hy
      refine eLowS_mul hy fun m hm => ?_
      obtain ⟨t, ht, rfl⟩ := eVal_support hm
      exact (hvs p hp).2 t ht
    · intro p hp
      have h9 := (hvs p hp).1
      refine ⟨by omega, fun P => ?_⟩
      change eSub _ (_ * P) = eVal _ * eSub _ P
      rw [map_mul, eSub, aeval_X, ite_eq_left h9]
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact ⟨sg u.1, u.2, (eMatOk_spec hT u hu).2, rfl⟩
  have h2 := sub_eq_zero.1 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
    Nat.not_lt_zero (m 10 + 0) (Nat.le_of_ble_eq_true (key m hm))))
  have h3 : ∀ P, eFor (eRec (fun _ => 0) P) = P := fun P => by
    have : eFor.comp (eRec fun _ => 0) = AlgHom.id ℤ _ := algHom_ext fun x => by
      rw [AlgHom.comp_apply, eRec, aeval_X, map_mul, map_pow, eFor, aeval_X, aeval_X,
        show (10 : Fin 11) = Fin.last 10 from rfl, Fin.snoc_last, Fin.snoc_castSucc, one_pow,
        mul_one]
      rfl
    exact DFunLike.congr_fun this P
  rw [← h2, eSub_table hP sg hT, h3]

/-! ### The shifted denominators -/

/-- The packed table of the `Dᵢ` after the substitution `k_a = Σ_b A a b (k'_b + w b p)`. -/
@[expose] def eDensS (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (A : Fin 3 → Fin 3 → ℤ)
    (w : Fin 3 → ℤ) : List DomPoly :=
  (List.finRange 9).map fun i =>
    let c := gShV w (gActV (L i) A)
    domSum 5 [eOne 0 (2 * e i * c - c * c), eDen (gActV (L i) A) (e i - c) fun _ => 0]

theorem gShE_gSv (w v : Fin 3 → ℤ) : gShE w (gSv v) = gSv v - C (gShV w v) := by
  have h : ∀ a, gShE w (gVarS a) = gVarS a - C (w a) := fun a => by
    rw [gVarS, gShE, aeval_X]; fin_cases a <;> simp [gTen, gSv_bas, gVarS]
  have hC : ∀ n : ℤ, gShE w (C n) = C n := (gShE w).commutes
  simp only [gSv, map_sum, map_mul, hC, h]
  simp only [gShV, Fin.sum_univ_three, C_add, C_mul]; ring

theorem gShE_gCv (w v u : Fin 3 → ℤ) : gShE w (gCv v u) = gCv v u + C (gShV w v) * gSv u +
    C (gShV w u) * gSv v - C (gShV w v) * C (gShV w u) := by
  have h : ∀ a b, gShE w (gVarC a b) =
      gVarC a b + C (w a) * gVarS b + C (w b) * gVarS a - C (w a) * C (w b) := fun a b => by
    rw [gVarC, gShE, aeval_X]
    fin_cases a <;> fin_cases b <;> simp [gTen, gCv_bas, gSv_bas, gVarC] <;> ring
  have hC : ∀ n : ℤ, gShE w (C n) = C n := (gShE w).commutes
  simp only [gCv, gSv, map_sum, map_mul, hC, h]
  simp only [gShV, Fin.sum_univ_three, C_add, C_mul]; ring

theorem eDensS_getD (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (A : Fin 3 → Fin 3 → ℤ)
    (w : Fin 3 → ℤ) (i : Fin 9) : eVal ((eDensS L e A w).getD i []) =
      eRec (fun _ => 0) (gShE w (gPhi A (gDen L e i))) := by
  have h : (eDensS L e A w).getD i [] = domSum 5 [eOne 0 (2 * e i * gShV w (gActV (L i) A) -
      gShV w (gActV (L i) A) * gShV w (gActV (L i) A)),
      eDen (gActV (L i) A) (e i - gShV w (gActV (L i) A)) fun _ => 0] := by simp [eDensS]
  have hC : ∀ n : ℤ, gShE w (C n) = C n := (gShE w).commutes
  have hR : ∀ n : ℤ, eRec (fun _ => 0) (C n) = (n : ERing) := (eRec fun _ => 0).commutes
  rw [h, domSum_eVal, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
    List.sum_nil, add_zero, eVal_eOne, eMono_zero, mul_one,
    eVal_eDen _ _ (fun _ => by norm_num), ← hR, ← map_add]
  congr 1
  simp only [gDen, map_sub, map_mul, gPhi_gCv, gPhi_gSv, gPhi_C, map_ofNat, hC, gShE_gSv, gShE_gCv]
  ring

theorem gShE_gScal (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (A : Fin 3 → Fin 3 → ℤ)
    (w : Fin 3 → ℤ) (sg : List ℤ → ℤ) (kk : List ℤ → Fin 9 → ℕ) (T : LinComb) :
    gShE w (gPhi A (gScal L e sg kk T)) =
      gScalP (fun i => gShE w (gPhi A (gDen L e i))) sg kk T := by
  have hC : ∀ n : ℤ, gShE w (C n) = C n := (gShE w).commutes
  have hd : ∀ p, gShE w (gDim p) = gDim p := fun p => by
    induction p with
    | nil => exact map_zero _
    | cons a p ih =>
      have h : gDim (a :: p) = C a + X 9 * gDim p := rfl
      rw [h, map_add, map_mul, hC, ih, show gShE w (X 9) = X 9 from aeval_X _ _]
  simp only [gScal, gScalP, gDenPow, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_prod, map_pow, gPhi_C, gPhi_gDim, hC, hd]

/-- **The expansion of the integrand in shifted loop momenta.** -/
theorem eExpand_shift {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {A : Fin 3 → Fin 3 → ℤ}
    {w : Fin 3 → ℤ} (sg : List ℤ → ℤ) {ν : List ℤ} {T : LinComb} (hT : eMatOk ν T = true)
    {vs : List (ℕ × ℕ)} (hD : eDensOk (eDensS L e A w) vs = true) {R : DomPoly}
    (h : eExpand (eDensS L e A w) true 0 vs (eMat sg ν T) = some R) :
    eFor (eVal R) = gShE w (gPhi A (gScal L e sg (gPow ν) T)) :=
  (eExpand_table (eDensS_getD L e A w) sg hT hD h).trans (gShE_gScal L e A w sg _ T).symm

/-- **The value of a Gaussian mean in the new loop momenta.** -/
theorem aeval_gE_shift {A : Fin 3 → Fin 3 → ℤ} {w : Fin 3 → ℤ} {x z : Fin 10 → ℂ}
    (h : ∀ v, x v = aeval z (gShS w (gPhi A (X v)))) (N : MvPolynomial (Fin 10) ℤ) :
    aeval x (gE N) = aeval z (gE (gShE w (gPhi A N))) := by
  rw [← gShS_gE, ← gPhi_gE]
  have : (aeval x : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] ℂ) =
      (aeval z).comp ((gShS w).comp (gPhi A)) := algHom_ext fun v => by
    rw [aeval_X, h]; rfl
  exact DFunLike.congr_fun this _

end QED.ThreeLoopE.SetEGauss
