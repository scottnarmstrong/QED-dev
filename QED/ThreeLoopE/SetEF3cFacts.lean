/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomFacts
public import QED.ThreeLoopE.SetEF3cLift
public import QED.ThreeLoopE.SetEGaussTop
public import QED.ThreeLoopE.SetEF3cChk11
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The facts about the numerator of f3c

`cNum` is the Gaussian mean `gE` of the integrand `cInt`. The mean preserves the weights of the loop
momenta, so the bounds for the exponents of `cNum` follow from the kernel checks on the integrand.

## Main statements

* `cNum_facts : CNumFacts cNum`
* `cNumSwap_facts : CNumFacts (cNumSwap cNum)`
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial SetEGauss QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-- The integrand of f3c for the lines `L`. -/
noncomputable def cInt (L : Fin 9 → Fin 3 → ℤ) : MvPolynomial (Fin 10) ℤ :=
  gScal L cExt cLiftSign (gPow cNuL) cLabels

theorem cLiftPow_eq (t : List ℤ) : cLiftPow t = gPow cNuL t := by
  funext i; fin_cases i <;> rfl

/-- **The numerator is the Gaussian mean of the integrand.** -/
theorem cNum_eq_gE : cNum = gE (cInt cLine) := by
  rw [cInt, gE_gScal, cNum_eq]
  simp only [cLiftPow_eq]

theorem gPhi_cNum (A : Fin 3 → Fin 3 → ℤ) : gPhi A cNum = gE (cInt (gAct cLine A)) := by
  rw [cNum_eq_gE, gPhi_gE, cInt, gPhi_gScal, cInt]

theorem gWt_apply (a b c : ℕ) (m : Fin 10 →₀ ℕ) : Finsupp.weight (gWt ![a, b, c]) m =
    m 0 * a + m 1 * b + m 2 * c + m 3 * (a + a) + m 4 * (a + b) + m 5 * (a + c) + m 6 * (b + b) +
      m 7 * (b + c) + m 8 * (c + c) := by
  rw [weight_eq]
  simp [Fin.sum_univ_succ, gWt, gTen]
  ring

/-- A weight bound for the integrand holds for the Gaussian mean. -/
theorem gE_bound {L : Fin 9 → Fin 3 → ℤ} {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8) {up : Bool} {N : ℕ}
    {vs : List (ℕ × ℕ)} (h : eBound L cExt cLiftSign cNuL cLabels ω up N vs = true) :
    ∀ m ∈ (gE (cInt L)).support, eDrop up N 0 (Finsupp.weight (gWt ω) m) = true := fun m hm => by
  obtain ⟨n, hn, h1⟩ := gE_support ω hm
  rw [h1]; exact eBound_sound hω h n hn

/-! ### Linear substitutions -/

/-- The substitution of integer combinations of the variables. -/
noncomputable def cLin (l : Fin 10 → List (ℤ × Fin 10)) :
    MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval fun x => ((l x).map fun p => C p.1 * X p.2).sum

/-- The exponent of `y` after a linear substitution is bounded by a weight before it. -/
theorem cLin_bound {l : Fin 10 → List (ℤ × Fin 10)} {w : Fin 10 → ℕ} {y : Fin 10}
    (h : ∀ x, ∀ p ∈ l x, p.2 = y → p.1 = 0 ∨ 2 ≤ w x) {P : MvPolynomial (Fin 10) ℤ} {N : ℕ}
    (hP : ∀ m ∈ P.support, Finsupp.weight w m ≤ N) :
    ∀ m ∈ (cLin l P).support, 2 * m y ≤ N := by
  classical
  intro m hm
  have hz : ∀ (w : Fin 10 → ℕ) (n : ℕ), LeWt w n 0 := fun w n m hm => by simp at hm
  obtain ⟨n, hn, h1⟩ := aeval_support (w := w) (w' := fun x => if x = y then 2 else 0)
    (fun x => by
      have h' := h x
      generalize l x = q at h'
      induction q with
      | nil => exact hz _ _
      | cons p q ih =>
        rw [List.map_cons, List.sum_cons]
        refine LeWt.add ?_ (ih fun p hp => h' p (List.mem_cons_of_mem _ hp))
        by_cases hp : p.2 = y
        · rcases h' p List.mem_cons_self hp with h0 | h0
          · rw [h0, C_0, zero_mul]; exact hz _ _
          · exact LeWt.C_mul_X _ (by simpa [hp] using h0)
        · exact LeWt.C_mul_X _ (by simp [hp])) hm
  have h2 : Finsupp.weight (fun x => if x = y then 2 else 0) m = 2 * m y := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  rw [h2] at h1
  exact h1.trans (hP n hn)

/-- The corner `(μ, ν)` as a linear substitution. -/
def cCorL (μ ν : ℤ) : Fin 10 → List (ℤ × Fin 10) :=
  ![[(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)], [(1, 4), (-μ, 3), (-ν, 5)], [(1, 5)],
    [(1, 6), (-2 * μ, 4), (-2 * ν, 7), (μ ^ 2, 3), (2 * (μ * ν), 5), (ν ^ 2, 8)],
    [(1, 7), (-μ, 5), (-ν, 8)], [(1, 8)], [(1, 9)]]

/-- The corner `(1, ν)` after the change to the momenta `cA12`. -/
def cCorL1 (ν : ℤ) : Fin 10 → List (ℤ × Fin 10) :=
  ![[(1, 0)], [(1, 1), (1, 0)], [(1, 2)], [(1, 3)], [(1, 4), (-ν, 5)], [(1, 5)],
    [(1, 6), (-2 * ν, 7), (ν ^ 2, 8)], [(1, 7), (-ν, 8)], [(1, 8)], [(1, 9)]]

/-- The corner `(μ, 1)` after the change to the momenta `cA32`. -/
def cCorL3 (μ : ℤ) : Fin 10 → List (ℤ × Fin 10) :=
  ![[(1, 0)], [(1, 1), (1, 2)], [(1, 2)], [(1, 3)], [(1, 4), (-μ, 3)], [(1, 5)],
    [(1, 6), (-2 * μ, 4), (μ ^ 2, 3)], [(1, 7), (-μ, 5)], [(1, 8)], [(1, 9)]]

theorem cCorner_eq (μ ν : ℤ) : cCorner μ ν = cLin (cCorL μ ν) := by
  refine algHom_ext fun x => ?_
  rw [cCorner, cLin, aeval_X, aeval_X]
  fin_cases x <;> simp [cCorL] <;> ring

theorem cCorner_eq1 (ν : ℤ) (P : MvPolynomial (Fin 10) ℤ) :
    cCorner 1 ν P = cLin (cCorL1 ν) (gPhi cA12 P) := by
  have h : cCorner 1 ν = (cLin (cCorL1 ν)).comp (gPhi cA12) := by
    refine algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, gPhi_X, cCorner, aeval_X]
    fin_cases x <;> simp [gTen, cA12, gSv, gCv, gVarS, gVarC, Fin.sum_univ_three, cLin, cCorL1] <;>
      ring
  rw [h]; rfl

theorem cCorner_eq3 (μ : ℤ) (P : MvPolynomial (Fin 10) ℤ) :
    cCorner μ 1 P = cLin (cCorL3 μ) (gPhi cA32 P) := by
  have h : cCorner μ 1 = (cLin (cCorL3 μ)).comp (gPhi cA32) := by
    refine algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, gPhi_X, cCorner, aeval_X]
    fin_cases x <;> simp [gTen, cA32, gSv, gCv, gVarS, gVarC, Fin.sum_univ_three, cLin, cCorL3] <;>
      ring
  rw [h]; rfl

private theorem lt8 {a b c : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) :
    ∀ i, (![a, b, c] : Fin 3 → ℕ) i < 8 := fun i => by
  fin_cases i <;> assumption

private theorem le_of_drop {N a : ℕ} (h : eDrop true (N + 1) 0 a = true) : a ≤ N :=
  Nat.le_of_lt_succ (Nat.le_of_ble_eq_true h)

/-- The bounds for the diagonal covariances at the four corners. -/
theorem cNum_diag {μ ν : ℤ} (hμ : μ ∈ ({0, 1} : Set ℤ)) (hν : ν ∈ ({0, 1} : Set ℤ)) :
    CDiag μ ν cNum := by
  have l8 : ∀ i, (![1, 0, 0] : Fin 3 → ℕ) i < 8 := lt8 (by norm_num) (by norm_num) (by norm_num)
  have l8' : ∀ i, (![0, 0, 1] : Fin 3 → ℕ) i < 8 := lt8 (by norm_num) (by norm_num) (by norm_num)
  have b1 : ∀ m ∈ cNum.support, Finsupp.weight (gWt ![1, 0, 0]) m ≤ 9 := fun m hm =>
    le_of_drop (gE_bound l8 chkW1 m (by rwa [← cNum_eq_gE]))
  have b2 : ∀ m ∈ cNum.support, Finsupp.weight (gWt ![0, 1, 0]) m ≤ 9 := fun m hm =>
    le_of_drop (gE_bound (lt8 (by norm_num) (by norm_num) (by norm_num)) chkW2 m
      (by rwa [← cNum_eq_gE]))
  have b3 : ∀ m ∈ cNum.support, Finsupp.weight (gWt ![0, 0, 1]) m ≤ 9 := fun m hm =>
    le_of_drop (gE_bound l8' chkW3 m (by rwa [← cNum_eq_gE]))
  have c1 : ∀ m ∈ (gPhi cA12 cNum).support, Finsupp.weight (gWt ![1, 0, 0]) m ≤ 6 := fun m hm =>
    le_of_drop (gE_bound l8 chkE12 m (by rwa [← gPhi_cNum]))
  have c3 : ∀ m ∈ (gPhi cA32 cNum).support, Finsupp.weight (gWt ![0, 0, 1]) m ≤ 6 := fun m hm =>
    le_of_drop (gE_bound l8' chkE32 m (by rwa [← gPhi_cNum]))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · rcases hμ with rfl | rfl
    · rw [cCorner_eq] at hm
      have := cLin_bound (w := gWt ![1, 0, 0]) (y := 3)
        (by rcases hν with rfl | rfl <;> decide) b1 m hm
      simp; omega
    · rw [cCorner_eq1] at hm
      have := cLin_bound (w := gWt ![1, 0, 0]) (y := 3)
        (by rcases hν with rfl | rfl <;> decide) c1 m hm
      simp; omega
  · rw [cCorner_eq] at hm
    have := cLin_bound (w := gWt ![0, 1, 0]) (y := 6)
      (by rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl <;> decide) b2 m hm
    omega
  · rcases hν with rfl | rfl
    · rw [cCorner_eq] at hm
      have := cLin_bound (w := gWt ![0, 0, 1]) (y := 8)
        (by rcases hμ with rfl | rfl <;> decide) b3 m hm
      simp; omega
    · rw [cCorner_eq3] at hm
      have := cLin_bound (w := gWt ![0, 0, 1]) (y := 8)
        (by rcases hμ with rfl | rfl <;> decide) c3 m hm
      simp; omega

/-! ### The leading part -/

theorem eMul_exact {D p : DomPoly} (hD : eSmall D = true) (hp : eSmall p = true) :
    eVal (eMul (fun _ => true) D p) = eVal D * eVal p := by
  have := eMul_val (keep := fun _ => true) (S := ⊥) (fun _ _ h => by cases h) (eSmall_spec hD)
    (eSmall_spec hp)
  exact (sub_eq_zero.1 (AddSubgroup.mem_bot.1 this)).symm

private theorem digit_pow : ∀ v < 9, ∀ a < 16, ∀ k < 11, domDigit k (a * domVar v) =
    if k = v then a else 0 := by decide +kernel

private theorem small_pow : ∀ v < 9, ∀ a < 16, domSmall (a * domVar v) = true := by
  decide +kernel

theorem eFor_pow (v : Fin 10) (hv : v.val < 9) {a : ℕ} (ha : a < 16) :
    eFor (eMono (a * domVar v.val)) = X v ^ a := by
  have h : eMono (a * domVar v.val) = X v.castSucc ^ a := by
    rw [eMono, Finset.prod_eq_single v.castSucc]
    · rw [digit_pow v hv a ha _ (by omega)]; simp
    · intro k _ hk
      have h : (k : ℕ) ≠ v := fun h => hk (Fin.ext h)
      rw [digit_pow v hv a ha _ k.2, ite_eq_right h, pow_zero]
    · simp
  rw [h, map_pow, eFor_X]

/-- The test of the rows of the table `cGTable`. -/
noncomputable def cRowOk (r : ℕ × ℕ × ℕ × List ℤ) : Bool :=
  (Nat.blt r.1 16 && (Nat.blt r.2.1 16 && Nat.blt r.2.2.1 16)) &&
    ((domSmall (r.2.1 * domVar 7 + r.2.2.1 * domVar 8) && domSmall (cGKey r)) &&
      (eSmall (eCo 1 0 r.2.2.2) && Nat.blt r.2.2.2.length 16))

theorem cGTable_ok : ∀ r ∈ cGTable, cRowOk r = true := by decide +kernel

theorem eFor_eDimP (p : Poly) : eFor (eDimP p) = cDim p := by
  induction p with
  | nil => exact map_zero _
  | cons a p ih =>
    have h : eDimP (a :: p) = (a : ERing) + X 9 * eDimP p := rfl
    have h' : cDim (a :: p) = C a + X 9 * cDim p := rfl
    have h9 : eFor (X 9) = X 9 := eFor_X 9
    rw [h, h', map_add, map_mul, h9, ih, map_intCast, ← map_intCast (C : ℤ →+* _), Int.cast_id]

theorem cGL_val : eFor (eVal cGL) =
    (cGTable.map fun r => cDim r.2.2.2 * (X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1)).sum := by
  rw [cGL, eVal_tree, List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have h := cGTable_ok r hr
  simp only [cRowOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := h
  have b1 : r.1 < 16 := Nat.le_of_ble_eq_true h1
  have b2 : r.2.1 < 16 := Nat.le_of_ble_eq_true h2
  have b3 : r.2.2.1 < 16 := Nat.le_of_ble_eq_true h3
  have b4 : r.2.2.2.length < 16 := Nat.le_of_ble_eq_true h7
  have k6 : eFor (eMono (r.1 * domVar 6)) = X 6 ^ r.1 := eFor_pow 6 (by decide) b1
  have k7 : eFor (eMono (r.2.1 * domVar 7)) = X 7 ^ r.2.1 := eFor_pow 7 (by decide) b2
  have k8 : eFor (eMono (r.2.2.1 * domVar 8)) = X 8 ^ r.2.2.1 := eFor_pow 8 (by decide) b3
  have hk : eFor (eMono (cGKey r)) = X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1 := by
    rw [cGKey, eMono_add (small_pow 6 (by norm_num) _ b1) h4,
      eMono_add (small_pow 7 (by norm_num) _ b2) (small_pow 8 (by norm_num) _ b3), map_mul, map_mul,
      k6, k7, k8]
    ring
  have hc := eVal_eCo (sg := 1) (p := r.2.2.2) (j := 0) (by omega)
  rw [zero_mul] at hc
  simp only [Function.comp_apply]
  rw [eShift_exact h5 (eSmall_spec h6), hc, map_mul, map_mul, map_mul, map_mul, map_intCast, hk,
    eFor_eDimP, map_pow, pow_zero]
  push_cast; ring

/-- **The packed leading part.** -/
theorem eVal_cLeadL : eFor (eVal cLeadL) = cLeadP := by
  have m1 : eMono 1 = X 0 := eMono_var 0
  have m2 : eMono 2 = X 0 * X 0 := by
    rw [eMono_sub (v := 0) (by norm_num) (by decide)]; exact congrArg _ m1
  have m9 : eMono (domVar 9) = X 9 := eMono_var 9
  have m92 : eMono (domVar 9 + 2) = X 9 * (X 0 * X 0) := by
    rw [eMono_add (by decide +kernel) (by decide +kernel), m9, m2]
  have x0 : eFor (X 0) = X 0 := eFor_X 0
  have x9 : eFor (X 9) = X 9 := eFor_X 9
  have key : eVal cLeadL = (cLeadF.map eVal).prod * eVal cGL := by
    simp only [cLeadL, cLeadF, List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    iterate 7 rw [eMul_exact (by decide +kernel) (by decide +kernel)]
    ring
  rw [key, map_mul, cGL_val, cLeadP]
  congr 1
  simp only [cLeadF, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, eVal_cons,
    eVal_nil, eMono_zero, m1, m2, m9, m92, map_mul, map_add, map_intCast, map_one, map_zero, x0, x9]
  push_cast
  ring

/-- The degree and the leading part, for the lines `L`. -/
theorem lead_of_top {L : Fin 9 → Fin 3 → ℤ} {vs us : List (ℕ × ℕ)}
    (h : eTop L cExt cLiftSign cNuL cLabels ![0, 1, 1] 12 vs [1, 2, 4, 5] us cLeadL = true) :
    ∀ m ∈ (gE (cInt L) - cLeadP).support, m 6 + m 7 + m 8 ≤ 5 := fun m hm => by
  rw [← eVal_cLeadL] at hm
  have h1 := eTop_sound (lt8 (by norm_num) (by norm_num) (by norm_num)) h m hm
  rw [gWt_apply] at h1
  rcases h1 with h1 | ⟨h1, x, hx, hx0⟩
  · omega
  · have hx' : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext))
    rcases hx' with rfl | rfl | rfl | rfl <;> omega

/-- **The facts about the numerator of f3c.** -/
theorem cNum_facts : CNumFacts cNum := by
  have l8 : ∀ i, (![1, 1, 1] : Fin 3 → ℕ) i < 8 := lt8 (by norm_num) (by norm_num) (by norm_num)
  have h111 : (fun _ => 1 : Fin 3 → ℕ) = ![1, 1, 1] := by funext i; fin_cases i <;> rfl
  refine ⟨fun m hm => ?_, ?_, fun μ hμ ν hν => cNum_diag hμ hν, fun m hm => ?_, fun m hm => ?_⟩
  · rw [cNum_eq_gE] at hm
    have h1 := eSeven_sound chkSeven m hm
    rw [h111, gWt_apply] at h1
    omega
  · rw [cNum_eq_gE]; exact lead_of_top chkP
  · rw [cNum_eq_gE] at hm
    have h1 : 1 ≤ _ := Nat.le_of_ble_eq_true
      (gE_bound (lt8 (by norm_num) (by norm_num) (by norm_num)) chkOne1 m hm)
    rw [gWt_apply] at h1
    omega
  · rw [cNum_eq_gE] at hm
    have h1 : 5 ≤ _ := Nat.le_of_ble_eq_true (gE_bound l8 chkSoft m hm)
    rw [gWt_apply] at h1
    omega

/-! ### The reflected numerator -/

/-- The exchange of the variables. -/
def cPerm : Fin 10 → Fin 10 := ![2, 1, 0, 8, 7, 5, 6, 4, 3, 9]

theorem cPerm_invol : Function.Involutive cPerm := fun x => by
  revert x; decide

/-- The exponents of the reflected polynomial. -/
theorem cNumSwap_support {P : MvPolynomial (Fin 10) ℤ} {m : Fin 10 →₀ ℕ}
    (hm : m ∈ (cNumSwap P).support) : ∃ n ∈ P.support, ∀ x, m x = n (cPerm x) := by
  classical
  have h : m ∈ (rename cPerm P).support := hm
  rw [support_rename_of_injective cPerm_invol.injective] at h
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
  refine ⟨n, hn, fun x => ?_⟩
  conv_lhs => rw [← cPerm_invol x]
  exact Finsupp.mapDomain_apply_of_injective cPerm_invol.injective _ _

theorem cCorner_swap (μ ν : ℤ) (P : MvPolynomial (Fin 10) ℤ) :
    cCorner μ ν (cNumSwap P) = cNumSwap (cCorner ν μ P) := by
  have h : (cCorner μ ν).comp cNumSwap = cNumSwap.comp (cCorner ν μ) := by
    refine algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, cNumSwap, rename_X, cCorner, cCorner, aeval_X,
      aeval_X]
    fin_cases x <;> simp [map_ofNat] <;> ring
  exact DFunLike.congr_fun h P

theorem cNumSwap_eq : cNumSwap = gPhi cASwap := by
  refine algHom_ext fun x => ?_
  rw [gPhi_X, cNumSwap, rename_X]
  fin_cases x <;> simp [gTen, cASwap, gSv, gCv, gVarS, gVarC, Fin.sum_univ_three]

/-- **The facts about the reflected numerator of f3c.** -/
theorem cNumSwap_facts : CNumFacts (cNumSwap cNum) := by
  have p : ∀ {m n : Fin 10 →₀ ℕ}, (∀ x, m x = n (cPerm x)) → m 0 = n 2 ∧ m 1 = n 1 ∧ m 2 = n 0 ∧
      m 3 = n 8 ∧ m 4 = n 7 ∧ m 5 = n 5 ∧ m 6 = n 6 ∧ m 7 = n 4 ∧ m 8 = n 3 := fun h =>
    ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩
  refine ⟨fun m hm => ?_, ?_, fun μ hμ ν hν => ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩,
    fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    have := cNum_facts.deg n hn; have := p h; omega
  · rw [cNumSwap_eq, gPhi_cNum]; exact lead_of_top chkQ
  · rw [cCorner_swap] at hm
    obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    rw [(p h).2.2.2.1]; exact (cNum_diag hν hμ).diag₃ n hn
  · rw [cCorner_swap] at hm
    obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    rw [(p h).2.2.2.2.2.2.1]; exact (cNum_diag hν hμ).diag₂ n hn
  · rw [cCorner_swap] at hm
    obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    rw [(p h).2.2.2.2.2.2.2.2]; exact (cNum_diag hν hμ).diag₁ n hn
  · obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    rw [cNum_eq_gE] at hn
    have h1 : 1 ≤ _ := Nat.le_of_ble_eq_true
      (gE_bound (lt8 (by norm_num) (by norm_num) (by norm_num)) chkOne3 n hn)
    rw [gWt_apply] at h1
    have := p h; omega
  · obtain ⟨n, hn, h⟩ := cNumSwap_support hm
    have := cNum_facts.soft n hn; have := p h; omega

end QED.ThreeLoopE.SetEF3c
