/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalSector
public import QED.ThreeLoopE.SetEMastersI4Def
public import QED.DimReg.TwoLoopBridgeLP

/-!
# The finite dotted companions as projective integrals

With one line squared the Lee–Pomeransky integral of a six-line master converges for
`|re ε| < 1/40`. If `G = U + F` with `U`, `F` homogeneous of degrees `3` and `4`, the radial Beta
integral gives

  `∫_{(0,∞)⁶} x_j (U + F)^(-d/2) = Γ(1 + 3ε) Γ(1 - 4ε) / Γ(2 - ε) ∫_Δ x_j U^(-1+4ε) F^(-1-3ε)`

over the five-dimensional simplex `Δ` (`SetESixLine.lp_true_eq_simplex`). This is the form in which
the dotted companions `setEI6F`, `setEI7F` are defined.
-/

public section

open Complex MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.Sector QED.ThreeLoopD
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.ChengWu (openSimplex mem_openSimplex)
open QED.Integration.TwoLoop (simplexPoint_last simplexPoint_castSucc)

namespace QED.ThreeLoopE

/-- The total degree of a term. -/
@[expose] def setESixDegree (t : List ℕ × ℕ) : ℕ :=
  ((List.finRange 6).map fun i : Fin 6 => t.1.getD i 0).sum

/-- The homogeneous part of degree `k`. -/
@[expose] def setESixPart (G : NPoly) (k : ℕ) : NPoly := G.filter fun t => setESixDegree t == k

/-- All terms have degree `3` or `4`, and both degrees occur. -/
@[expose] def setESixDegreesOk (G : NPoly) : Bool :=
  (G.all fun t => setESixDegree t == 3 || setESixDegree t == 4) &&
    !(setESixPart G 3).isEmpty && !(setESixPart G 4).isEmpty

private theorem setESixPart_homogeneous (G : NPoly) (k : ℕ) :
    (NPoly.toMv (N := 6) (setESixPart G k)).IsHomogeneous k := by
  have h (l : NPoly) (hl : ∀ t ∈ l, setESixDegree t = k) :
      (NPoly.toMv (N := 6) l).IsHomogeneous k := by
    induction l with
    | nil => exact isHomogeneous_zero _ _ _
    | cons t l ih =>
      change (C (t.2 : ℝ) * (∏ i : Fin 6, X i ^ t.1.getD i 0) + NPoly.toMv l).IsHomogeneous k
      refine IsHomogeneous.add ?_ (ih fun s hs => hl s (List.mem_cons_of_mem t hs))
      have hd : 0 + ∑ i : Fin 6, 1 * t.1.getD i 0 = k := by
        rw [← hl t List.mem_cons_self, setESixDegree, sum_map_finRange]
        simp only [zero_add, one_mul]
      rw [← hd]
      exact (isHomogeneous_C _ _).mul
        (IsHomogeneous.prod _ _ _ fun i _ => (isHomogeneous_X ℝ i).pow _)
  exact h _ fun t ht => by simpa using (List.mem_filter.mp ht).2

private theorem eval_parts (l : NPoly) (x : Fin 6 → ℝ)
    (h : ∀ t ∈ l, setESixDegree t = 3 ∨ setESixDegree t = 4) :
    NPoly.eval (setESixPart l 3) x + NPoly.eval (setESixPart l 4) x = l.eval x := by
  induction l with
  | nil => simp [setESixPart, NPoly.eval]
  | cons t l ih =>
    have hl := ih fun s hs => h s (List.mem_cons_of_mem t hs)
    simp only [setESixPart, NPoly.eval] at hl ⊢
    rcases h t List.mem_cons_self with ht | ht <;>
      simp only [List.filter_cons, ht, List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte,
        show ((3 : ℕ) == 4) = false from rfl, show ((4 : ℕ) == 3) = false from rfl,
        Bool.false_eq_true] <;>
      linarith

namespace SetESixLine

variable (M : SetESixLine)

private noncomputable def family : FeynmanFamily 6 :=
  ⟨3, NPoly.toMv (setESixPart M.G 3), NPoly.toMv (setESixPart M.G 4)⟩

private theorem family_lpPoly (hd : setESixDegreesOk M.G = true) :
    M.family.lpPoly = fun x => M.G.eval x := by
  funext x
  simp only [setESixDegreesOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hd
  rw [FeynmanFamily.lpPoly, map_add]
  change eval x (NPoly.toMv _) + eval x (NPoly.toMv _) = _
  rw [NPoly.eval_toMv, NPoly.eval_toMv, eval_parts _ _ hd.1.1]

private theorem part_pos {k : ℕ} (hk : (setESixPart M.G k).isEmpty = false) {x : Fin 6 → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < eval x (NPoly.toMv (setESixPart M.G k)) := by
  rw [NPoly.eval_toMv]
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (by simpa using hk)
  exact NPoly.eval_pos_of_mem ht
    (Nat.pos_of_ne_zero (M.coef_ne t (List.mem_filter.mp ht).1)) (mem_posOrthant.mpr hx)

/-- **The radial integration.** If `G = U + F` with the parts of degree `3` and `4` equal to `U`
and `F`, the integral with the squared line is a Beta factor times the projective integral. -/
theorem lp_true_eq_simplex (hd : setESixDegreesOk M.G = true) {U F : (Fin 6 → ℝ) → ℝ}
    (hU : ∀ x, NPoly.eval (setESixPart M.G 3) x = U x)
    (hF : ∀ x, NPoly.eval (setESixPart M.G 4) x = F x)
    {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    M.lp true ε = Gamma (1 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (2 - ε) *
      ∫ x in openSimplex 5, (simplexPoint x M.dot : ℂ) *
        (U (simplexPoint x) : ℂ) ^ (-1 + 4 * ε) * (F (simplexPoint x) : ℂ) ^ (-1 - 3 * ε) := by
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hε
  have hd' := hd
  simp only [setESixDegreesOk, Bool.and_eq_true, Bool.not_eq_true'] at hd'
  have hsum : ∑ i, M.nu true i = 7 := by
    simp_rw [M.nu_eq]
    simp [Finset.sum_add_distrib]
    norm_num
  have ha : M.family.projA (M.nu true) (4 - 2 * ε) = 1 + 3 * ε := by
    rw [FeynmanFamily.projA, hsum, family]
    push_cast
    ring
  have hb : M.family.projB (M.nu true) (4 - 2 * ε) = 1 - 4 * ε := by
    rw [FeynmanFamily.projB, hsum, family]
    push_cast
    ring
  have hconv := M.lpConvergent true hε (Or.inl rfl)
  rw [M.lp_eq_integral true hε (Or.inl rfl), ← M.family_lpPoly hd]
  rw [← M.family_lpPoly hd] at hconv
  rw [LPChange.lpIntegral_eq_proj M.family _ _
    ⟨setESixPart_homogeneous _ 3, setESixPart_homogeneous _ 4⟩
    (fun x hx => M.part_pos hd'.1.2 hx) (fun x hx => M.part_pos hd'.2 hx)
    (by rw [ha]; simp; linarith) (by rw [hb]; simp; linarith) hconv, ha, hb,
    show (4 - 2 * ε) / 2 = 2 - ε by ring]
  congr 2
  funext x
  have hp : (∏ i, (simplexPoint x i : ℂ) ^ (M.nu true i - 1)) = simplexPoint x M.dot := by
    rw [Finset.prod_eq_single M.dot]
    · simp [M.nu_eq]
    · intro i _ hi
      simp [M.nu_eq, hi]
    · simp
  have hUx : eval (simplexPoint x) M.family.U = U (simplexPoint x) := by
    rw [← hU]
    exact NPoly.eval_toMv _ _
  have hFx : eval (simplexPoint x) M.family.F = F (simplexPoint x) := by
    rw [← hF]
    exact NPoly.eval_toMv _ _
  rw [FeynmanFamily.projIntegrand, ha, hb, hp, hUx, hFx, neg_sub, neg_add, ← sub_eq_add_neg,
    show 4 * ε - 1 = -1 + 4 * ε by ring]

/-- The normalized companion is `Γ(1 + 3ε) / Γ(1 + ε)³` times the projective integral. -/
theorem master_true_eq {ε P : ℂ} (hε : |ε.re| < 1 / 40)
    (hP : M.lp true ε = Gamma (1 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (2 - ε) * P) :
    M.master true ε = lr96LoopFactor (4 - 2 * ε) ^ 3 * (Gamma (1 + 3 * ε) * P) / lr96C ε := by
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hε
  have h1 : Gamma (2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 : Gamma (1 - 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [master, lr96, hP, show (4 - 2 * ε) / 2 = 2 - ε by ring, ite_eq_left rfl,
    show 2 * (4 - 2 * ε) - 7 = 1 - 4 * ε by ring]
  congr 2
  rw [← mul_assoc, div_mul_div_comm, mul_comm (Gamma (1 - 4 * ε)) (Gamma (2 - ε)),
    mul_comm (Gamma (1 + 3 * ε)) (Gamma (1 - 4 * ε)), ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero h1 h2)]

end SetESixLine

/-! ### The simplex in nested coordinates -/

private def setESixCoords : (Fin 5 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))))))

private theorem measurePreserving_setESixCoords : MeasurePreserving setESixCoords := by
  unfold setESixCoords
  exact ((((MeasurePreserving.id volume).prod
    ((((MeasurePreserving.id volume).prod
      ((((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0))

private theorem setESixCoords_apply (x : Fin 5 → ℝ) :
    setESixCoords x = (x 0, x 1, x 2, x 3, x 4) := rfl

/-- An integral over the simplex in the nested coordinates of the dotted integrals. -/
theorem setIntegral_i4Dom_eq_openSimplex (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) :
    ∫ x in i4Dom, f x = ∫ x in openSimplex 5, f (x 0, x 1, x 2, x 3, x 4) := by
  have h : setESixCoords ⁻¹' i4Dom = openSimplex 5 := by
    ext x
    simp [setESixCoords_apply, i4Dom, mem_openSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ,
      add_assoc, and_assoc]
  rw [← measurePreserving_setESixCoords.setIntegral_preimage_emb
    setESixCoords.measurableEmbedding, h]
  rfl

/-- The barycentric point with the last coordinate written out. -/
theorem simplexPoint_five (x : Fin 5 → ℝ) :
    simplexPoint x = ![x 0, x 1, x 2, x 3, x 4, 1 - (x 0 + x 1 + x 2 + x 3 + x 4)] := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [simplexPoint_last, Fin.sum_univ_five]
    rfl
  · rw [simplexPoint_castSucc]
    fin_cases j <;> rfl

end QED.ThreeLoopE
