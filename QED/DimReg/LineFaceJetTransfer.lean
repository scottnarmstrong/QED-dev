/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFaceRelabel

/-!
# First-order transfer to a face family

Differentiating a polynomial power raises the dimension by two.
Each monomial of the restricted derivative then raises the active label,
and the two Gamma normalizations give the Pochhammer factors.
-/

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector
  (atRe halfPlane Irr poch inv_Gamma_eq_poch eventually_list
    meromorphicOn_list_sum)

public section

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N M : ℕ}

private theorem val_pos_lineFace (F : LineFamily M) (m : Fin M → ℤ)
    (hm : ∀ i, 1 ≤ m i) {d : ℂ} (hd : Irr d) :
    F.val m d = F.activeFactor m d * F.Jline m d 0 := by
  have he := tendsto_nhds_unique (F.tendsto_Iline m hd)
    ((F.continuousAt_Iline_pos hm hd).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [LineFamily.Iline, LineFamily.normF, LineFamily.activeFactor,
    lineD, lineNu, mul_zero, add_zero, max_eq_right (hm _)] using he

private theorem eventually_convergent_lineFace (F : LineFamily M) (v : Fin M → ℕ)
    (h : ℕ)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v i : ℝ) * l.re - 1)) *
        F.S.G.eval x ^ (-(s + h * l.re))) (posOrthant M))
    (m : Fin M → ℤ) (d : ℂ) :
    ∀ᶠ l in atRe, LPConvergent (fun x => F.S.G.eval x) (lineNu v m l) (lineD h d l) := by
  filter_upwards [hbase (fun i => (m i : ℝ)) (d.re / 2)] with l hl
  apply (lpConvergent_iff_re (continuous_npolyEval F.S.G).measurable F.pos _ _).mpr
  have hν (i : Fin M) : (lineNu v m l i).re = (m i : ℝ) + (v i : ℝ) * l.re := by
    simp [lineNu, mul_re]
  have hD : (lineD h d l).re / 2 = d.re / 2 + h * l.re := by
    simp [lineD, mul_re]
    ring
  simpa only [hν, hD] using hl

private theorem activeFactor_jet_lineFace (F : LineFamily N) (F' : LineFamily M)
    (hLp : F.Lp = F'.Lp) (n : Fin N → ℤ) (b : Fin N)
    (hmin : ∀ i, -1 ≤ n i) (hneg : ∀ i, n i = -1 ↔ some b = some i)
    (g : Fin M ↪ Fin N) (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (a : Fin M → ℕ) (hdeg : ∑ i, a i + 1 ≤ F.Lp) {d : ℂ} (hd : Irr d) :
    d / 2 * F.activeFactor n d =
      poch (F.Lp * d / 2 - ∑ i, (n (g i) : ℂ) + 1) (F.Lp - 1 - ∑ i, a i) *
        (∏ i, poch (n (g i) : ℂ) (a i)) *
        F'.activeFactor (fun i => n (g i) + a i) (d + 2) := by
  let z : ℂ := F.Lp * d / 2 - ∑ i, (n (g i) : ℂ) + 1
  let k : ℕ := F.Lp - 1 - ∑ i, a i
  have hdz : d / 2 ≠ 0 := div_ne_zero (by simpa using hd 0) (by norm_num)
  have hγ : Gamma ((d + 2) / 2) = d / 2 * Gamma (d / 2) := by
    rw [show (d + 2) / 2 = d / 2 + 1 by ring, Gamma_add_one _ hdz]
  have hk : k + (∑ i, a i) + 1 = F.Lp := by unfold k; omega
  have hkC : (k : ℂ) + (∑ i, (a i : ℂ)) + 1 = F.Lp := by exact_mod_cast hk
  have hshift : (F'.Lp : ℂ) * (d + 2) / 2 - ∑ i, ((n (g i) + (a i : ℤ) : ℤ) : ℂ) =
      z + (k : ℂ) := by
    rw [← hLp]
    push_cast
    rw [Finset.sum_add_distrib]
    unfold z
    linear_combination -hkC
  have hprod :
      ∏ i, (Gamma (n (g i) : ℤ))⁻¹ =
        (∏ i, poch (n (g i) : ℂ) (a i)) *
          ∏ i, (Gamma (max 1 (n (g i) + a i) : ℤ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hp := (ha (g i)).mp ⟨i, rfl⟩
    rw [max_eq_right (by omega : 1 ≤ n (g i) + (a i : ℤ)), Int.cast_add, Int.cast_natCast]
    exact inv_Gamma_eq_poch _ _
  unfold LineFamily.activeFactor
  rw [sum_label_lineFace n (some b) hmin hneg g ha, prod_gamma_lineFace n g ha,
    hshift, hγ, hprod]
  simp only [Option.toList_some, List.length_cons, List.length_nil, zero_add, Nat.cast_one]
  rw [show (F.Lp : ℂ) * d / 2 - ((∑ i, (n (g i) : ℂ)) - 1) = z by unfold z; ring]
  change d / 2 * (Gamma (d / 2) * (Gamma z)⁻¹ * _) = poch z k * _ * _
  rw [inv_Gamma_eq_poch z k]
  ring

/-- (A0-5) First-order face transfer: at a label with one entry `-1` (at `b`), the value is a
finite combination of face-family values in dimension `d + 2`, indexed by the monomials of the
restricted derivative `∂_b G` (the generic `coef8` at `k = 1`, `j = 1`). -/
theorem LineFamily.val_eq_sum_val_face_jet (F : LineFamily N) (F' : LineFamily M)
    (hLp : F.Lp = F'.Lp) (g : Fin M ↪ Fin N)
    (hG : ∀ x ∈ posOrthant M, F'.S.G.eval x = F.S.G.eval (mellinZeroExtend g x))
    (n : Fin N → ℤ) (b : Fin N) (hb : n b = -1) (hn : ∀ i, i ≠ b → 0 ≤ n i)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (R : List ((Fin M → ℕ) × ℝ))
    (hR : ∀ x ∈ posOrthant M,
      MvPolynomial.eval (mellinZeroExtend g x) (MvPolynomial.pderiv b (F.S.G.toMv (N := N))) =
        (R.map fun t => t.2 * ∏ i, x i ^ t.1 i).sum)
    (hdeg : ∀ t ∈ R, ∑ i, t.1 i + 1 ≤ F.Lp)
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ F.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin M → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v i : ℝ) * l.re - 1)) *
        F'.S.G.eval x ^ (-(s + h * l.re))) (posOrthant M))
    {d : ℂ} (hd : Irr d) :
    F.val n d = (R.map fun t => (t.2 : ℂ) *
      poch (F.Lp * d / 2 - ∑ i, (n (g i) : ℂ) + 1) (F.Lp - 1 - ∑ i, t.1 i) *
      (∏ i, poch (n (g i) : ℂ) (t.1 i)) *
      F'.val (fun i => n (g i) + t.1 i) (d + 2)).sum := by
  classical
  have hp (i : Fin M) : 0 < n (g i) := (ha (g i)).mp ⟨i, rfl⟩
  have hmin (i : Fin N) : -1 ≤ n i := by
    by_cases hi : i = b
    · simp [hi, hb]
    · have := hn i hi
      omega
  have hneg (i : Fin N) : n i = -1 ↔ some b = some i := by
    by_cases hi : i = b
    · simp [hi, hb]
    · have := hn i hi
      simp [Ne.symm hi, show n i ≠ -1 by omega]
  let u := lineFaceSlope g v
  obtain ⟨K, σ, hg⟩ := exists_equiv_lineFaceEmb g
  obtain ⟨J, hJ, hC, hval, hfar⟩ := F.exists_mellinActiveLine_jet σ n (some b) hmin hneg hd
    u h hh g hg ha (fun x hx => hG x hx ▸ F'.pos x hx) hlin (lineFaceSlope_off g v)
    (fun c s => by
      filter_upwards [hbase c s] with l hl
      apply (integrableOn_congr_fun _ (measurableSet_posOrthant M)).mp hl
      intro x hx
      simp only [u, lineFaceSlope_apply, hG x hx])
  let m (t : (Fin M → ℕ) × ℝ) (i : Fin M) := n (g i) + (t.1 i : ℤ)
  have hm (t : (Fin M → ℕ) × ℝ) (i : Fin M) : 1 ≤ m t i := by
    unfold m
    have := hp i
    omega
  have hd' : Irr (d + 2) := by simpa using irr_add_two_mul hd 1
  have hconv t := eventually_convergent_lineFace F' v h hbase (m t) (d + 2)
  choose Y hY hCY hY0 hYfar using fun t =>
    F'.exists_lpLine_pos_of_eventually_converges v h (m t) (hm t) hd' (hconv t)
  let c (t : (Fin M → ℕ) × ℝ) (l : ℂ) := -(lineD h d l / 2) * (t.2 : ℂ)
  let Z (l : ℂ) := (R.map fun t => c t l * Y t l).sum
  have hc (t) : Differentiable ℂ (c t) := by unfold c lineD; fun_prop
  have hZ : MeromorphicOn Z halfPlane := meromorphicOn_list_sum R fun t _ l hl =>
    ((hc t).analyticAt l).meromorphicAt.fun_mul (hY t l hl)
  have hCZ : ContinuousAt Z 0 := TwoLoopSESector.tendsto_list_sum R fun t _ =>
    ((hc t 0).continuousAt.mul (hCY t)).tendsto
  have he : J =ᶠ[atRe] Z := by
    filter_upwards [hfar, eventually_list R fun t => (hconv t).and (hYfar t)] with l hl hYs
    have hν : lineNu (u ∘ g) (n ∘ g) l = lineNu v (n ∘ g) l := by
      funext i
      simp only [lineNu, Function.comp_apply, u, lineFaceSlope_apply]
    have hD : lineD h (d + 2) l / 2 = lineD h d l / 2 + 1 := by unfold lineD; ring
    let f (t : (Fin M → ℕ) × ℝ) (x : Fin M → ℝ) :=
      c t l * lpIntegrand (fun y => F'.S.G.eval y) (lineNu v (m t) l) (lineD h (d + 2) l) x
    have hint (t) (ht : t ∈ R) : IntegrableOn (f t) (posOrthant M) :=
      ((hYs t ht).1).const_mul _
    rw [hl, hν]
    calc
      _ = ∫ x in posOrthant M, (R.map fun t => f t x).sum := by
        apply setIntegral_congr_fun (measurableSet_posOrthant M)
        intro x hx
        have hcast : ((MvPolynomial.eval (mellinZeroExtend g x)
            (MvPolynomial.pderiv b (F.S.G.toMv (N := N))) : ℝ) : ℂ) =
            (R.map fun t => (t.2 : ℂ) * (monoEval t.1 x : ℂ)).sum := by
          rw [hR x hx]
          simp only [← Complex.ofRealHom_eq_coe, map_list_sum, List.map_map, monoEval]
          apply congrArg List.sum
          exact List.map_congr_left fun t _ => map_mul Complex.ofRealHom _ _
        have hterm (t) : f t x = c t l * (monoEval t.1 x : ℂ) *
            lpIntegrand (fun y => F'.S.G.eval y) (lineNu v (n ∘ g) l) (lineD h (d + 2) l) x := by
          unfold f
          rw [← show n ∘ g + natZ t.1 = m t from rfl, ← natShift_lineNu,
            lpIntegrand_natShift _ _ _ _ hx]
          ring
        simp only [Option.toList_some, powFamily_single_lineFace, NPoly.eval_toMv, ← hG x hx,
          hcast, hterm, c]
        rw [← hD]
        simp only [lpIntegrand, mellinWeightIter]
        simp only [← mul_assoc]
        rw [mul_right_comm, ← list_sum_map_mul_left]
        apply congrArg List.sum
        exact List.map_congr_left fun t _ => by ring
      _ = Z l := by
        rw [integral_list_sum R hint]
        unfold Z
        apply congrArg List.sum
        refine List.map_congr_left fun t ht => ?_
        rw [(hYs t ht).2, lpIntegral]
        exact integral_smul (c t l) _
  rw [hval, lineFace_eq_zero_of_eventuallyEq hJ hZ hC hCZ he]
  simp only [Option.toList_some, List.length_cons, List.length_nil, zero_add, pow_one]
  unfold Z
  rw [← list_sum_map_mul_left R (fun t => c t 0 * Y t 0) _]
  apply congrArg List.sum
  refine List.map_congr_left fun t ht => ?_
  rw [val_pos_lineFace F' (m t) (hm t) hd', ← hY0 t]
  have hcoef := activeFactor_jet_lineFace F F' hLp n b hmin hneg g ha t.1 (hdeg t ht) hd
  simp only [c, lineD, mul_zero, add_zero]
  linear_combination ((t.2 : ℂ) * Y t 0) * hcoef

end QED.DimReg.LineCont

end
