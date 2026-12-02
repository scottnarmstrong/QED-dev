/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFaceJet
import Mathlib.Logic.Equiv.Fintype

/-!
# Relabelling active faces

The full label enters the normalization only through its sum and Gamma
product. The retained face polynomial and derivative determine the integral
along any common convergent contour.
-/

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe Irr eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

public section

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N N' M : ℕ}

/-- Extend an ordered list of active coordinates to an ordering of all the coordinates. -/
theorem exists_equiv_lineFaceEmb {M N : ℕ} (g : Fin M ↪ Fin N) :
    ∃ (K : ℕ) (σ : Fin (M + K) ≃ Fin N), g = mellinActiveEmb K σ.toEmbedding := by
  classical
  have hM : M ≤ N := by simpa using Fintype.card_le_of_injective g g.injective
  let K := N - M
  have hK : M + K = N := by unfold K; omega
  let a := Fin.castLEEmb hM
  let e : Set.range a ≃ Set.range g :=
    (Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective g g.injective)
  let σ := (finCongr hK).trans e.extendSubtype
  refine ⟨K, σ, ?_⟩
  apply Function.Embedding.ext
  intro i
  change g i = e.extendSubtype (a i)
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change g i = ((Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective g g.injective)
    (Equiv.ofInjective a a.injective i)).val
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Extend active contour slopes by zero on the inactive coordinates. -/
noncomputable def lineFaceSlope (g : Fin M ↪ Fin N) (v : Fin M → ℕ) (j : Fin N) : ℕ :=
  ∑ i, if g i = j then v i else 0

@[simp] theorem lineFaceSlope_apply (g : Fin M ↪ Fin N) (v : Fin M → ℕ) (i : Fin M) :
    lineFaceSlope g v (g i) = v i := by
  unfold lineFaceSlope
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj (g.injective h))
  · simp

theorem lineFaceSlope_off (g : Fin M ↪ Fin N) (v : Fin M → ℕ) (j : Fin N)
    (hj : j ∉ Set.range g) : lineFaceSlope g v j = 0 := by
  unfold lineFaceSlope
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hj ⟨i, h⟩)

theorem sum_label_lineFace (n : Fin N → ℤ) (b : Option (Fin N))
    (hmin : ∀ i, -1 ≤ n i) (hneg : ∀ i, n i = -1 ↔ b = some i)
    (g : Fin M ↪ Fin N) (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j) :
    ∑ i, (n i : ℂ) = (∑ i, (n (g i) : ℂ)) - b.toList.length := by
  let u (i : Fin N) : ℂ := if b = some i then 1 else 0
  have hu : ∑ i, u i = (b.toList.length : ℂ) := by
    cases b with
    | none => simp [u]
    | some j => simp [u]
  have hi (i : Fin N) (hoff : i ∉ Set.range g) : (n i : ℂ) + u i = 0 := by
    have hh := hmin i
    have hnp := mt (ha i).2 hoff
    by_cases hn : n i = -1
    · simp [hn, u, (hneg i).mp hn]
    · have hzero : n i = 0 := by omega
      simp [hzero, u, mt (hneg i).mpr hn]
  have hs : ∑ i, ((n i : ℂ) + u i) = ∑ i, (n (g i) : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g))
      (fun i _ h => hi i (by simpa using h)), Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := (ha (g i)).mp ⟨i, rfl⟩
    simp [u, mt (hneg (g i)).mpr (by omega : n (g i) ≠ -1)]
  rw [Finset.sum_add_distrib, hu] at hs
  exact eq_sub_of_add_eq hs

theorem prod_gamma_lineFace (n : Fin N → ℤ) (g : Fin M ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j) :
    ∏ i, (Gamma (max 1 (n i) : ℤ))⁻¹ = ∏ i, (Gamma (n (g i) : ℤ))⁻¹ := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map g))
    (fun i _ hi => by
      have h := mt (ha i).mpr (by simpa using hi)
      simp [max_eq_left (by omega : n i ≤ 1)]), Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by
    have h := (ha (g i)).mp ⟨i, rfl⟩
    rw [max_eq_right (by omega : 1 ≤ n (g i))]

/-- The first polynomial-power derivative evaluated at a point. -/
theorem powFamily_single_lineFace (P : MvPolynomial (Fin N) ℝ) (i : Fin N) (s : ℂ)
    (x : Fin N → ℝ) :
    powFamily P id [i] s x =
      (-s) * (MvPolynomial.eval x (MvPolynomial.pderiv i P) : ℂ) *
        (MvPolynomial.eval x P : ℂ) ^ (-(s + 1)) := by
  simp [powFamily, powTerms, PowTerm.deriv, PowTerm.eval, mul_assoc]

/-- Meromorphic continuations agreeing eventually have equal continuous endpoint values. -/
theorem lineFace_eq_zero_of_eventuallyEq {J J' : ℂ → ℂ}
    (hJ : MeromorphicOn J TwoLoopSESector.halfPlane)
    (hJ' : MeromorphicOn J' TwoLoopSESector.halfPlane)
    (hC : ContinuousAt J 0) (hC' : ContinuousAt J' 0) (he : J =ᶠ[atRe] J') :
    J 0 = J' 0 :=
  tendsto_nhds_unique
    ((hC.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hJ hJ' he zero_mem_halfPlane))
    (hC'.tendsto.mono_left nhdsWithin_le_nhds)

/-- (A0-2) Relabelling across two line families (same family: certificate symmetries;
different families: cross-family relabellings). The two labels have the same active values
under `g`, `g'`, the same number of `-1` entries, the same face polynomial and (for a `-1`
entry) the same restricted first derivative. -/
theorem LineFamily.val_eq_of_face (F : LineFamily N) (F' : LineFamily N')
    (hLp : F.Lp = F'.Lp)
    (n : Fin N → ℤ) (n' : Fin N' → ℤ) (b : Option (Fin N)) (b' : Option (Fin N'))
    (hmin : ∀ i, -1 ≤ n i) (hneg : ∀ i, n i = -1 ↔ b = some i)
    (hmin' : ∀ i, -1 ≤ n' i) (hneg' : ∀ i, n' i = -1 ↔ b' = some i)
    (hb : b.isSome = b'.isSome)
    (g : Fin M ↪ Fin N) (g' : Fin M ↪ Fin N')
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j) (ha' : ∀ j, j ∈ Set.range g' ↔ 0 < n' j)
    (hlab : ∀ i, n (g i) = n' (g' i))
    (hface : ∀ x ∈ posOrthant M,
      F.S.G.eval (mellinZeroExtend g x) = F'.S.G.eval (mellinZeroExtend g' x))
    (hjet : ∀ i i', b = some i → b' = some i' → ∀ x ∈ posOrthant M,
      MvPolynomial.eval (mellinZeroExtend g x) (MvPolynomial.pderiv i (F.S.G.toMv (N := N))) =
        MvPolynomial.eval (mellinZeroExtend g' x)
          (MvPolynomial.pderiv i' (F'.S.G.toMv (N := N'))))
    (hp : ∀ x ∈ posOrthant M, 0 < F.S.G.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ F.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (hlin' : ∀ j ∉ Set.range g', ∃ t ∈ F'.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g', i ≠ j → t.1.getD i 0 = 0)
    (v : Fin M → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v i : ℝ) * l.re - 1)) *
        F.S.G.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M))
    {d : ℂ} (hd : Irr d) :
    F.val n d = F'.val n' d := by
  obtain ⟨K, σ, hg⟩ := exists_equiv_lineFaceEmb g
  obtain ⟨K', σ', hg'⟩ := exists_equiv_lineFaceEmb g'
  let u := lineFaceSlope g v
  let u' := lineFaceSlope g' v
  have hbase' (c : Fin M → ℝ) (s : ℝ) := hbase c s
  obtain ⟨J, hJ, hC, hval, hfar⟩ := F.exists_mellinActiveLine_jet σ n b hmin hneg hd
    u h hh g hg ha hp hlin (lineFaceSlope_off g v) (by simpa [u] using hbase)
  obtain ⟨J', hJ', hC', hval', hfar'⟩ := F'.exists_mellinActiveLine_jet σ' n' b' hmin' hneg'
    hd u' h hh g' hg' ha' (fun x hx => hface x hx ▸ hp x hx) hlin'
      (lineFaceSlope_off g' v) (fun c s => by
        filter_upwards [hbase' c s] with l hl
        apply (integrableOn_congr_fun _ (measurableSet_posOrthant M)).mp hl
        intro x hx
        simp only [u', lineFaceSlope_apply, hface x hx])
  have he : J =ᶠ[atRe] J' := by
    filter_upwards [hfar, hfar'] with l hl hl'
    rw [hl, hl']
    apply setIntegral_congr_fun (measurableSet_posOrthant M)
    intro x hx
    have hν : lineNu (u ∘ g) (n ∘ g) l = lineNu (u' ∘ g') (n' ∘ g') l := by
      funext i
      simp only [lineNu, Function.comp_apply, u, u', lineFaceSlope_apply, hlab]
    rw [hν]
    cases b <;> cases b' <;> simp only [Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, Bool.true_eq_false] at hb
    · simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, hface x hx]
    · simp only [Option.toList_some, powFamily_single_lineFace, NPoly.eval_toMv,
        hface x hx, hjet _ _ rfl rfl x hx]
  have hlen : b.toList.length = b'.toList.length := by cases b <;> cases b' <;> simp_all
  rw [hval, hval', lineFace_eq_zero_of_eventuallyEq hJ hJ' hC hC' he, hlen]
  unfold LineFamily.activeFactor
  rw [hLp, sum_label_lineFace n b hmin hneg g ha, sum_label_lineFace n' b' hmin' hneg' g' ha',
    prod_gamma_lineFace n g ha, prod_gamma_lineFace n' g' ha', hlen]
  simp only [hlab]

end QED.DimReg.LineCont

end
