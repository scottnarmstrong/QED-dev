/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8JetPower
public import QED.DimReg.ThreeLoopVal8CertInputs

/-!
# The full set (d) relabellings on the continued values

The same active contour represents both sides of each identity. The
boundary jets agree by the checked polynomial restrictions. The identity
theorem then identifies the two normalized endpoint values.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe Irr eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.ThreeLoopD.SetDCertFull

open QED.ThreeLoopD.SetDCert (lbl)

private theorem active_mem8 (n : List ℤ) (i : Fin 9) :
    i.val ∈ face8Active n ↔ 0 < n.getD i 0 := by
  simp [face8Active, i.isLt]

theorem face8BasisDim_pos {a : List ℕ} {B : List (ℕ × List ℤ)}
    (hB : face8BasisOk a B = true) : 0 < face8BasisDim B := by
  simp only [face8BasisOk, Bool.and_eq_true, Bool.not_eq_true'] at hB
  have H := hB.1.1
  cases B <;> simp_all [face8BasisDim]

theorem face8BasisSlope_off {a : List ℕ} {B : List (ℕ × List ℤ)}
    (hB : face8BasisOk a B = true) {i : Fin 9} (hi : i.val ∉ a) : face8BasisSlope B i = 0 := by
  simp only [face8BasisOk, Bool.and_eq_true, List.all_eq_true] at hB
  have h (r : ℕ × List ℤ) (hr : r ∈ B) : face8BasisExp r i = 0 := by
    have H := hB.1.2 r hr
    simp only [face8BasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at H
    exact (H.1.2 i hi).1
  simp [face8BasisSlope, List.map_congr_left h]

theorem face8Basis_eval_pos {a : List ℕ} {B : List (ℕ × List ℤ)}
    (hB : face8BasisOk a B = true) {M : ℕ} (g : Fin M ↪ Fin 9)
    (hg : ∀ i : Fin 9, i.val ∈ a ↔ i ∈ Set.range g) (x : Fin M → ℝ)
    (hx : x ∈ posOrthant M) : 0 < lpPoly.eval (mellinZeroExtend g x) := by
  rw [lpPoly_eq_lit]
  simp only [face8BasisOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hB
  obtain ⟨r, hr⟩ : ∃ r, r ∈ B := by
    cases B <;> simp_all
  have H := hB.1.2 r hr
  simp only [face8BasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at H
  let t := lpPolyLit.getD r.1 ([], 0)
  have ht : t ∈ lpPolyLit := by
    unfold t
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem H.1.1.1]
    exact List.getElem_mem _
  have hp := mem_posOrthant.mp hx
  have hb := nPoly_mono_le_eval lpPolyLit ht H.1.1.2
    (mellinZeroExtend_nonneg g (fun i => (hp i).le))
  apply lt_of_lt_of_le _ hb
  unfold mono
  rw [prod_pow_mellinZeroExtend]
  have hf : ∀ i ∉ Set.range g, t.1.getD i 0 = 0 :=
    fun i hi => (H.1.2 i (mt (hg i).1 hi)).1
  rw [ite_eq_left hf]
  exact Finset.prod_pos fun i _ => pow_pos (hp i) _

private theorem mellinZeroExtend_trans_perm8 {M : ℕ} (g : Fin M ↪ Fin 9)
    (σ : Equiv.Perm (Fin 9)) (x : Fin M → ℝ) :
    mellinZeroExtend (g.trans σ.toEmbedding) x = mellinZeroExtend g x ∘ σ.symm := by
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hi : i ∈ Set.range g
  · obtain ⟨a, rfl⟩ := hi
    exact (mellinZeroExtend_apply (g.trans σ.toEmbedding) x a).trans
      (mellinZeroExtend_apply g x a).symm
  · rw [mellinZeroExtend_off g _ hi, mellinZeroExtend_off]
    rintro ⟨a, ha⟩
    exact hi ⟨a, σ.injective ha⟩

private theorem mellinActiveFactor8_perm (n : Fin 9 → ℤ) (σ : Equiv.Perm (Fin 9)) (d : ℂ) :
    mellinActiveFactor8 (n ∘ σ) d = mellinActiveFactor8 n d := by
  unfold mellinActiveFactor8
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (n i : ℂ)),
    Equiv.prod_comp σ (fun i => (Gamma (max 1 (n i) : ℤ))⁻¹)]

/-- The continued values at the two labels of each full-certificate symmetry agree. -/
theorem sdSyms_val8 {d : ℂ} (hd : Irr d) :
    ∀ e ∈ sdSyms, lbl.SymHoldsAt val8 d e.1 e.2.1 := by
  classical
  intro e he
  let s := e.1
  let n₀ := e.2.1
  let m₀ := permLabel s n₀
  let n := toVec 9 n₀
  let m := toVec 9 m₀
  obtain ⟨σ, hσ⟩ := sdSyms_exists_perm8 he
  have hm : m = n ∘ σ := toVec_permLabel8 σ s n₀ (sdSyms_permLength8 he) hσ
  obtain ⟨hn8, hm8⟩ := sdSyms_face8_nonpos he
  obtain ⟨hnmin, b, hb⟩ := sdSyms_negOrder8 e he
  change (∀ i, n i = -1 ↔ b = some i) at hb
  let c := b.map σ.symm
  have hcm (i : Fin 9) : m i = -1 ↔ c = some i := by
    rw [hm, Function.comp_apply, hb (σ i)]
    cases b with
    | none => simp [c]
    | some j =>
      simp only [c, Option.map_some, Option.some.injEq]
      exact ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => σ.symm_apply_eq.mp h⟩
  have hmmin (i : Fin 9) : -1 ≤ m i := by rw [hm]; exact hnmin (σ i)
  let A := {i : Fin 9 // 0 < m i}
  let M := Fintype.card A
  let p : Fin M ≃ A := (Fintype.equivFin A).symm
  let gm : Fin M ↪ Fin 9 := p.toEmbedding.trans (Function.Embedding.subtype _)
  let gn := gm.trans σ.toEmbedding
  have hgm (i : Fin 9) : i ∈ Set.range gm ↔ 0 < m i := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (p j).property
    · intro hi
      exact ⟨p.symm ⟨i, hi⟩, congrArg Subtype.val (p.apply_symm_apply ⟨i, hi⟩)⟩
  have hgn (i : Fin 9) : i ∈ Set.range gn ↔ 0 < n i := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [← show m j = n (σ j) from congrFun hm j, ← hgm]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, σ.injective ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg σ ha⟩⟩
  obtain ⟨K, τm, hτm⟩ := exists_equiv_mellinActiveEmb8 gm
    (fun i h => not_lt.mpr hm8 ((hgm 8).1 ⟨i, h⟩))
  obtain ⟨K', τn, hτn⟩ := exists_equiv_mellinActiveEmb8 gn
    (fun i h => not_lt.mpr hn8 ((hgn 8).1 ⟨i, h⟩))
  obtain ⟨B, hB⟩ := (sdSyms_exists_face8Bases he).2
  let v := face8BasisSlope B
  let h := face8BasisDim B
  let vn : Fin 9 → ℕ := v ∘ σ.symm
  have hBgm (i : Fin 9) : i.val ∈ face8Active m₀ ↔ i ∈ Set.range gm :=
    (active_mem8 m₀ i).trans (hgm i).symm
  have hv (i : Fin 9) (hi : i ∉ Set.range gm) : v i = 0 :=
    face8BasisSlope_off hB (mt (hBgm i).1 hi)
  have hvn (i : Fin 9) (hi : i ∉ Set.range gn) : vn i = 0 :=
    hv (σ.symm i) (fun ⟨j, hj⟩ => hi ⟨j, by simp only [gn,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hj, Equiv.apply_symm_apply]⟩)
  have hval (x : Fin M → ℝ) : lpPoly.eval (mellinZeroExtend gn x) =
      lpPoly.eval (mellinZeroExtend gm x) := by
    rw [mellinZeroExtend_trans_perm8, lpPoly_eq_lit]
    exact sdSyms_face8_eval_mellin he σ hσ gm hgm x
  have hvn' (i : Fin M) : vn (gn i) = v (gm i) := by simp [vn, gn]
  have hbase (a : Fin M → ℝ) (r : ℝ) :
      ∀ᶠ l in atRe, IntegrableOn
        (fun x => (∏ i, x i ^ (a i + (v (gm i) : ℝ) * l.re - 1)) *
          lpPoly.eval (mellinZeroExtend gm x) ^ (-(r + h * l.re))) (posOrthant M) := by
    rw [lpPoly_eq_lit]
    exact eventually_integrableOn_of_face8Basis _ B hB gm hBgm _ (measurable_mellinZeroExtend gm)
      (fun x hx => mellinZeroExtend_nonneg gm (fun i => (mem_posOrthant.mp hx i).le))
      (mellinZeroExtend_apply gm) a r
  have lin := List.all_eq_true.mp sdSyms_face8_linear_terms e he
  simp only [Bool.and_eq_true] at lin
  have hp := face8Basis_eval_pos hB gm hBgm
  obtain ⟨Jm, hMerM, hConM, hVm, hFm⟩ := exists_mellinActiveLine_val8 τm m c
    hmmin hcm hm8 hd v h (face8BasisDim_pos hB) gm hτm hgm hp
    (face8_linear_witness m₀ lin.2 gm hgm) hv hbase
  obtain ⟨Jn, hMerN, hConN, hVn, hFn⟩ := exists_mellinActiveLine_val8 τn n b
    hnmin hb hn8 hd vn h (face8BasisDim_pos hB) gn hτn hgn
    (fun x hx => by rw [hval]; exact hp x hx)
    (face8_linear_witness n₀ lin.1 gn hgn) hvn
    (fun a r => by simpa only [hval, hvn'] using hbase a r)
  have hj : Jm =ᶠ[atRe] Jn := by
    filter_upwards [hFm, hFn] with l hlm hln
    rw [hlm, hln]
    apply setIntegral_congr_fun (measurableSet_posOrthant _)
    intro x _
    have hν : lineNu (v ∘ gm) (m ∘ gm) l = lineNu (vn ∘ gn) (n ∘ gn) l := by
      funext i
      simp only [lineNu, Function.comp_apply, hvn', hm]
      rfl
    rw [hν]
    cases hbc : b with
    | none =>
      simp only [c, hbc, Option.map_none, Option.toList_none, powFamily_nil, id,
        NPoly.eval_toMv, hval]
    | some i =>
      simp only [c, hbc, Option.map_some, Option.toList_some, powFamily_singleton_lpPoly8]
      have hneg : m₀.getD (σ.symm i) 0 = -1 := by
        change m (σ.symm i) = -1
        rw [hm, Function.comp_apply, Equiv.apply_symm_apply]
        exact (hb i).2 hbc
      have hdiff := sdSyms_face8_diff_mellin he σ hσ gm hgm x (σ.symm i) hneg
      rw [Equiv.apply_symm_apply] at hdiff
      have hpol := sdSyms_face8_eval_mellin he σ hσ gm hgm x
      rw [mellinZeroExtend_trans_perm8, hdiff, hpol]
  have h0 := tendsto_nhds_unique
    ((hConM.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hMerM hMerN hj zero_mem_halfPlane))
    (hConN.tendsto.mono_left nhdsWithin_le_nhds)
  have hlen : c.toList.length = b.toList.length := by cases b <;> rfl
  change val8 m d = val8 n d
  rw [hVm, hVn, h0, hlen, hm, mellinActiveFactor8_perm]

/-- The full set (d) certificate specializes to the dimensionally continued
values of the eight-variable face at every irrational complex dimension. -/
theorem setD_reduction_val8 {d : ℂ} (hd : Irr d) :
    (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum =
      (sdMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec lbl.nProp m.1) d).sum :=
  setD_reduction_at_local val8 d (sdSeeds_ibpHoldsAt_val8 hd) (sdZeros_val8 hd)
    (sdSyms_val8 hd) (sdDen_ne_of_irr hd)

end QED.ThreeLoopD.SetDCertFull
