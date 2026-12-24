/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetProd
public import QED.ThreeLoopE.SetECtVal
public import QED.ThreeLoopE.SetEMastersPhysicalShared
import QED.ThreeLoopD.SetDMastersD8I15
import QED.DimReg.IrrDim

/-!
# The masters of the lower families and their products

* `f1aVal_T`, `f2aVal_TT`, …: the masters of `f1a`, `f2a`, `f2b` are unit values of `T`, `TT`,
  `S0`, `S3`. The three names of two tadpoles in `f2a` have the same value (`f2aVal_symHoldsAt`).
* `ctTT_eq`, `ctTTT_eq`, `ctTS0_eq`, `ctTS3_eq`: the products of the masters.
* `ctTS3_eq_I15`, `ctTS0_eq_I16`, `ctTTT_eq_I18`: they are the physical masters
  `I₁₅, I₁₆, I₁₈` of set (d), up to `Γ(1 + ε)³`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

variable {d : ℂ}

/-! ### The masters as unit values -/

theorem f1aVal_T (hd : Irr d) : f1aVal (toVec f1a.nProp [0, 1]) d = -ctTFacet.one d :=
  (f1aJet.jet.certVal_eq_one ctTFacet rfl (G := f1FacetG) rfl ⟨![1], by decide⟩ _
    [0, 1] (by decide +kernel) hd).trans (by ring)

theorem f2aVal_TT (hd : Irr d) : f2aVal (toVec f2a.nProp [0, 0, 1, 0, 1]) d = ctTTFacet.one d :=
  (f2aJet.jet.certVal_eq_one ctTTFacet rfl (G := f2aU ++ f2aΦ) rfl ⟨![2, 4], by decide⟩ _
    [0, 0, 1, 0, 1] (by decide +kernel) hd).trans (by ring)

theorem f2aVal_TT1 (hd : Irr d) : f2aVal (toVec f2a.nProp [0, 0, 1, 1, 0]) d = ctTTFacet.one d :=
  (f2aJet.jet.certVal_eq_one ctTTFacet rfl (G := f2aU ++ f2aΦ) rfl ⟨![2, 3], by decide⟩ _
    [0, 0, 1, 1, 0] (by decide +kernel) hd).trans (by ring)

theorem f2aVal_TT2 (hd : Irr d) : f2aVal (toVec f2a.nProp [0, 0, 0, 1, 1]) d = ctTTFacet.one d :=
  (f2aJet.jet.certVal_eq_one ctTTFacet rfl (G := f2aU ++ f2aΦ) rfl ⟨![3, 4], by decide⟩ _
    [0, 0, 0, 1, 1] (by decide +kernel) hd).trans (by ring)

theorem f2aVal_S0 (hd : Irr d) : f2aVal (toVec f2a.nProp [1, 1, 0, 1, 0]) d = -ctS0Facet.one d :=
  (f2aJet.jet.certVal_eq_one ctS0Facet rfl (G := f2aU ++ f2aΦ) rfl ⟨![3, 0, 1], by decide⟩ _
    [1, 1, 0, 1, 0] (by decide +kernel) hd).trans (by ring)

theorem f2aVal_S3 (hd : Irr d) : f2aVal (toVec f2a.nProp [0, 0, 1, 1, 1]) d = -ctS3Facet.one d :=
  (f2aJet.jet.certVal_eq_one ctS3Facet rfl (G := f2aU ++ f2aΦ) rfl ⟨![2, 3, 4], by decide⟩ _
    [0, 0, 1, 1, 1] (by decide +kernel) hd).trans (by ring)

theorem f2bVal_TT (hd : Irr d) : f2bVal (toVec f2b.nProp [0, 0, 1, 1, 0]) d = ctTTFacet.one d :=
  (f2bJet.jet.certVal_eq_one ctTTFacet rfl (G := f2bU ++ f2bΦ) rfl ⟨![2, 3], by decide⟩ _
    [0, 0, 1, 1] (by decide +kernel) hd).trans (by ring)

theorem f2bVal_S0 (hd : Irr d) : f2bVal (toVec f2b.nProp [1, 1, 0, 1, 0]) d = -ctS0Facet.one d :=
  (f2bJet.jet.certVal_eq_one ctS0Facet rfl (G := f2bU ++ f2bΦ) rfl ⟨![3, 0, 1], by decide⟩ _
    [1, 1, 0, 1] (by decide +kernel) hd).trans (by ring)

/-- **The relabelling symmetries of `f2a`** in the certificates: names of two tadpoles. -/
theorem f2aVal_symHoldsAt (hd : Irr d) {L : List (List ℕ × List ℤ × Poly)}
    (hL : (L.all fun e => e.2.1 == [0, 0, 1, 1, 0] && (permLabel e.1 e.2.1 == [0, 0, 1, 0, 1] ||
      permLabel e.1 e.2.1 == [0, 0, 0, 1, 1])) = true) :
    ∀ e ∈ L, f2a.SymHoldsAt f2aVal d e.1 e.2.1 := by
  intro e he
  have h := List.all_eq_true.1 hL e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  unfold Family.SymHoldsAt
  obtain ⟨h0, h⟩ := h
  rw [h0] at h ⊢
  rcases h with h | h <;> rw [h, f2aVal_TT1 hd]
  exacts [f2aVal_TT hd, f2aVal_TT2 hd]

/-! ### Products -/

theorem ctTT_eq {d : ℝ} (hd : Irr d) (h : 2 < d) :
    ctTTFacet.one d = ctTFacet.one d * ctTFacet.one d := by
  refine ctTSplit.one_mul ctTSplit ctTTSplit (fun x y => ?_) (fun x y => ?_) hd (by linarith) ?_
    ?_ ?_
  iterate 2
    have h0 : Fin.append x y 0 = x 0 := rfl
    have h1 : Fin.append x y 1 = y 0 := rfl
    simp [ctTTSplit, ctTSplit, ctTSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono,
      Fin.prod_univ_succ, ctTTU, ctTTΦ, ctTU, ctTΦ, h0, h1]
    ring_nf
  all_goals
    simp only [FacetFamily.Split.s, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [ctTTFacet, ctTFacet, ctTFacet, FacetFamily.ofCheck]
    linarith

theorem ctTTT_eq {d : ℝ} (hd : Irr d) (h : 2 < d) :
    ctTTTFacet.one d = ctTFacet.one d * ctTTFacet.one d := by
  refine ctTSplit.one_mul ctTTSplit ctTTTSplit (fun x y => ?_) (fun x y => ?_) hd (by linarith) ?_
    ?_ ?_
  iterate 2
    have h0 : Fin.append x y 0 = x 0 := rfl
    have h1 : Fin.append x y 1 = y 0 := rfl
    have h2 : Fin.append x y 2 = y 1 := rfl
    simp [ctTTTSplit, ctTSplit, ctTTSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono,
      Fin.prod_univ_succ, ctTTTU, ctTTTΦ, ctTU, ctTΦ, ctTTU, ctTTΦ, h0, h1, h2]
    ring_nf
  all_goals
    simp only [FacetFamily.Split.s, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [ctTTTFacet, ctTFacet, ctTTFacet, FacetFamily.ofCheck]
    linarith

theorem ctTS0_eq {d : ℝ} (hd : Irr d) (h : 2 < d) :
    ctTS0Facet.one d = ctTFacet.one d * ctS0Facet.one d := by
  refine ctTSplit.one_mul ctS0Split ctTS0Split (fun x y => ?_) (fun x y => ?_) hd (by linarith) ?_
    ?_ ?_
  iterate 2
    have h0 : Fin.append x y 0 = x 0 := rfl
    have h1 : Fin.append x y 1 = y 0 := rfl
    have h2 : Fin.append x y 2 = y 1 := rfl
    have h3 : Fin.append x y 3 = y 2 := rfl
    simp [ctTS0Split, ctTSplit, ctS0Split, FacetFamily.Split.ofCheck, NPoly.eval, mono,
      Fin.prod_univ_succ, ctTS0U, ctTS0Φ, ctTU, ctTΦ, ctS0U, ctS0Φ, h0, h1, h2, h3]
    ring
  all_goals
    simp only [FacetFamily.Split.s, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [ctTS0Facet, ctTFacet, ctS0Facet, FacetFamily.ofCheck]
    linarith

theorem ctTS3_eq {d : ℝ} (hd : Irr d) (h : 2 < d) :
    ctTS3Facet.one d = ctTFacet.one d * ctS3Facet.one d := by
  refine ctTSplit.one_mul ctS3Split ctTS3Split (fun x y => ?_) (fun x y => ?_) hd (by linarith) ?_
    ?_ ?_
  iterate 2
    have h0 : Fin.append x y 0 = x 0 := rfl
    have h1 : Fin.append x y 1 = y 0 := rfl
    have h2 : Fin.append x y 2 = y 1 := rfl
    have h3 : Fin.append x y 3 = y 2 := rfl
    simp [ctTS3Split, ctTSplit, ctS3Split, FacetFamily.Split.ofCheck, NPoly.eval, mono,
      Fin.prod_univ_succ, ctTS3U, ctTS3Φ, ctTU, ctTΦ, ctS3U, ctS3Φ, h0, h1, h2, h3]
    ring
  all_goals
    simp only [FacetFamily.Split.s, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [ctTS3Facet, ctTFacet, ctS3Facet, FacetFamily.ofCheck]
    linarith

/-! ### The physical masters -/

/-- **A three-loop unit value** in the form in which the masters are identified. -/
theorem isUnitValue_one {M : ℕ} (E : FacetFamily M) (hL : E.Lp = 4) {ε : ℂ}
    (hd : Irr (4 - 2 * ε)) {n : List ℤ} (hn : n.sum = M) :
    F3cIsUnitValue (fun x : Fin M → ℝ => E.G.eval x) (fun _ d => (-1) ^ M * E.one d) n ε := by
  refine ⟨E.w, E.h, E.Jline (fun _ => 1) (4 - 2 * ε) 0, E.one_le_h, E.eventually_integrableOn,
    ⟨_, E.meromorphicOn_Jline _ _, E.continuousAt_Jline_pos (fun _ => le_rfl) hd, rfl,
      (E.eventually_Jline_eq _ _).mono fun _ h => h.2.symm⟩, ?_⟩
  rw [hn, zpow_natCast, ← mul_assoc, ← mul_pow, E.one_eq hd, hL, show (-1 : ℂ) * -1 = 1 by ring,
    one_pow, one_mul, show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring]

private theorem one_of_normalized {M : ℕ} {E : FacetFamily M} {m ε : ℂ} (hd : Irr (4 - 2 * ε))
    {n : List ℤ} (hn : n.sum = M) (h : m = f3cNormalized (fun _ d => (-1) ^ M * E.one d) n ε) :
    E.one (4 - 2 * ε) = Gamma (1 + ε) ^ 3 * m := by
  have hg : Gamma (1 + ε) ≠ 0 := hd.Gamma_ne_zero (-1 / 2) 3
  rw [h, f3cNormalized, hn, zpow_natCast, ← mul_assoc, ← mul_pow,
    mul_div_cancel₀ _ (pow_ne_zero 3 hg)]
  norm_num

/-- `I₁₆` is the tadpole times the sunrise with one massive line. -/
theorem ctTS0_eq_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ctTS0Facet.one (4 - 2 * ε) = Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  have hP : (fun x : Fin 4 → ℝ => ctTS0Facet.G.eval x) = d8I16Poly := by
    funext x
    simp [ctTS0Facet, FacetFamily.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, ctTS0U, ctTS0Φ,
      d8I16Poly]
    ring
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  have hn : f3cLRI16.sum = (4 : ℕ) := by decide +kernel
  exact one_of_normalized hd hn (h hd (hP ▸ isUnitValue_one ctTS0Facet rfl hd hn))

/-- `I₁₈` is the cube of the tadpole. -/
theorem ctTTT_eq_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ctTTTFacet.one (4 - 2 * ε) = Gamma (1 + ε) ^ 3 * setDMasterI18 ε := by
  have hP : (fun x : Fin 3 → ℝ => ctTTTFacet.G.eval x) = tadpoleCubePoly := by
    funext x
    simp [ctTTTFacet, FacetFamily.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, ctTTTU, ctTTTΦ,
      tadpoleCubePoly]
    ring
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  have hn : f3cLRI18.sum = (3 : ℕ) := by decide +kernel
  exact one_of_normalized hd hn (h hd (hP ▸ isUnitValue_one ctTTTFacet rfl hd hn))

private def embI15 : Fin 4 ↪ Fin 9 := ⟨![4, 3, 5, 6], by decide⟩

/-- `I₁₅` is the tadpole times the sunrise with three massive lines. -/
theorem ctTS3_eq_I15 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ctTS3Facet.one (4 - 2 * ε) = Gamma (1 + ε) ^ 3 * setDMasterI15 ε := by
  filter_upwards [setDMasterI15_eq_val8Normalized_of_irr] with ε h hd
  have hn : f3cLRI15.sum = (4 : ℕ) := by decide +kernel
  refine one_of_normalized hd hn ((h hd).trans
    ((isUnitValue_one ctTS3Facet rfl hd hn).eq_val8Normalized_of_irr hd _ embI15
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => ?_)
      fun x hx => ctTS3Facet.g_pos hx).symm)
  rw [lpPoly_eq_lit, ← ZPoly.eval_ofN, jetFacePoly_eval,
    ZPoly.eval_eq_of_isZeroB (Q := ZPoly.ofN ctTS3Facet.G) (by decide +kernel), ZPoly.eval_ofN]

end QED.ThreeLoopE
