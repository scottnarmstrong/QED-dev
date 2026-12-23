/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplit
public import QED.ChainProof.SetCLinkSEEnum
public import QED.ChainProof.SetCLinkVEnum

/-!
# Set (e): the inner two-loop classes of the graphs without a closed loop

Helper for the level-`1` split (packet P8): the sums over the 1PI contractions of total order `4`
(one fermion pair) and `5` (one fermion pair and one photon) of a functional that is constant on
the relabellings of each class representative.

* `IsOpenLineOnlySE`: every vertex is on the open line, the self-energy version of (Se₁).
* `sum_order_four_of_const`, `orderFiveSum_of_const`: the sums, each class with its sign.
* `openLineOnly_relabelK_iff`: the condition is invariant under relabelling, and the checks
  `openLineOnly_class5`, … say which representatives satisfy it.
-/

@[expose] public section

namespace QED.ChainProof.SetESplit

open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Relabel QED.GradedProof.SE2
open QED.GradedProof.WI2 (sum_isOnePI_eq_list nodup_kinds_two nodup_kinds_three)
open QED.Lepton.Proof.HM (orderFiveSum)
open QED.ChainProof.SetCLink (relabel_eq_relabelK)

variable {nf nA N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- Every vertex is a fermion vertex on the open line of the first external fermion. -/
def OnLine (C : Contraction (nf + 1) nA κ) : Prop :=
  ∀ t : Fin N, ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

instance (C : Contraction (nf + 1) nA κ) : Decidable (OnLine C) := by
  unfold OnLine
  infer_instance

/-- **No closed fermion loop**, for a self-energy contraction: every vertex is on the open line. -/
abbrev IsOpenLineOnlySE (C : Contraction 1 0 κ) : Prop := OnLine C

theorem isOpenLineOnly_iff (C : Contraction 1 1 κ) :
    QED.ThreeLoop.IsOpenLineOnly C ↔ OnLine C := Iff.rfl

theorem sameCycle_relabelK (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf nA κ) (x y : Fin nf ⊕ Wick.FermionVertex κ) :
    (relabelK π hκ C).1.1.SameCycle (extFK π hκ x) (extFK π hκ y) ↔ C.1.1.SameCycle x y := by
  have key : ∀ i : ℤ, ((relabelK π hκ C).1.1 ^ i) (extFK π hκ x) =
      extFK π hκ ((C.1.1 ^ i) x) := by
    intro i
    have e : (relabelK π hκ C).1.1 = (extFK π hκ).permCongrHom C.1.1 := rfl
    rw [e, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (extFK π hκ).injective (by rw [← key, hi])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩

/-- **The condition is invariant under relabelling.** -/
theorem onLine_relabelK_iff (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction (nf + 1) nA κ) : OnLine (relabelK π hκ C) ↔ OnLine C := by
  constructor
  · intro h t
    obtain ⟨v, hv, hc⟩ := h (π t)
    obtain ⟨v, rfl⟩ := (fvMap π hκ).surjective v
    refine ⟨v, π.injective (by rw [← fvMap_val π hκ, hv]), ?_⟩
    exact (sameCycle_relabelK π hκ C (.inl 0) (.inr v)).1 hc
  · intro h t
    obtain ⟨t, rfl⟩ := π.surjective t
    obtain ⟨v, rfl, hv⟩ := h t
    exact ⟨fvMap π hκ v, rfl, (sameCycle_relabelK π hκ C (.inl 0) (.inr v)).2 hv⟩

/-! ### The representatives -/

theorem onLine_repR : OnLine repR := by decide +kernel
theorem onLine_repX : OnLine repX := by decide +kernel
theorem onLine_repF : OnLine repF := by decide +kernel
theorem onLine_repC1 : OnLine repC1 := by decide +kernel
theorem onLine_repC2 : OnLine repC2 := by decide +kernel
theorem not_onLine_repV : ¬ OnLine repV := by decide +kernel
theorem not_onLine_repP0 : ¬ OnLine repP0 := by decide +kernel
theorem not_onLine_repP1 : ¬ OnLine repP1 := by decide +kernel

theorem onLine_class5 : ∀ c : Class5, OnLine c.rep ↔ c ≠ .VP ∧ c ≠ .Fp ∧ c ≠ .Fm := by
  decide +kernel

theorem onLine_repD2In : OnLine repD2In := by decide +kernel
theorem onLine_repD2Out : OnLine repD2Out := by decide +kernel
theorem onLine_repD1At1 : OnLine repD1At1 := by decide +kernel
theorem onLine_repD1At2 : OnLine repD1At2 := by decide +kernel
theorem onLine_repD1At3 : OnLine repD1At3 := by decide +kernel
theorem not_onLine_repD3Slot0 : ¬ OnLine repD3Slot0 := by decide +kernel
theorem not_onLine_repD3Slot1 : ¬ OnLine repD3Slot1 := by decide +kernel

/-- The level-`1` trees have no closed loop. -/
theorem onLine_tree_se : ∀ C : Contraction 1 0 (fun _ : Fin 1 => .fermionCt),
    IsOnePI C → OnLine C := by
  decide +kernel

theorem onLine_tree_vtx : ∀ C : Contraction 1 1 (fun _ : Fin 1 => .gaugeCt),
    IsOnePI C → OnLine C := by
  decide +kernel

/-! ### The sums over the classes -/

/-- `G` has the constant value `g` on the relabellings of `C`. -/
def ConstOn (G : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf nA κ → ℂ)
    (C : Contraction nf nA κ) (g : ℂ) : Prop :=
  ∀ {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t),
    G (relabelK π hκ C) = g

/-- **The order-`4` sum over the 1PI one-fermion contractions**, for a functional constant on each
class. -/
theorem sum_order_four_of_const
    {instD : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      DecidablePred (IsOnePI (nf := 1) (nA := 0) (κ := κ))}
    (G : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → ℂ)
    {gR gX gV gF gP0 gP1 gC1 gC2 : ℂ} (hR : ConstOn G repR gR) (hX : ConstOn G repX gX)
    (hV : ConstOn G repV gV) (hF : ConstOn G repF gF) (hP0 : ConstOn G repP0 gP0)
    (hP1 : ConstOn G repP1 gP1) (hC1 : ConstOn G repC1 gC1) (hC2 : ConstOn G repC2 gC2) :
    ∑ N ∈ Finset.range (4 + 1), (N.factorial : ℂ)⁻¹ *
      ∑ κ ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
          (fun κ => ∑ t, (κ t).order = 4),
        ∑ C ∈ @Finset.filter (Contraction 1 0 κ) (fun C => IsOnePI C) (instD N κ) Finset.univ,
          ((fermionSign C : ℤ) : ℂ) * G C =
      gR + gX - gV + gF + gP0 + gP1 + gC1 + gC2 := by
  obtain rfl : instD = fun N κ => Classical.decPred _ := Subsingleton.elim _ _
  have hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ) {g : ℂ}, ConstOn G C g →
      ((fermionSign (relabelK π hκ C) : ℤ) : ℂ) * G (relabelK π hκ C) =
        ((fermionSign C : ℤ) : ℂ) * g :=
    fun π hκ C g h => by
      have e : G (relabelK π hκ C) = g := h π hκ
      rw [fermionSign_relabelK, e]
  obtain ⟨sR, sX, sV, sF, sP0, sP1, sC1, sC2⟩ := fermionSign_reps
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, filter_order_eq_four_zero,
    filter_order_eq_four_one, filter_order_eq_four_two, filter_order_eq_four_three,
    filter_order_eq_four_four, Finset.sum_empty, Finset.sum_singleton,
    List.sum_toFinset _ nodup_kinds_two, List.sum_toFinset _ nodup_kinds_three,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [sum_isOnePI_eq_list _ onePI_gC_nodup isOnePI_iff_gC,
    sum_isOnePI_eq_list _ onePI_Cg_nodup isOnePI_iff_Cg,
    sum_isOnePI_eq_list _ onePI_ff_nodup isOnePI_iff_ff,
    sum_isOnePI_eq_list _ onePI_fp_nodup isOnePI_iff_fp,
    sum_isOnePI_eq_list _ onePI_pf_nodup isOnePI_iff_pf,
    sum_isOnePI_eq_list _ onePI_pp_nodup isOnePI_iff_pp,
    sum_isOnePI_eq_list _ onePI_ggf_nodup isOnePI_iff_ggf,
    sum_isOnePI_eq_list _ onePI_ggp_nodup isOnePI_iff_ggp,
    sum_isOnePI_eq_list _ onePI_gfg_nodup isOnePI_iff_gfg,
    sum_isOnePI_eq_list _ onePI_gpg_nodup isOnePI_iff_gpg,
    sum_isOnePI_eq_list _ onePI_fgg_nodup isOnePI_iff_fgg,
    sum_isOnePI_eq_list _ onePI_pgg_nodup isOnePI_iff_pgg,
    sum_isOnePI_eq_list _ onePI_gggg_nodup isOnePI_iff_gggg,
    ← List.take_append_drop 36 onePI_gggg, onePI_gggg_take_eq_relabelK,
    onePI_gggg_drop_eq_relabelK, onePI_gC_eq_relabelK, onePI_Cg_eq_relabelK,
    onePI_ggf_eq_relabelK, onePI_ggp_eq_relabelK, onePI_gfg_eq_relabelK, onePI_gpg_eq_relabelK,
    onePI_fgg_eq_relabelK, onePI_pgg_eq_relabelK]
  simp only [onePI_ff, onePI_fp, onePI_pf, onePI_pp, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.cons_append, List.nil_append, hinv _ _ _ hR, hinv _ _ _ hX, hinv _ _ _ hV,
    hinv _ _ _ hF, hinv _ _ _ hP0, hinv _ _ _ hP1, hinv _ _ _ hC1, hinv _ _ _ hC2,
    sR, sX, sV, sF, sP0, sP1, sC1, sC2]
  simp only [Nat.factorial]
  push_cast
  ring

/-- **The order-`5` sum over the 1PI vertex contractions**, for a functional constant on each
class. -/
theorem orderFiveSum_of_const
    (G : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → ℂ)
    {g : Class5 → ℂ} {g' : CtClass → ℂ} (h : ∀ c : Class5, ConstOn G c.rep (g c))
    (h' : ∀ c : CtClass, ConstOn G c.rep (g' c)) :
    orderFiveSum (fun _ _ C => G C) =
      ∑ c : Class5, (c.sign : ℂ) * g c + ∑ c : CtClass, g' c := by
  have h5 : ∑ c : Class5, (c.sign : ℂ) * ∑ π : Equiv.Perm (Fin 5), G (relabel π c.rep) =
      (Nat.factorial 5 : ℂ) * ∑ c : Class5, (c.sign : ℂ) * g c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : ∀ π : Equiv.Perm (Fin 5), G (relabel π c.rep) = g c := fun π => by
      rw [relabel_eq_relabelK]
      exact h c (κ' := gauges 5) π fun _ => rfl
    simp only [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have a1 : ConstOn G repD2In (g' .d2In) := h' .d2In
  have a2 : ConstOn G repD2Out (g' .d2Out) := h' .d2Out
  have a3 : ConstOn G repD3Slot0 (g' .d3Slot0) := h' .d3Slot0
  have a4 : ConstOn G repD3Slot1 (g' .d3Slot1) := h' .d3Slot1
  have a5 : ConstOn G repD1At1 (g' .d1At1) := h' .d1At1
  have a6 : ConstOn G repD1At2 (g' .d1At2) := h' .d1At2
  have a7 : ConstOn G repD1At3 (g' .d1At3) := h' .d1At3
  have hct : ∑ c : CtClass, g' c = g' .d2In + g' .d2Out + g' .d3Slot0 + g' .d3Slot1 +
      g' .d1At1 + g' .d1At2 + g' .d1At3 := by
    rw [show (Finset.univ : Finset CtClass) =
      {.d2In, .d2Out, .d3Slot0, .d3Slot1, .d1At1, .d1At2, .d1At3} from rfl]
    simp
    ring
  unfold orderFiveSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [filter_order_eq_five_zero, filter_order_eq_five_one, filter_order_eq_five_two,
    filter_order_eq_five_three, filter_order_eq_five_four, filter_order_eq_five_five,
    List.sum_toFinset _ nodup_two, List.sum_toFinset _ nodup_three,
    List.sum_toFinset _ nodup_four, Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [sum_isOnePI_Cf, sum_isOnePI_Cp, sum_isOnePI_fC, sum_isOnePI_pC, sum_isOnePI_ggC,
    sum_isOnePI_gCg, sum_isOnePI_gff, sum_isOnePI_gfp, sum_isOnePI_gpf, sum_isOnePI_gpp,
    sum_isOnePI_Cgg, sum_isOnePI_fgf, sum_isOnePI_fgp, sum_isOnePI_ffg, sum_isOnePI_fpg,
    sum_isOnePI_pgf, sum_isOnePI_pgp, sum_isOnePI_pfg, sum_isOnePI_ppg, sum_isOnePI_gggf,
    sum_isOnePI_gggp, sum_isOnePI_ggfg, sum_isOnePI_ggpg, sum_isOnePI_gfgg, sum_isOnePI_gpgg,
    sum_isOnePI_fggg, sum_isOnePI_pggg, sum_isOnePI_gauges5]
  simp only [onePI_Cf, onePI_Cp, onePI_fC, onePI_pC, onePI_gff, onePI_gfp, onePI_gpf,
    onePI_gpp, onePI_fgf, onePI_fgp, onePI_ffg, onePI_fpg, onePI_pgf, onePI_pgp, onePI_pfg,
    onePI_ppg, List.map_nil, List.sum_nil]
  rw [h5, onePI_gggf_eq_relabelK, onePI_ggfg_eq_relabelK,
    onePI_gfgg_eq_relabelK, onePI_fggg_eq_relabelK, onePI_gggp_eq_relabelK,
    onePI_ggpg_eq_relabelK, onePI_gpgg_eq_relabelK, onePI_pggg_eq_relabelK,
    onePI_ggC_eq_relabelK, onePI_gCg_eq_relabelK, onePI_Cgg_eq_relabelK]
  simp only [ConstOn] at a1 a2 a3 a4 a5 a6 a7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a2, a3, a4, a5, a6, a7]
  rw [hct]
  simp only [Nat.factorial]
  push_cast
  ring

end QED.ChainProof.SetESplit

end
