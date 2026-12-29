/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Dual
public import QED.FourLoop.GroupV.SoftLimit.HalfSum
public import QED.FourLoop.GroupV.SoftLimit.Scales
public import QED.FourLoop.GroupV.SoftLimit.TransverseBlocks

/-!
# The gain of a transverse vertex

* `GammaRep.hasTransverseBound`: a half with a transverse vertex at a soft crossing photon, next
  to a projector, has one more factor `τ`.

For most terms this is `easy_terms`. In the others a hard block lies around the vertex, between
two soft gaps. With the soft momenta set to zero inside the block, and a projector at its two
outer lines, the term vanishes by the equations on the shell; the difference has the factor `τ`.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- Half of the matrix `T.shellProj`. -/
private def halfShellProj (T : LineAlgebra D A) : A := (1 / 2 : ℂ) • T.shellProj

/-- Half of the matrix `1 + T.external`, the complement of `halfShellProj`. -/
private def halfComplement (T : LineAlgebra D A) : A := (1 / 2 : ℂ) • (1 + T.external)

omit [NeZero D] in
private theorem projector_add (T : LineAlgebra D A) : halfShellProj T + halfComplement T = 1 := by
  unfold halfShellProj halfComplement
  rw [← smul_add]
  have h : T.shellProj + (1 + T.external) = (2 : ℂ) • (1 : A) := by
    rw [two_smul]
    unfold LineAlgebra.shellProj
    abel
  rw [h, smul_smul]
  norm_num

/-- The dressed line at place `e` of a word with the sets `X` in its gaps. -/
private def baseLine (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon) (z : MomentumSample D) (e : ℕ) : A :=
  dressedLine T t u (X e) (momenta u z (photonsOver w e))

/-- The lines in which the block from `lo` to `hi` carries only the momenta of the photons of `H`,
and its two outer lines carry the projector. -/
private def frozenLine (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon) (H : Finset Photon)
    (lo hi : ℕ) (z : MomentumSample D) (e : ℕ) : A :=
  if lo ≤ e ∧ e < hi then dressedLine T t u (X e) (momenta u z (photonsOver w e ∩ H))
  else if e = hi then baseLine T t u w X z e * halfShellProj T
  else if e + 1 = lo then halfShellProj T * baseLine T t u w X z e
  else baseLine T t u w X z e

private theorem selected_height (u : Times) (hu : ∀ a, 0 < u a) (z : MomentumSample D)
    (w : List (Point 4)) (e : ℕ) : topScale u w e / 16 ≤ height (momenta u z (photonsOver w e)) :=
        by
  rw [(scaledMomentum_data u hu z (photonsOver w e)).2.1]
  have h16 : (0 : ℝ) < 16 := by norm_num
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ h16.le
  exact (Finset.fold_max_le _).mpr
    ⟨Finset.sum_nonneg fun a _ => (hu a).le, fun a ha => Finset.single_le_sum (fun a _ => (hu
        a).le) ha⟩

private theorem continuous_momenta (u : Times) (s : Finset Photon) : Continuous (fun z :
    MomentumSample D => momenta u z s) := by
  have h : (fun z : MomentumSample D => momenta u z s) = sampleMomentum u (0 : Momentum D) s := by
    funext z
    simp [momenta, sampleMomentum]
  rw [h]
  exact continuous_sampleMomentum u (0 : Momentum D) s

private theorem gap_momentum_strip {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (e : ℕ) (hX : Disjoint (wordPhotons w) (X e))
    (s : Finset Photon) (hs : s ⊆ photonsOver w e) (hne : s.Nonempty) (z : MomentumSample D) :
    IsInStrip (stripHeight (X e)) (momenta (softScales S τ) z s) :=
  momentum_strip _ (softScales_pos hτ.1) (softScales_le_one hτ.2) z hne
    ((div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (hs.trans photonsOver_subset_wordPhotons))
      (by norm_num : (0 : ℝ) ≤ 16)).trans (card_div_le_stripHeight hX))

private theorem line_polynomial (T : LineAlgebra D A) {t : Times} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hb : LineBounds T t C N) {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (e : ℕ) (hX : Disjoint (wordPhotons w) (X e))
    (s : Finset Photon) (hs : s ⊆ photonsOver w e) (hne : s.Nonempty) (z : MomentumSample D) {a b :
        ℝ} (hb' : 0 < b)
    (hasp : aspect (momenta (softScales S τ) z s) ≤ a) (hht :
        b / 16 ≤ height (momenta (softScales S τ) z s)) :
    ‖dressedLine T t (softScales S τ) (X e) (momenta (softScales S τ) z s)‖ ≤ 16 * C * a ^ N * (1 /
        b) := by
  let K := momenta (softScales S τ) z s
  have hK := gap_momentum_strip (S := S) hτ w X e hX s hs hne z
  have h := (hb.bounded (X e) (softScales S τ) (scales_inside hτ)).2 K hK hK.1.le
  have hp : 0 ≤ aspect K := add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hK.1.le)
  have hn := mul_le_mul_of_nonneg_left hht (norm_nonneg (dressedLine T t (softScales S τ) (X e) K))
  have he := hn.trans (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hasp _) hC))
  rw [show 16 * C * a ^ N * (1 / b) = (16 * C * a ^ N) / b by ring]
  apply (le_div_iff₀ hb').mpr
  calc
    _ ≤ C * a ^ N * 16 := by nlinarith [mul_le_mul_of_nonneg_right he (show (0 :
        ℝ) ≤ 16 by norm_num)]
    _ = _ := by ring

private theorem chosen_good (T : LineAlgebra D A) {t : Times} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hb : LineBounds T t C N) {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (e : ℕ) (hX : Disjoint (wordPhotons w) (X e))
    (s : Finset Photon) (hs : s ⊆ photonsOver w e) (hne : s.Nonempty) :
    IsModerate (fun z (_ : Polarizations D) => dressedLine T t (softScales S τ) (X e) (momenta
        (softScales S τ) z s)) := by
  let u := softScales S τ
  let a := hne.choose
  have ha : a ∈ s := hne.choose_spec
  let b := u a
  have hb' := softScales_pos (S := S) hτ.1 a
  have hstrip := gap_momentum_strip (D := D) (S := S) hτ w X e hX s hs hne
  have hcont := (hb.bounded (X e) u (scales_inside hτ)).1
  refine ⟨fun _ => hcont.comp_continuous (continuous_momenta u s) hstrip,
    16 * C * (1 / b), by positivity, N, ?_⟩
  intro z r
  have hasp := aspect_momenta_le u (softScales_pos hτ.1) z (Finset.subset_univ s)
  have hht := momentum_height_ge (S := S) hτ.1 z ha
  exact (line_polynomial T hC hb hτ w X e hX s hs hne z hb' hasp hht).trans_eq (by
    simp only [momentWeight, aspectProd, Finset.prod_pow]; ring)

private theorem frozen_good (T : LineAlgebra D A) {t : Times} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hb : LineBounds T t C N) {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (H : Finset Photon) (lo hi e : ℕ)
    (hX : Disjoint (wordPhotons w) (X e)) (hc : (photonsOver w e).Nonempty)
    (hh : lo ≤ e → e < hi → (photonsOver w e ∩ H).Nonempty) :
    IsModerate (fun z (_ : Polarizations D) => frozenLine T t (softScales S τ) w X H lo hi z e) :=
        by
  have hbase := chosen_good T hC hb (S := S) hτ w X e hX _ Subset.rfl hc
  by_cases h : lo ≤ e ∧ e < hi
  · simpa only [frozenLine, ite_eq_left h] using
      chosen_good T hC hb (S := S) hτ w X e hX _ Finset.inter_subset_left (hh h.1 h.2)
  by_cases hr : e = hi
  · simpa only [frozenLine, baseLine, ite_eq_right h, ite_eq_left hr] using
      isModerate_mul hbase (isModerate_const (fun _ => halfShellProj T))
  by_cases hl : e + 1 = lo
  · simpa only [frozenLine, baseLine, ite_eq_right h, ite_eq_right hr, ite_eq_left hl] using
      isModerate_mul (isModerate_const (fun _ => halfShellProj T)) hbase
  · simpa only [frozenLine, baseLine, ite_eq_right h, ite_eq_right hr, ite_eq_right hl] using hbase

/-- A constant for the bounds of the lines and the vertices. -/
private def lineFactor (T : LineAlgebra D A) (C : ℝ) : ℝ :=
  matrixConstant T + 256 * C * (1 + ‖halfShellProj T‖)

/-- The bounds of a line and of its frozen form; their difference has one more factor `τ`. -/
private theorem frozen_size (T : LineAlgebra D A) {t : Times} {C : ℝ} {N : ℕ}
    (hC : 1 ≤ C) (hb : LineBounds T t C N) {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (H : Finset Photon) (lo hi e : ℕ) (he :
        e < lineCount w)
    (hX : Disjoint (wordPhotons w) (X e)) (hc : (photonsOver w e).Nonempty)
    (hH : Disjoint H S)
    (hh : lo ≤ e → e < hi → (photonsOver w e ∩ H).Nonempty ∧ photonsOver w e \ H ⊆ S ∧
        e ∉ softGaps w S)
    (hl : e + 1 = lo → e ∈ softGaps w S) (hr : e = hi → e ∈ softGaps w S) (z : MomentumSample D) :
    let u := softScales S τ
    let a := aspectProd z (wordPhotons w)
    let cap := lineFactor T C * a ^ (2 * N + 1) * (1 / topScale u w e)
    ‖baseLine T t u w X z e‖ ≤ cap ∧ ‖frozenLine T t u w X H lo hi z e‖ ≤ cap ∧
      ‖baseLine T t u w X z e - frozenLine T t u w X H lo hi z e‖ ≤ cap * τ := by
  intro u a cap
  let K := momenta u z (photonsOver w e)
  let M := lineFactor T C
  have hM : 256 * C * (1 + ‖halfShellProj T‖) ≤ M := by
    unfold M lineFactor
    linarith [le_matrixConstant T]
  have hM' : 256 * C ≤ M := by
    nlinarith [norm_nonneg (halfShellProj T), mul_nonneg (show 0 ≤ C by linarith) (norm_nonneg
        (halfShellProj T))]
  have hM'' : 16 * C * ‖halfShellProj T‖ ≤ M := by
    nlinarith [norm_nonneg (halfShellProj T), mul_nonneg (show 0 ≤ C by linarith) (norm_nonneg
        (halfShellProj T))]
  have hc0 := zero_le_one.trans hC
  have hm0 : 0 ≤ M := le_trans (by positivity : 0 ≤ 256 * C) hM'
  have ha : 1 ≤ a := one_le_aspectProd z _
  have ha0 := zero_le_one.trans ha
  have hap : a ^ N ≤ a ^ (2 * N + 1) := pow_le_pow_right₀ ha (by omega)
  have htop : 0 < topScale u w e :=
      by rw [top_scales hτ he hc]; split <;> first | exact hτ.1 | exact zero_lt_one
  have hcap0 : 0 ≤ cap := by change 0 ≤ M * a ^ (2 * N + 1) * _; positivity
  have hK := gap_momentum_strip (S := S) hτ w X e hX _ Subset.rfl hc z
  have hu := scales_inside (S := S) hτ
  have hbase : ‖baseLine T t u w X z e‖ ≤ 16 * C * a ^ N * (1 / topScale u w e) :=
    line_polynomial T (zero_le_one.trans hC) hb hτ w X e hX _ Subset.rfl hc z htop
      (aspect_momenta_le u (softScales_pos hτ.1) z photonsOver_subset_wordPhotons) (selected_height
          u (softScales_pos hτ.1) z w e)
  have hcmp {m : ℝ} (hm : m ≤ M) (hm' : 0 ≤ m) :
      m * a ^ N * (1 / topScale u w e) ≤ cap := by
    change _ ≤ M * a ^ (2 * N + 1) * _
    gcongr
  have hbase' := hbase.trans (hcmp (by linarith) (by positivity))
  refine ⟨hbase', ?_⟩
  by_cases hmid : lo ≤ e ∧ e < hi
  · obtain ⟨hopen, hsoft, hhard⟩ := hh hmid.1 hmid.2
    let K' := momenta u z (photonsOver w e ∩ H)
    have htop1 : topScale u w e = 1 := by rw [show u = softScales S τ from rfl,
        top_scales hτ he hc, ite_eq_right hhard]
    have hK' := gap_momentum_strip (S := S) hτ w X e hX _ Finset.inter_subset_left hopen z
    obtain ⟨j, hj⟩ := hopen
    have hja : j ∉ S := fun h => Finset.disjoint_left.mp hH (Finset.mem_inter.mp hj).2 h
    have huj : softScales S τ j = 1 := by simp [softScales, hja]
    have hh' := momentum_height_ge (S := S) hτ.1 z hj
    rw [huj] at hh'
    have hhh : 1 / 16 ≤ height K := htop1 ▸ selected_height u (softScales_pos hτ.1) z w e
    have hkap : aspect K ≤ a := aspect_momenta_le u (softScales_pos hτ.1) z
        photonsOver_subset_wordPhotons
    have hkap' : aspect K' ≤ a :=
      aspect_momenta_le u (softScales_pos hτ.1) z (Finset.inter_subset_left.trans
          photonsOver_subset_wordPhotons)
    have hshift : ‖K - K'‖ ≤ τ * a := by
      change ‖momenta u z (photonsOver w e) - momenta u z (photonsOver w e ∩ H)‖ ≤ _
      rw [momentum_sdiff]
      exact momentum_small hτ.1 z hsoft (Finset.sdiff_subset.trans photonsOver_subset_wordPhotons)
    have hd := hb.lips (X e) u hu K K' hK hK'
    have hap' : 0 ≤ aspect K := add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hK.1.le)
    have hap'' : 0 ≤ aspect K' := add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hK'.1.le)
    have hp : (aspect K * aspect K') ^ N ≤ a ^ (2 * N) := by
      rw [show a ^ (2 * N) = a ^ N * a ^ N by rw [Nat.mul_comm 2 N, pow_mul, pow_two], mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hap' hkap _) (pow_le_pow_left₀ hap'' hkap' _)
        (pow_nonneg hap'' _) (pow_nonneg (zero_le_one.trans ha) _)
    have hcost : ‖dressedLine T t u (X e) K - dressedLine T t u (X e) K'‖ ≤ 256 * C * a ^ (2 * N +
        1) * τ := by
      have hq := mul_le_mul hhh hh' (by norm_num : (0 : ℝ) ≤ 1 / 16) hK.1.le
      have hq' := mul_le_mul_of_nonneg_left hq (norm_nonneg (dressedLine T t u (X e) K -
          dressedLine T t u (X e) K'))
      have hz := mul_le_mul (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hC)) hshift
        (norm_nonneg _) (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans ha) _))
      rw [pow_succ]
      convert mul_le_mul_of_nonneg_right (hq'.trans (hd.trans hz)) (show (0 :
          ℝ) ≤ 256 by norm_num) using 1 <;> ring
    simp only [frozenLine, ite_eq_left hmid]
    refine ⟨?_, ?_⟩
    · apply le_trans (line_polynomial T (zero_le_one.trans hC) hb hτ w X e hX _
        Finset.inter_subset_left ⟨j,hj⟩ z htop hkap' (by simpa [htop1] using hh'))
      exact hcmp (by linarith) (by positivity)
    · change ‖dressedLine T t u (X e) K - dressedLine T t u (X e) K'‖ ≤ _
      refine hcost.trans ?_
      change _ ≤ M * a ^ (2 * N + 1) * (1 / topScale u w e) * τ
      rw [htop1, div_self one_ne_zero, mul_one]
      gcongr
      exact hτ.1.le
  · have hboundP : ‖baseLine T t u w X z e‖ * ‖halfShellProj T‖ ≤ cap := by
      calc
        _ ≤ (16 * C * a ^ N * (1 / topScale u w e)) * ‖halfShellProj T‖ :=
            mul_le_mul_of_nonneg_right hbase (norm_nonneg _)
        _ = (16 * C * ‖halfShellProj T‖) * a ^ N * (1 / topScale u w e) := by ring
        _ ≤ _ := hcmp hM'' (by positivity)
    have hcomp (hv : e ∈ softGaps w S) : C * a ^ N ≤ cap * τ := by
      have htt : topScale u w e = τ := by rw [show u = softScales S τ from rfl,
          top_scales hτ he hc, ite_eq_left hv]
      change _ ≤ M * a ^ (2 * N + 1) * (1 / topScale u w e) * τ
      rw [htt, mul_assoc (M * a ^ (2 * N + 1)), div_mul_cancel₀ _ hτ.1.ne', mul_one]
      gcongr
      linarith
    have hside (P : A) (hP : ‖P‖ ≤ C * aspect K ^ N) : ‖(1 / 2 : ℂ) • P‖ ≤ C * a ^ N := by
      rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
      refine (by nlinarith [norm_nonneg P] : (1 / 2 : ℝ) * ‖P‖ ≤ ‖P‖).trans (hP.trans ?_)
      have hk : aspect K ≤ a := aspect_momenta_le u (softScales_pos hτ.1) z
          photonsOver_subset_wordPhotons
      have hp : 0 ≤ aspect K := add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hK.1.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hk _) (zero_le_one.trans hC)
    have hc' := hb.complement (X e) u hu K hK
    have hsum := projector_add T
    have hpq : 1 - halfShellProj T = halfComplement T :=
        sub_eq_of_eq_add (hsum.symm.trans (add_comm _ _))
    by_cases hright : e = hi
    · simp only [frozenLine, ite_eq_right hmid, ite_eq_left hright]
      refine ⟨(norm_mul_le _ _).trans hboundP, ?_⟩
      have heq : baseLine T t u w X z e - baseLine T t u w X z e * halfShellProj T =
          (1 / 2 : ℂ) • (baseLine T t u w X z e * (1 + T.external)) := by
        rw [← mul_smul_comm]
        change _ = baseLine T t u w X z e * halfComplement T
        rw [← hpq, mul_sub, mul_one]
      rw [heq]
      exact (hside _ hc'.2).trans (hcomp (hr hright))
    by_cases hleft : e + 1 = lo
    · simp only [frozenLine, ite_eq_right hmid, ite_eq_right hright, ite_eq_left hleft]
      refine ⟨(norm_mul_le _ _).trans (by rw [mul_comm]; exact hboundP), ?_⟩
      have heq : baseLine T t u w X z e - halfShellProj T * baseLine T t u w X z e =
          (1 / 2 : ℂ) • ((1 + T.external) * baseLine T t u w X z e) := by
        rw [← smul_mul_assoc]
        change _ = halfComplement T * baseLine T t u w X z e
        rw [← hpq, sub_mul, one_mul]
      rw [heq]
      exact (hside _ hc'.1).trans (hcomp (hl hleft))
    · simp [frozenLine, hmid, hright, hleft, hbase', mul_nonneg hcap0 hτ.1.le]

omit [NormedAlgebra ℂ A] in
private theorem mats_single (p : Point 4) (L : ℕ → A) (G : Point 4 → A) : Word.wordMatrix [p] L G =
    G p := by
  simp [Word.wordMatrix, lineCount, List.ofFn_succ]

omit [NormedAlgebra ℂ A] in
/-- The outgoing factor precedes the line at the junction, then the incoming factor. -/
private theorem mats_append (a b : List (Point 4)) (ha : a ≠ []) (hb : b ≠ []) (L : ℕ → A) (G :
    Point 4 → A) :
    Word.wordMatrix (a ++ b) L G =
      Word.wordMatrix b (fun e => L (a.length + e)) G * L (a.length - 1) * Word.wordMatrix a L G :=
          by
  induction a generalizing L with
  | nil => contradiction
  | cons p a ih =>
    cases a with
    | nil =>
      obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hb
      rw [mats_single]
      simpa only [List.singleton_append, List.length_singleton, Nat.reduceSub,
          Nat.add_comm 1] using wordMatrix_cons p q qs L G
    | cons q qs =>
      simp only [List.cons_append]
      rw [wordMatrix_cons, wordMatrix_cons, ← List.cons_append,
          ih (List.cons_ne_nil _ _) (fun e => L (e+1))]
      have hshift : (fun e => L ((q :: qs).length + e + 1)) =
          fun e => L ((p :: q :: qs).length + e) := by funext e; congr 1; simp; omega
      have hcut : (q :: qs).length - 1 + 1 = (p :: q :: qs).length - 1 := by simp
      rw [hshift, hcut]
      simp only [mul_assoc]

omit [NormedAlgebra ℂ A] in
private theorem mats_map (w : List (Point 4)) (f : Point 4 → Point 4) (L : ℕ → A) (G : Point 4 →
    A) :
    Word.wordMatrix (w.map f) L G = Word.wordMatrix w L (G ∘ f) := by
  induction w generalizing L with
  | nil => simp [Word.wordMatrix]
  | cons p w ih =>
    cases w with
    | nil => simp [mats_single]
    | cons q qs => simp only [List.map_cons, wordMatrix_cons, Function.comp_apply, ← ih]

/-- The part of a half after the block, with the line next to the block. -/
private def leftFrame (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon) (hi : ℕ)
    (post : List Photon) (G : Polarizations D → Point 4 → A) : SampleKernel D A :=
  fun z r => (1 / 2 : ℂ) •
    (Word.wordMatrix (wordPoints post) (fun e => baseLine T t u w X z (hi + 1 +
        e)) (G r) * baseLine T t u w X z hi)

/-- The part of a half before the block, with the line next to the block. -/
private def rightFrame (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon)
    (pre : List Photon) (G : Polarizations D → Point 4 → A) : SampleKernel D A :=
  fun z r => if pre = [] then 1 else (1 / 2 : ℂ) •
    (baseLine T t u w X z (pre.length - 1) * Word.wordMatrix (pre.map Word.Point.photon) (baseLine
        T t u w X z) (G r) * T.shellProj)

/-- The matrix product of a block around the external vertex with the matrix `V`. -/
private def blockKernel (T : LineAlgebra D A) (t u : Times) (V : A) (X : ℕ → Finset Photon) (lo :
    ℕ) (l r : List Photon) : SampleKernel D A :=
  fun z s => Word.wordMatrix (blockPoints .external l r)
    (fun e => dressedLine T t u (X (lo + e)) (momenta u z (photonsOver (blockPoints .external l r)
        e)))
    (vertexMatrix { T with external := V } s)

private theorem block_eval_eq (T : LineAlgebra D A) (t u : Times) (Z U : Finset Photon) (hZU :
    Disjoint Z U)
    {i : Photon} (hiZ : i ∈ Z) (V : Photon → A) (l r : List Photon) (hH : blockPhotons l r ⊆ U)
    (w : List (Point 4)) (X : ℕ → Finset Photon) (lo : ℕ) (z : MomentumSample D) (s :
        Polarizations D)
    (hcover : ∀ e < l.length + r.length,
      photonsOver w (lo + e) ∩ blockPhotons l r = photonsOver (blockPoints .external l r) e) :
    Word.wordMatrix (blockPoints (.photon i) l r)
      (fun e => frozenLine T t u w X (blockPhotons l r) lo (lo + l.length + r.length) z (lo + e))
      (vertexOn T U V s) = blockKernel T t u (V i) X lo l r z s := by
  let f : Point 4 → Point 4 := fun p => if p = .external then .photon i else p
  have he : blockPoints (.photon i) l r = (blockPoints .external l r).map f := by
    simp [blockPoints, f, List.map_map, Function.comp_def]
  rw [he, mats_map]
  apply mats_congr_used
  · intro e he
    rw [lineCount_blockPoints] at he
    have hm : lo ≤ lo + e ∧ lo + e < lo + l.length + r.length := by omega
    simp only [frozenLine, ite_eq_left hm, hcover e he]
  · intro p hp
    cases p with
    | photon a =>
      have hmem : a ∈ wordPhotons (blockPoints .external l r) := mem_wordPhotons.mpr hp
      have ha := hH (wordPhotons_blockPoints l r ▸ hmem)
      simp [f, vertexOn, vertexMatrix, ha]
    | external => simp [f, vertexOn, vertexMatrix, fun h => Finset.disjoint_left.mp hZU hiZ h]
    | unit | transfer => simp [f, vertexOn, vertexMatrix]

/-- The matrix product with the frozen lines has a projector on both sides of the hard block. -/
private theorem frozen_factor (T : LineAlgebra D A) (t u : Times) (Z U : Finset Photon) (hZU :
    Disjoint Z U)
    {i : Photon} (hiZ : i ∈ Z) (V : Photon → A) (w0 pre l r post : List Photon) (hH :
        blockPhotons l r ⊆ U)
    (hw : w0 = pre ++ (l ++ [i] ++ r) ++ post) (X : ℕ → Finset Photon) (z : MomentumSample D) (s :
        Polarizations D)
    (hcover : ∀ e < l.length + r.length,
      photonsOver (wordPoints w0) (pre.length + e) ∩ blockPhotons l r =
          photonsOver (blockPoints .external l r) e) :
    let w := wordPoints w0
    let lo := pre.length
    let hi := lo + l.length + r.length
    let G := vertexOn T U V
    wordEval w (frozenLine T t u w X (blockPhotons l r) lo hi) G z s * T.shellProj =
      leftFrame T t u w X hi post G z s * (T.shellProj * blockKernel T t u (V i) X lo l r z s *
          T.shellProj) *
        rightFrame T t u w X pre G z s := by
  intro w lo hi G
  let P := pre.map Word.Point.photon
  let M := blockPoints (.photon i) l r
  let Q := wordPoints post
  let F := frozenLine T t u w X (blockPhotons l r) lo hi z
  let B := baseLine T t u w X z
  have hlenP : P.length = lo := by simp [P, lo]
  have hlenM : lo + M.length = hi + 1 := by simp [M, blockPoints, hi]; omega
  have hM : M ≠ [] := by simp [M, blockPoints]
  have hQ : Q ≠ [] := by simp [Q]
  have heq : w = P ++ M ++ Q := wordPoints_eq_block _ _ _ _ _ _ hw
  have hlast : F hi = B hi * halfShellProj T := by simp [F, frozenLine, B]
  have hfirst : pre ≠ [] → F (lo-1) = halfShellProj T * B (lo-1) := by
    intro h
    have hlo : 0 < lo := List.length_pos_iff.mpr h
    have hh : lo - 1 ≠ hi := by dsimp [hi]; omega
    have hlt : ¬ lo ≤ lo - 1 := by omega
    simp [F, frozenLine, B, hlt, hh, Nat.sub_add_cancel (Nat.succ_le_of_lt hlo)]
  have hpre : Word.wordMatrix P F (G s) = Word.wordMatrix P B (G s) := by
    apply mats_congr_used
    · intro e he
      have hlt : e + 1 < lo := by unfold lineCount at he; omega
      have hh : e ≠ hi := by dsimp [hi]; omega
      simp [F, frozenLine, B, show ¬ lo ≤ e by omega, hh, show e + 1 ≠ lo by omega]
    · intro _ _
      rfl
  have hpost : Word.wordMatrix Q (fun e => F (hi + 1 + e)) (G s) =
      Word.wordMatrix Q (fun e => B (hi + 1 + e)) (G s) := by
    apply mats_congr_used
    · intro e _
      have hlt : ¬ hi + 1 + e < hi := by omega
      have hne : hi + 1 + e + 1 ≠ lo := by dsimp [hi]; omega
      simp [F, frozenLine, B, hlt, hne, show hi + 1 + e ≠ hi by omega]
    · intro _ _
      rfl
  have hblock := block_eval_eq T t u Z U hZU hiZ V l r hH w X lo z s hcover
  change Word.wordMatrix M (fun e => F (lo + e)) (G s) =
      blockKernel T t u (V i) X lo l r z s at hblock
  have hadd : (fun e => F (lo + (M.length + e))) = fun e => F (hi + 1 + e) := by
    funext e
    rw [← Nat.add_assoc, hlenM]
  have hbridge : lo + (M.length - 1) = hi := by have := List.length_pos_iff.mpr hM; omega
  change Word.wordMatrix w F (G s) * T.shellProj = _
  have hjoin : Word.wordMatrix w F (G s) = Word.wordMatrix (P ++ (M ++ Q)) F (G s) := by rw [heq,
      List.append_assoc]
  rw [hjoin]
  by_cases h : pre = []
  · have hP : P = [] := by simp [P, h]
    have hlo : lo = 0 := by simp [lo, h]
    have hlen : M.length = hi + 1 := by omega
    have hbud : M.length - 1 = hi := by omega
    have hE : (fun e => F (lo + e)) = F := by rw [hlo]; simp only [zero_add]
    rw [hE] at hblock
    rw [hP, List.nil_append, mats_append M Q hM hQ, hbud, hlen, hpost, hlast, hblock]
    simp only [rightFrame, ite_eq_left h, mul_one, leftFrame, halfShellProj, mul_smul_comm,
        smul_mul_assoc, mul_assoc]
    rfl
  · have hP : P ≠ [] := by simpa [P]
    rw [mats_append P (M ++ Q) hP (List.append_ne_nil_of_right_ne_nil _ hQ), hlenP,
      mats_append M Q hM hQ, hadd, hbridge, hpost, hlast, hfirst h, hpre, hblock]
    simp only [leftFrame, rightFrame, ite_eq_right h, halfShellProj, mul_smul_comm, smul_mul_assoc,
        mul_assoc]
    rfl

private theorem contract_wrap {t u : Times} (ht₀ : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F M G : SampleKernel D A} (hm : IsModerate M) {H J : Finset Photon} (hd : Disjoint J H)
    (hF : DependsOn J F) (hG : DependsOn J G) (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u H (fun z s => F z s * M z s * G z s) x r =
      F x r * contractPhotons t u H M x r * G x r := by
  have he (y : Samples D H) : photonWeight t u H y •
      (∑ s : H → Fin D, F (mergeSample H x y) (mergeSample H r s) * M (mergeSample H x y)
          (mergeSample H r s) *
        G (mergeSample H x y) (mergeSample H r s)) =
      F x r * (photonWeight t u H y • ∑ s : H → Fin D,
          M (mergeSample H x y) (mergeSample H r s)) * G x r := by
    simp only [dependsOn_mergeSample hF hd, dependsOn_mergeSample hG hd, ← Finset.sum_mul,
        ← Finset.mul_sum]
    rw [mul_smul_comm, smul_mul_assoc]
  unfold contractPhotons
  simp only [he]
  have hi := integrable_contractPhotons ht₀ hu hm H x r
  rw [integral_mul_const_of_integrable (hi.const_mul _), integral_const_mul_of_integrable hi]

private theorem base_depends (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon)
    {H : Finset Photon} {e : ℕ} (he : Disjoint (photonsOver w e) H) :
    DependsOn (Finset.univ \ H) (fun z (_ : Polarizations D) => baseLine T t u w X z e) := by
  intro z r z' r' hz hr
  apply congrArg (dressedLine T t u (X e))
  exact Finset.sum_congr rfl fun a ha => congrArg (scaledMomentum (u a)) <|
    hz a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp he ha h⟩)

omit [NeZero D] [NormedAlgebra ℂ A] in
private theorem vertex_depends (T : LineAlgebra D A) (U H : Finset Photon) (V : Photon → A) (p :
    Point 4)
    (hp : ∀ a ∈ H, p ≠ .photon a) : DependsOn (Finset.univ \ H) (fun _ r => vertexOn T U V r p) :=
        by
  intro z r z' r' hz hr
  cases p with
  | photon a =>
    have hn : a ∉ H := fun ha => hp a ha rfl
    simp [vertexOn, hr a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)]
  | unit | transfer | external => rfl

private theorem left_depends (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon) (hi : ℕ)
    (post : List Photon) (U H : Finset Photon) (V : Photon → A) (hc : ∀ e ≥ hi,
        Disjoint (photonsOver w e) H)
    (hp : ∀ a ∈ H, a ∉ post) : DependsOn (Finset.univ \ H) (leftFrame T t u w X hi post (vertexOn T
        U V)) := by
  have hb := base_depends T t u w X (hc hi le_rfl)
  have hm := dependsOn_wordEval (wordPoints post) (fun z e => baseLine T t u w X z (hi + 1 + e))
    (vertexOn T U V) (Finset.univ \ H) (fun e _ => base_depends T t u w X (hc _ (by omega)))
    (fun p hp' => vertex_depends T U H V p (fun a ha he =>
        by subst p; exact hp a ha (by simpa [wordPoints, List.mem_map] using hp')))
  intro z r z' r' hz hr
  exact congrArg ((1 / 2 : ℂ) • ·) ((dependsOn_mul hm hb) z r z' r' hz hr)

private theorem right_depends (T : LineAlgebra D A) (t u : Times) (w : List (Point 4)) (X : ℕ →
    Finset Photon)
    (pre : List Photon) (U H : Finset Photon) (V : Photon → A) (hc : ∀ e < pre.length,
        Disjoint (photonsOver w e) H)
    (hp : ∀ a ∈ H, a ∉ pre) : DependsOn (Finset.univ \ H) (rightFrame T t u w X pre (vertexOn T U
        V)) := by
  intro z r z' r' hz hr
  by_cases he : pre = []
  · simp [rightFrame, he]
  simp only [rightFrame, ite_eq_right he]
  have hlen := List.length_pos_iff.mpr he
  have hb := base_depends T t u w X (hc (pre.length - 1) (by omega))
  have hm := dependsOn_wordEval (pre.map Word.Point.photon) (baseLine T t u w X) (vertexOn T U V)
      (Finset.univ \ H)
    (fun e h => base_depends T t u w X (hc e (by simp [lineCount] at h; omega)))
    (fun p hp' => vertex_depends T U H V p (fun a ha he =>
        by subst p; exact hp a ha (by simpa [List.mem_map] using hp')))
  exact congrArg (fun v => (1 / 2 : ℂ) • (v * T.shellProj)) ((dependsOn_mul hb hm) z r z' r' hz hr)

/-- A block of hard photons, each twice, around the crossing photon `i`: the gap after it is soft,
the gap before it is soft unless the block begins the word, and the gaps inside are not. -/
private def CriticalBlock (S U : Finset Photon) (w : List Photon) (i : Photon) : Prop :=
  ∃ pre l r post : List Photon,
    w = pre ++ (l ++ [i] ++ r) ++ post ∧
    (∀ j, (l ++ r).count j = 0 ∨ j ∈ U \ S ∧ (l ++ r).count j = 2) ∧
    (pre ≠ [] → pre.length - 1 ∈ softGaps (wordPoints w) S) ∧
    pre.length + l.length + r.length ∈ softGaps (wordPoints w) S ∧
    ∀ e, pre.length ≤ e → e < pre.length + l.length + r.length → e ∉ softGaps (wordPoints w) S

/-- The bound with a factor `τ` for the terms with the largest number of soft gaps. -/
private def HasCriticalBound (T : LineAlgebra D A) : Prop :=
  ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧
  ∀ S Z B : Finset Photon, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x : MomentumSample D, Disjoint Z B →
  ∀ U ⊆ B, ∀ f ∈ halfWords Z U, ∀ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
  ∀ i ∈ Z ∩ S, ∀ V : Photon → A,
  let w := wordPoints (List.ofFn f)
  IsSkeleton w → (softGaps w S).card = (Z ∩ S).card + 2 * (U ∩ S).card →
  CriticalBlock S U (List.ofFn f) i →
  (∀ e : Fin (Z.card + 2 * U.card), e.val ∉ softGaps w S → Disjoint (X e) S) →
  T.shellProj * V i * T.shellProj = 0 →
  (∀ H W, IsClosedWord H W → Word.Point.external ∈ W →
    T.shellProj * closedWordIntegral T t (softScales S τ) H 0 W (V i) * T.shellProj = 0) →
  ‖skeletonIntegral T t (softScales S τ) x U 0 w (gapLines T t (softScales S τ) _ X) V *
      T.shellProj‖ *
    (∏ a ∈ Z, softScales S τ a) ≤ τ * C * aspectWeight Z x N * ∏ a ∈ Z, ‖V a‖

/-- The term with the frozen lines vanishes after the integration over the hard photons of the
block. -/
private theorem frozen_zero [CompleteSpace A] (T : LineAlgebra D A) (h₂ : T.IsRegular)
    (t u : Times) (ht₀ : t ∈ orth Photon) (hu : u ∈ unitScales) (Z U : Finset Photon) (hZU :
        Disjoint Z U)
    (i : Photon) (hiZ : i ∈ Z) (V : Photon → A) (x : MomentumSample D) (r₀ : Polarizations D)
    (w0 pre l r post : List Photon) (hw : w0 = pre ++ (l ++ [i] ++ r) ++ post) (X : ℕ →
        Finset Photon)
    (hU : blockPhotons l r ⊆ U) (hcl : IsClosedWord (blockPhotons l r) (blockPoints .external l r))
    (hout : ∀ a ∈ blockPhotons l r, a ∉ pre ∧ a ∉ post)
    (hc : ∀ e, e < pre.length ∨ pre.length + l.length + r.length ≤ e →
      Disjoint (photonsOver (wordPoints w0) e) (blockPhotons l r))
    (hcover : ∀ e < l.length + r.length,
      photonsOver (wordPoints w0) (pre.length + e) ∩ blockPhotons l r =
          photonsOver (blockPoints .external l r) e)
    (hxH : ∀ e < lineCount (wordPoints w0), Disjoint (blockPhotons l r) (X e))
    (hxX : ∀ e < lineCount (wordPoints w0), ∀ e' < lineCount (wordPoints w0), e ≠ e' →
        Disjoint (X e) (X e'))
    (hshell : ∀ J W, IsClosedWord J W → Word.Point.external ∈ W →
        T.shellProj * closedWordIntegral T t u J 0 W (V i) * T.shellProj = 0)
    (hG : IsModerate (blockKernel T t u (V i) X pre.length l r))
    (hF : IsModerate (wordEval (wordPoints w0)
      (frozenLine T t u (wordPoints w0) X (blockPhotons l r) pre.length (pre.length + l.length +
          r.length))
      (vertexOn T U V))) :
    contractPhotons t u U (wordEval (wordPoints w0)
      (frozenLine T t u (wordPoints w0) X (blockPhotons l r) pre.length (pre.length + l.length +
          r.length))
      (vertexOn T U V)) x r₀ * T.shellProj = 0 := by
  let H := blockPhotons l r
  let w := wordPoints w0
  let mid := blockPoints .external l r
  let Y := fun e => X (pre.length + e)
  let M := blockKernel T t u (V i) X pre.length l r
  let L := leftFrame T t u w X (pre.length + l.length + r.length) post (vertexOn T U V)
  let R := rightFrame T t u w X pre (vertexOn T U V)
  let F := wordEval w (frozenLine T t u w X H pre.length (pre.length + l.length +
      r.length)) (vertexOn T U V)
  have hkeep : ∀ p ∈ mid, keep H p = true := by
    intro p hp
    cases p with
    | photon a =>
      have hm : a ∈ wordPhotons (blockPoints .external l r) := mem_wordPhotons.mpr hp
      have ha : a ∈ H := by change a ∈ blockPhotons l r; rwa [← wordPhotons_blockPoints l r]
      simp [keep, ha]
    | external => rfl
    | unit | transfer => simp [mid, blockPoints] at hp
  have hshift (e : ℕ) (he : e < lineCount mid) : pre.length + e < lineCount w := by
    have hw' : w = pre.map Word.Point.photon ++ blockPoints (.photon i) l r ++ wordPoints post :=
        wordPoints_eq_block _ _ _ _ _ _ hw
    change e < lineCount (blockPoints .external l r) at he
    rw [lineCount_blockPoints] at he
    rw [hw']
    simp [lineCount, blockPoints]
    omega
  have hd : Disjoint H (fillNames mid Y) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨e, he, he'⟩ := (mem_fillNames mid Y a).mp hb
    exact Finset.disjoint_left.mp (hxH _ (hshift e he)) ha he'
  have hy (e : ℕ) (he : e < lineCount mid) (e' : ℕ) (he' : e' < lineCount mid) (hne : e ≠ e') :
      Disjoint (Y e) (Y e') := hxX _ (hshift e he) _ (hshift e' he') (by omega)
  have hcenter (z : MomentumSample D) (s : Polarizations D) :
      T.shellProj * contractPhotons t u H M z s * T.shellProj = 0 := by
    have h := centered_shell T h₂ t u ht₀ hu (V i) H mid hcl (external_mem_blockPoints l r) hkeep Y
        hd hy hshell z s
    simp only [sampleMomentum, zero_add] at h
    exact h
  let Vmid : SampleKernel D A := fun z s => T.shellProj * M z s * T.shellProj
  let Fterm : SampleKernel D A := fun z s => F z s * T.shellProj
  have hLeft := left_depends T t u w X (pre.length + l.length + r.length) post U H V
    (fun e he => hc e (Or.inr he)) (fun a ha => (hout a ha).2)
  have hRight := right_depends T t u w X pre U H V (fun e he => hc e (Or.inl he)) (fun a ha =>
      (hout a ha).1)
  have hD : Disjoint (Finset.univ \ H) H := Finset.disjoint_sdiff.symm
  have hEmpty : Disjoint (∅ : Finset Photon) H := by simp
  have hConst : DependsOn (∅ : Finset Photon) (fun (_ : MomentumSample D) (_ :
      Polarizations D) => T.shellProj) := fun _ _ _ _ _ _ => rfl
  have hGoodConst : IsModerate (fun (_ : MomentumSample D) (_ : Polarizations D) => T.shellProj) :=
      isModerate_const fun _ => T.shellProj
  have hGoodMid : IsModerate Vmid := isModerate_mul (isModerate_mul hGoodConst hG) hGoodConst
  have hGoodTerm : IsModerate Fterm := isModerate_mul hF hGoodConst
  have hfactor : Fterm = fun z s => L z s * Vmid z s * R z s :=
    funext fun z => funext fun s => frozen_factor T t u Z U hZU hiZ V w0 pre l r post hU hw X z s
        hcover
  have hcancel : contractPhotons t u H Fterm = 0 := by
    funext z s
    rw [hfactor, contract_wrap ht₀ hu hGoodMid hD hLeft hRight]
    change L z s * contractPhotons t u H (fun z s => T.shellProj * M z s * T.shellProj) z s * R z s
        = 0
    rw [contract_wrap ht₀ hu hG hEmpty hConst hConst, hcenter, mul_zero, zero_mul]
  have hUH : Disjoint (U \ H) H := Finset.disjoint_sdiff.symm
  have hsplit : U = (U \ H) ∪ H := Finset.sdiff_union_of_subset hU |>.symm
  change contractPhotons t u U F x r₀ * T.shellProj = 0
  have hmov := contractPhotons_mul_right (F := F) ht₀ hu hF hConst
      (by simp : Disjoint (∅ : Finset Photon) U) x r₀
  rw [← hmov]
  change contractPhotons t u U Fterm x r₀ = 0
  rw [hsplit, (contractPhotons_union ht₀ hu hGoodTerm hUH x r₀).1, hcancel]
  simp [contractPhotons]

private theorem skelInt_lines (T : LineAlgebra D A) (t u : Times) (x : MomentumSample D) (U :
    Finset Photon) (w : List (Point 4))
    (L L' : ℕ → Momentum D → A) (V : Photon → A) (hL : ∀ e < lineCount w, L e = L' e) :
    skeletonIntegral T t u x U 0 w L V = skeletonIntegral T t u x U 0 w L' V := by
  unfold skeletonIntegral skeletonIntegrand
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact mats_congr_used (fun e he => congrFun (hL e he) _) (fun _ _ => rfl)

private theorem critical_estimate [CompleteSpace A] (T : LineAlgebra D A) (h₂ : T.IsRegular) (hg :
    ∀ B, HasDressedLineBounds T B) :
    HasCriticalBound T := by
  intro t ht₀
  by_cases hComp : CompleteSpace A
  · have := hComp
    obtain ⟨C, N, hC, hb⟩ := lineBounds T hg ht₀
    let M := lineFactor T C
    have hM : matrixConstant T ≤ M := by
      unfold M lineFactor
      have hC' : 0 ≤ C := zero_le_one.trans hC
      apply le_add_of_nonneg_right
      positivity
    obtain ⟨C', hC', hdiff⟩ := contract_difference T t ht₀ M hM (2 * N + 1)
    refine ⟨C', (2 * N + 1) * 9, hC', ?_⟩
    intro S Z B τ hτ x hZB U hUB f hf X hX i hi V w hsk hc hblock hfill hs hshell
    rcases hblock with ⟨pre, l, r, post, hw, hpairs, hpre, hpost, hmiddle⟩
    let n := Z.card + 2 * U.card
    let u := softScales S τ
    let Y (e : ℕ) : Finset Photon := if h : e < n then X ⟨e,h⟩ else ∅
    let H := blockPhotons l r
    let lo := pre.length
    let hi' := pre.length + l.length + r.length
    let F := baseLine T t u w Y
    let F' := frozenLine T t u w Y H lo hi'
    have hZU := hZB.mono_right hUB
    have hiZ := (Finset.mem_inter.mp hi).1
    have hiS := (Finset.mem_inter.mp hi).2
    have hu : u ∈ unitScales := scales_inside hτ
    have hgaps : lineCount w = n := lineCount_wordPoints f
    have hcover := (halfWord_data hZU hf).2
    have hH : H ⊆ U := fun a ha => (Finset.mem_sdiff.mp (mem_blockPhotons_hard hpairs a ha).1).1
    have hHS : Disjoint H S := Finset.disjoint_left.mpr fun a ha hs => (Finset.mem_sdiff.mp
        (mem_blockPhotons_hard hpairs a ha).1).2 hs
    have hX' (e : ℕ) (he : e < lineCount w) : Y e ⊆ B \ U := by
      have he' : e < n := by rwa [hgaps] at he
      simpa only [Y, dite_eq_left he'] using gapFilling_subset hX ⟨e, he'⟩
    have hdis (e : ℕ) (he : e < lineCount w) : Disjoint (wordPhotons w) (Y e) :=
      disjoint_wordPhotons_gap hZB (hX' e he) hf
    have hp (e : ℕ) (he : e < lineCount w) (e' : ℕ) (he' : e' < lineCount w) (hne : e ≠ e') :
        Disjoint (Y e) (Y e') := by
      rw [hgaps] at he he'
      simp only [Y, dite_eq_left he, dite_eq_left he']
      exact (Finset.mem_filter.mp hX).2.1 _ _ (fun h => hne (congrArg Fin.val h))
    have hcl := closed_hard_block hZU hf hw hpairs hpre hiS hmiddle
    have hmidEq (e : ℕ) (he : e < l.length + r.length) :
        photonsOver w (lo + e) ∩ H = photonsOver (blockPoints .external l r) e := by
      have hge : lo ≤ lo + e := by omega
      have hle : lo + e < hi' := by dsimp [hi', lo] at *; omega
      have hs := (cover_inside_block hZU hf hw hpairs (lo+e) hge hle hpre hiS).1
      have hidx : lo + e - pre.length = e := by dsimp [lo]; omega
      rw [hidx] at hs
      exact hs
    have hmid (e : ℕ) (he : lo ≤ e) (he' : e < hi') :
        (photonsOver w e ∩ H).Nonempty ∧ photonsOver w e \ H ⊆ S ∧ e ∉ softGaps w S := by
      obtain ⟨hcover', hsoft⟩ := cover_inside_block hZU hf hw hpairs e he he' hpre hiS
      refine ⟨?_, hsoft, hmiddle e he he'⟩
      rw [hcover']
      apply hcl.2.2.2.2
      rw [lineCount_blockPoints]
      dsimp [lo, hi'] at *
      omega
    have hfrozen (e : ℕ) (he : e < lineCount w) :
        IsModerate (fun z (_ : Polarizations D) => F' z e) :=
      frozen_good T (zero_le_one.trans hC) hb hτ w Y H lo hi' e (hdis e he) (hcover e he)
        (fun hl hr => (hmid e hl hr).1)
    have hF := isModerate_wordEval w F (vertexOn T U V) (fun e he =>
      chosen_good T (zero_le_one.trans hC) hb hτ w Y e (hdis e he) _ Subset.rfl (hcover e he))
    have hF' := isModerate_wordEval w F' (vertexOn T U V) hfrozen
    have hgoodB : IsModerate (blockKernel T t u (V i) Y lo l r) := by
      apply isModerate_wordEval (blockPoints .external l r) _ _
      intro e he
      rw [lineCount_blockPoints] at he
      have hh : lo ≤ lo+e ∧ lo+e < hi' := by dsimp [lo, hi']; omega
      have hw' : w = pre.map Word.Point.photon ++ blockPoints (.photon i) l r ++ wordPoints post :=
          wordPoints_eq_block _ _ _ _ _ _ hw
      have hge : lo + e < lineCount w := by rw [hw']; simp [lineCount, blockPoints, lo]; omega
      simpa only [F', frozenLine, ite_eq_left hh, hmidEq e he] using hfrozen (lo+e) hge
    have hzero : contractPhotons t u U (wordEval w F' (vertexOn T U V)) x 0 * T.shellProj = 0 :=
      frozen_zero T h₂ t u ht₀ hu Z U hZU i hiZ V x 0 (List.ofFn f) pre l r post hw Y hH hcl
        (fun a ha => ⟨(hard_outside hZU hf hw hpairs a ha).1,
            (hard_outside hZU hf hw hpairs a ha).2.1⟩)
        (cover_outside_block hZU hf hw hpairs) hmidEq
        (fun e he => (hdis e he).mono_left (hH.trans
            (by rw [wordPhotons_wordPoints hf]; exact Finset.subset_union_right)))
        hp hshell hgoodB hF'
    have hbudget (z : MomentumSample D) (e : ℕ) (he : e < lineCount w) :=
      frozen_size T hC hb hτ w Y H lo hi' e he (hdis e he) (hcover e he) hHS (hmid e)
        (fun heq => by
          have hp' : pre ≠ [] := fun h => by simp [lo, h] at heq
          rw [show e = pre.length - 1 by dsimp [lo] at heq; omega]
          exact hpre hp') (fun heq => heq ▸ hpost) z
    have hn : wordPhotons w = Z ∪ U := wordPhotons_wordPoints hf
    have hmain := hdiff S Z U x τ hτ hZU f hf V F F' hc.le
      (fun z e he => by simpa only [hn] using hbudget z e he) hF hF' hzero
    have hread : contractPhotons t u U (wordEval w F (vertexOn T U V)) x 0 =
        skeletonIntegral T t u x U 0 w (fun e => dressedLine T t u (Y e)) V :=
      contractPhotons_wordEval T t u x U w (fun e => dressedLine T t u (Y e)) V
    change ‖contractPhotons t u U (wordEval w F (vertexOn T U V)) x 0 * T.shellProj‖ * ∏ a ∈ Z,
        u a ≤ _ at hmain
    rw [hread] at hmain
    have hEq := skelInt_lines T t u x U w (fun e => dressedLine T t u (Y e)) (gapLines T t u _ X) V
        (fun e he => by
      have he' : e < n := by rwa [hgaps] at he
      have he'' : e < Z.card + 2 * U.card := he'
      simp only [gapLines, Y, dite_eq_left he', dite_eq_left he''])
    rwa [hEq] at hmain
  · refine ⟨1, 0, zero_lt_one, ?_⟩
    intro S Z B τ hτ x hZB U hUB f hf X hX i hi V w hsk hc hblock hfill hs hshell
    rw [skeletonIntegral, integral_of_not_completeSpace hComp, zero_mul, norm_zero, zero_mul]
    have hx : 0 ≤ aspectWeight Z x 0 := by simp [aspectWeight]
    have hτ' := hτ.1.le
    positivity

/-- The number of terms in the expansion of a half. -/
private def termCount (Z B : Finset Photon) : ℕ :=
  ∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U with IsSkeleton (wordPoints (List.ofFn f)),
    (gapFillings (Z.card + 2 * U.card) (B \ U)).card

/-- A bound for the number of terms of every half. -/
private def uniformTermCount : ℕ := 16 * (4 ^ 8 * 16 ^ 8)

private theorem termCount_le {Z B : Finset Photon} (hZB : Disjoint Z B) :
    termCount Z B ≤ uniformTermCount := by
  have hcard : ∀ U ⊆ B, Z.card + 2 * U.card ≤ 8 := by
    intro U hU
    have h := card_photons_le (Z ∪ U)
    rw [Finset.card_union_of_disjoint (hZB.mono_right hU)] at h
    omega
  have hpowB : B.powerset.card ≤ 16 := by
    rw [Finset.card_powerset, show (16 : ℕ) = 2 ^ 4 by decide]
    exact Nat.pow_le_pow_right (by decide) (card_photons_le B)
  have hf (U : Finset Photon) (hU : U ⊆ B) : (halfWords Z U).card ≤ 4 ^ 8 := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (hcard U hU)
  have hX (U : Finset Photon) (hU : U ⊆ B) : (gapFillings (Z.card +
      2 * U.card) (B \ U)).card ≤ 16 ^ 8 := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) (hcard U hU)
  unfold termCount uniformTermCount
  calc
    _ ≤ ∑ U ∈ B.powerset, 4 ^ 8 * 16 ^ 8 := by
      apply Finset.sum_le_sum
      intro U hU
      have hsub := Finset.mem_powerset.mp hU
      let F := (halfWords Z U).filter fun f => IsSkeleton (wordPoints (List.ofFn f))
      change ∑ _ ∈ F, (gapFillings (Z.card + 2 * U.card) (B \ U)).card ≤ _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul ((Finset.card_filter_le _ _).trans (hf U hsub)) (hX U hsub)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hpowB

/-- A bound for every term gives a bound for the sum of the terms. -/
private theorem sum_term_bounds [CompleteSpace A] (T : LineAlgebra D A) (hE : IsRegular T) {t u :
    Times} (ht₀ : t ∈ orth Photon)
    (hu : u ∈ unitScales) (x : MomentumSample D) (Z B : Finset Photon) (hZ : Z.Nonempty) (hZB :
        Disjoint Z B)
    (V : Photon → A) (bound : ℝ) (hb : 0 ≤ bound)
    (h : ∀ U ⊆ B, ∀ f ∈ halfWords Z U, ∀ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
      IsSkeleton (wordPoints (List.ofFn f)) →
      ‖skeletonIntegral T t u x U 0 (wordPoints (List.ofFn f)) (gapLines T t u _ X) V *
          T.shellProj‖ *
        (∏ a ∈ Z, u a) ≤ bound) :
    ‖halfSeries T t u x Z B V * T.shellProj‖ * (∏ a ∈ Z, u a) ≤ uniformTermCount * bound := by
  let p : ℝ := ∏ a ∈ Z, u a
  have hp : 0 ≤ p := Finset.prod_nonneg fun a _ => (mem_orth.mp hu.2 a).le
  let F (U : Finset Photon) (f : Fin (Z.card + 2 * U.card) → Photon) (X : Fin (Z.card +
      2 * U.card) → Finset Photon) :=
    skeletonIntegral T t u x U 0 (wordPoints (List.ofFn f)) (gapLines T t u _ X) V * T.shellProj
  rw [(halfSeries_eq_sum_skeletonIntegral _ hE) t ht₀ u hu x Z B hZ hZB V]
  simp only [Finset.sum_mul]
  change ‖∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U with IsSkeleton (wordPoints (List.ofFn f)),
    ∑ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), F U f X‖ * p ≤ _
  have hn : ‖∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U with IsSkeleton (wordPoints (List.ofFn f)),
    ∑ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), F U f X‖ ≤
      ∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U with IsSkeleton (wordPoints (List.ofFn f)),
        ∑ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), ‖F U f X‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => norm_sum_le _ _)
  refine (mul_le_mul_of_nonneg_right hn hp).trans ?_
  simp only [Finset.sum_mul]
  calc
    _ ≤ ∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U with IsSkeleton (wordPoints (List.ofFn f)),
        ∑ _ ∈ gapFillings (Z.card + 2 * U.card) (B \ U), bound := by
      refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun X hX
          => ?_
      exact h U (Finset.mem_powerset.mp hU) f (Finset.mem_filter.mp hf).1 X hX
          (Finset.mem_filter.mp hf).2
    _ = termCount Z B * bound := by
      simp only [termCount, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
          Finset.sum_mul, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => by norm_cast
    _ ≤ uniformTermCount * bound :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast termCount_le hZB) hb

private theorem weight_mono (Z : Finset Photon) (x : MomentumSample D) {n m : ℕ} (h : n ≤ m) :
    aspectWeight Z x n ≤ aspectWeight Z x m := pow_le_pow_right₀ (one_le_aspectProd x Z) h

/-- The transverse bound follows from the bound of the terms with the largest number of soft gaps.
-/
private theorem transBound_of_critical [CompleteSpace A] {R : GammaRep D A} {j : Fin D}
    (hE : IsRegular (R.dualLines j))
    (hshell : IsOnShellAt R j) (hGest : ∀ B, HasDressedLineBounds (R.dualLines j) B)
    (hcritical : HasCriticalBound (R.dualLines j)) : HasTransverseBound R j := by
  intro t ht₀
  let T := R.dualLines j
  obtain ⟨M, p, hM, hline⟩ := lineBounds T hGest ht₀
  obtain ⟨C₁, n₁, hC₁, heasy⟩ := easy_terms T t ht₀ hM hline
  obtain ⟨C₂, n₂, hC₂, hhard⟩ := hcritical t ht₀
  obtain ⟨C₃, hC₃, hV⟩ := transverse_bound R
  let C := C₁ * ‖T.shellProj‖ + C₂
  let N := max n₁ n₂
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hC₁.le (norm_nonneg _)) hC₂
  have huCount : 0 < uniformTermCount := by decide
  have hcount : 0 < (uniformTermCount : ℝ) := by exact_mod_cast huCount
  refine ⟨uniformTermCount * C * C₃, N + 1, mul_pos (mul_pos hcount hC) hC₃, ?_⟩
  intro S τ hτ x Z B hZB i hi μ v
  dsimp only
  let u := softScales S τ
  let V := Function.update v i (transverseVertex R j μ (scaledMomentum 1 (x i)))
  have hiZ := (Finset.mem_inter.mp hi).1
  have hhu : u ∈ unitScales := scales_inside hτ
  have hx : 0 ≤ aspectWeight Z x N := pow_nonneg (zero_le_one.trans (one_le_aspectProd x Z)) _
  have hVP : 0 ≤ ∏ a ∈ Z, ‖V a‖ := Finset.prod_nonneg fun a _ => norm_nonneg _
  have hshellV := (hshell t ht₀ u hhu).2 μ (scaledMomentum 1 (x i))
  have hshelli : T.shellProj * V i * T.shellProj = 0 := by simpa only [V,
      Function.update_self] using hshellV.1
  have hshellB (H : Finset Photon) (W : List (Point 4)) (hW : IsClosedWord H W) (hp :
      Word.Point.external ∈ W) :
      T.shellProj * closedWordIntegral T t u H 0 W (V i) * T.shellProj = 0 := by
    simpa only [V, Function.update_self] using hshellV.2 H W hW hp
  have hcommon {c : ℝ} {n : ℕ} (hc : c ≤ C) (hn : n ≤ N) :
      τ * c * aspectWeight Z x n * (∏ a ∈ Z, ‖V a‖) ≤ τ * C * aspectWeight Z x N * ∏ a ∈ Z, ‖V a‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hc hτ.1.le) (weight_mono Z x hn)
        (pow_nonneg (zero_le_one.trans (one_le_aspectProd x Z)) _) (mul_nonneg hτ.1.le hC.le)) hVP
  have hsingle : ∀ U ⊆ B, ∀ f ∈ halfWords Z U,
      ∀ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), IsSkeleton (wordPoints (List.ofFn f)) →
      ‖skeletonIntegral T t u x U 0 (wordPoints (List.ofFn f)) (gapLines T t u _ X) V *
          T.shellProj‖ *
        (∏ a ∈ Z, u a) ≤ τ * C * aspectWeight Z x N * ∏ a ∈ Z, ‖V a‖ := by
    intro U hUB f hf X hX hsk
    let w := wordPoints (List.ofFn f)
    let Y := skeletonIntegral T t u x U 0 w (gapLines T t u _ X) V
    have hZE := hZB.mono_right hUB
    have hle := (card_softGaps_le S).2 Z U hZE f hf hsk
    by_cases hcase : (softGaps w S).card < (Z ∩ S).card + 2 * (U ∩ S).card ∨
        ∃ e : Fin (Z.card + 2 * U.card), e.val ∉ softGaps w S ∧ (X e ∩ S).Nonempty
    · have he := heasy S Z B τ hτ x hZB U hUB f hf X hX V hsk hcase
      have huz : 0 ≤ ∏ a ∈ Z, u a := Finset.prod_nonneg fun a _ => (softScales_pos hτ.1 a).le
      calc
        _ ≤ (‖Y‖ * (∏ a ∈ Z, u a)) * ‖T.shellProj‖ := by
          simpa only [Y, mul_right_comm] using mul_le_mul_of_nonneg_right (norm_mul_le Y
              T.shellProj) huz
        _ ≤ (τ * C₁ * aspectWeight Z x n₁ * ∏ a ∈ Z, ‖V a‖) * ‖T.shellProj‖ :=
          mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ = τ * (C₁ * ‖T.shellProj‖) * aspectWeight Z x n₁ * ∏ a ∈ Z, ‖V a‖ := by ring
        _ ≤ _ := hcommon (le_add_of_nonneg_right hC₂.le) (le_max_left _ _)
    · have heq : (softGaps w S).card = (Z ∩ S).card + 2 * (U ∩ S).card := by
        exact le_antisymm hle (Nat.le_of_not_gt (fun h => hcase (Or.inl h)))
      have hblock : CriticalBlock S U (List.ofFn f) i := by
        rcases card_softGaps_eq_cases S Z U hZE f hf i hi hsk with hs | hb
        · exact (hcase (Or.inl hs)).elim
        · exact hb
      have hfill (e : Fin (Z.card + 2 * U.card)) (he : e.val ∉ softGaps w S) : Disjoint (X e) S :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp
          fun h => hcase (Or.inr ⟨e, he, h⟩))
      exact (hhard S Z B τ hτ x hZB U hUB f hf X hX i hi V hsk heq hblock hfill hshelli
          hshellB).trans
        (hcommon (le_add_of_nonneg_left (mul_nonneg hC₁.le (norm_nonneg _))) (le_max_right _ _))
  obtain hsum := sum_term_bounds T hE ht₀ hhu x Z B ⟨i, hiZ⟩ hZB V
    (τ * C * aspectWeight Z x N * ∏ a ∈ Z, ‖V a‖) (mul_nonneg (mul_nonneg (mul_nonneg hτ.1.le
        hC.le) hx) hVP) hsingle
  have hVi : ‖V i‖ ≤ C₃ * aspectProd x Z := by
    rw [show V i = transverseVertex R j μ (scaledMomentum 1 (x i)) by simp [V]]
    exact (hV j μ (x i)).trans (mul_le_mul_of_nonneg_left
      (by
        simpa only [aspectProd, Finset.prod_singleton] using
          aspectProd_mono x (Finset.singleton_subset_iff.mpr hiZ)) hC₃.le)
  have hVprod : (∏ a ∈ Z, ‖V a‖) = ‖V i‖ * ∏ a ∈ Z.erase i, ‖v a‖ := by
    refine (Finset.mul_prod_erase Z (fun a => ‖V a‖) hiZ).symm.trans ?_
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    simp [V, (Finset.mem_erase.mp ha).1]
  refine hsum.trans ?_
  calc
    _ = uniformTermCount * (τ * C * aspectWeight Z x N * (‖V i‖ * ∏ a ∈ Z.erase i, ‖v a‖)) :=
        by rw [hVprod]
    _ ≤ uniformTermCount * (τ * C * aspectWeight Z x N * ((C₃ * aspectProd x Z) * ∏ a ∈ Z.erase i,
        ‖v a‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hVi (Finset.prod_nonneg fun a _ => norm_nonneg _))
        (mul_nonneg (mul_nonneg hτ.1.le hC.le) hx)) hcount.le
    _ = _ := by
      have hpoly : aspectWeight Z x (N + 1) = aspectWeight Z x N * aspectProd x Z := pow_succ _ _
      rw [hpoly]
      ring

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

section

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- **The transverse vertex** of a soft crossing photon gives one more factor of its scale. -/
theorem GammaRep.hasTransverseBound (hD : Even D) (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (hs : R.IsOnShellAt j) (hg : ∀ B, (R.dualLines j).HasDressedLineBounds B) :
    R.HasTransverseBound j := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have h₂ := (R.isRegular_lines hD).2 j hj
  exact transBound_of_critical h₂ hs hg
    (critical_estimate (R.dualLines j) h₂ hg)

end

end

end

end QED.FourLoop.GroupV.SoftLimit
