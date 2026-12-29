/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Family
public import QED.DimReg.GaussCert.FastLabel
import QED.DimReg.ThreeLoopVal8MellinCoords
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A bound of the limit of a label with one numerator

* `abs_le_shell`: **the bound of a certificate on the mass shell holds for all `t ≥ 0`**, up to the
  factor `max 1 |1 - t|`. The external square is `-(1 - t)`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk
open QED.DimReg.LineBound
open scoped ENNReal

namespace QED.FourLoop.Ends

noncomputable section

/-- The powers read in the order of the fast certificate. -/
private def fastPower (c : FastLab NumOne) (i : ℕ) : ℕ := dgt c.key (c.on.getD i 0) - 6

/-- The fast check identifies the positive powers and the single negative digit. -/
private theorem fastIsLab {P : Prob} {K k R : ℕ} {c : FastLab NumOne}
    {e : Lab} {b : Fin ((P.sec k).N + (P.sec k).M)} (hK : (P.sec k).K = K)
    (hline : c.num.lineOk P K k = true) (hbs : c.bs = [(b : ℕ)])
    (hlab : labOk (P.sec k) P.L R c.key e = true) :
    ∃ f : Fin c.on.length ↪ Fin (P.sec k).N, (∀ i, (f i : ℕ) = c.on[i.val]) ∧
      IsLab P k f (fun i => fastPower c i) (some b) (idx _ c.key) := by
  simp only [NumLab.lineOk, FastLab.num, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at hline
  obtain ⟨-, hinc, hon, hoff⟩ := hline
  have hget (i : Fin c.on.length) := hon _ (List.getElem_mem i.isLt)
  let f : Fin c.on.length ↪ Fin (P.sec k).N :=
    ⟨fun i => ⟨c.on[i], Nat.le_of_ble_eq_true (hget i).1⟩, fun i j hij =>
      Fin.ext ((incr_sound hinc).getElem_inj_iff.1 (congrArg Fin.val hij))⟩
  have hdigit (i : Fin c.on.length) : 7 ≤ dgt c.key (f i) :=
    Nat.le_of_ble_eq_true (hget i).2.1
  have hpower (i : Fin c.on.length) : fastPower c i = dgt c.key (f i) - 6 := by
    rw [fastPower, List.getD_eq_getElem _ _ i.isLt]
    rfl
  have hcount (i : Fin c.on.length) : cntL ((P.sec k).lines (f i)).val c.bs = 0 :=
    Nat.eq_of_beq_eq_true (hget i).2.2.2
  have hdisjoint (i : Fin c.on.length) : (P.sec k).lines (f i) ≠ b := by
    intro hi
    have hc := hcount i
    rw [hi, hbs] at hc
    simp [cntL] at hc
  have hzero (j : Fin ((P.sec k).N + (P.sec k).M))
      (hj : ∀ i, (P.sec k).lines (f i) ≠ j) : dgt c.key j + cntL j c.bs = 6 := by
    have hjK : (j : ℕ) < K := hK ▸ j.isLt
    rcases hoff j hjK with hmem | hz
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (RegCert.any_beq hmem)
      exact (hj ⟨i, hi⟩ (Fin.ext heq)).elim
    · exact Nat.eq_of_beq_eq_true hz
  have hb : dgt c.key b = 5 := by
    have h := hzero b hdisjoint
    simpa [hbs, cntL] using h
  refine ⟨f, fun _ => rfl, ⟨fun i => ?_, fun i => ?_, ?_, fun j hj hne => ?_⟩⟩
  · rw [hpower]; have := hdigit i; omega
  · change (dgt c.key (f i) : ℤ) - 6 = (fastPower c i : ℤ)
    rw [hpower]; have := hdigit i; omega
  · intro j hj
    obtain rfl := Option.some.inj hj
    refine ⟨by simp [idx, hb], fun i hi => ?_⟩
    have h := (checked_line hlab i).1
    have heq : (i : ℕ) = (b : ℕ) := congrArg Fin.val hi
    rw [heq, hb] at h
    omega
  · have hjb : (j : ℕ) ≠ (b : ℕ) := fun h => hne (congrArg some (Fin.ext h.symm))
    have hd : dgt c.key j = 6 := by simpa [hbs, cntL, Ne.symm hjb] using hzero j hj
    simp [idx, hd]

/-- The negative power identifies the numerator in any integral expression for the label. -/
private theorem numerator_of_negative {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))} {n : _ → ℤ}
    (h : IsLab P k f p b n) {j : Fin ((P.sec k).N + (P.sec k).M)} (hj : n j = -1) :
    b = some j := by
  by_contra hn
  have ho := h.off j (fun i hi => ?_) hn
  · omega
  · have hp := h.one_le i
    have he := h.line i
    rw [hi, hj] at he
    omega

/-- The positive powers determine the range of the line embedding. -/
private theorem line_range_iff {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))} {n : _ → ℤ}
    (h : IsLab P k f p b n) (j : Fin (P.sec k).N) :
    j ∈ Set.range f ↔ 0 < n ((P.sec k).lines j) := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [h.line]
    exact_mod_cast (h.one_le i)
  · intro hp
    by_contra hout
    have hb : b ≠ some ((P.sec k).lines j) := fun hb => by
      have hn := (h.num _ hb).1
      omega
    have hz := h.off ((P.sec k).lines j)
      (fun i hi => hout ⟨i, (P.sec k).lines.injective hi⟩) hb
    omega

/-- Relabeling the positive powers is a volume-preserving permutation of the coordinates. -/
private theorem integral_reindex {P : Prob} {k m m' : ℕ}
    {f : Fin m ↪ Fin (P.sec k).N} {g : Fin m' ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {p' : Fin m' → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))}
    {n : _ → ℤ} (hf : IsLab P k f p b n) (hg : IsLab P k g p' b n) (d z : ℝ) :
    (∫ x in orth (Fin m), labDens P k f p b d z x) =
      ∫ x in orth (Fin m'), labDens P k g p' b d z x := by
  have hrange : Set.range g = Set.range f := Set.ext fun j =>
    (line_range_iff hg j).trans (line_range_iff hf j).symm
  let σ : Fin m' ≃ Fin m := (Equiv.ofInjective g g.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective f f.injective).symm)
  have hσ (i : Fin m') : f (σ i) = g i := by
    exact congrArg Subtype.val ((Equiv.ofInjective f f.injective).apply_symm_apply _)
  have hp (i : Fin m') : p (σ i) = p' i := by
    have he := hf.line (σ i)
    rw [hσ, hg.line] at he
    exact_mod_cast he.symm
  have hemb : g.trans (P.sec k).lines = σ.toEmbedding.trans (f.trans (P.sec k).lines) := by
    apply Function.Embedding.ext
    intro i
    exact congrArg (P.sec k).lines (hσ i).symm
  let E := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)
  have hpre : E ⁻¹' orth (Fin m) = orth (Fin m') := by
    ext x
    change x ∘ σ.symm ∈ orth (Fin m) ↔ x ∈ orth (Fin m')
    simp only [mem_orth, Function.comp_apply]
    exact ⟨fun hx i => by simpa using hx (σ i), fun hx i => hx (σ.symm i)⟩
  have hE : MeasurePreserving E volume volume :=
    volume_preserving_arrowCongr' σ (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hchange := hE.setIntegral_preimage_emb E.measurableEmbedding
    (labDens P k f p b d z) (orth (Fin m))
  rw [← hchange, hpre]
  apply setIntegral_congr_fun measurableSet_orth
  intro x _
  change labDens P k f p b d z (x ∘ σ.symm) = labDens P k g p' b d z x
  have hext : ext P k f (x ∘ σ.symm) = ext P k g x := by
    unfold ext
    rw [hemb, mellinZeroExtend_reindex]
  rw [labDens, labDens, hext]
  congr 1
  rw [← σ.prod_comp (fun i => (x ∘ σ.symm) i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hp]

/-- A nonnegative endpoint has a nontrivial limit filter. -/
private theorem limit_eq_integral {P : Prob} {K k m κ : ℕ} {F : ℝ → ℝ} {t : ℝ}
    {f : Fin m ↪ Fin (P.sec k).N} {p : Fin m → ℕ}
    {b : Option (Fin ((P.sec k).N + (P.sec k).M))} (ht : 0 ≤ t) (hF : IsLim P K κ F t)
    (h : IsLim P K κ (fun u => ∫ x in orth (Fin m), labDens P k f p b 4 (1 - u) x) t) :
    F t = ∫ x in orth (Fin m), labDens P k f p b 4 (1 - t) x := by
  have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot :=
    nhdsWithin_neBot_of_mem (sub_le_self _ ht : 1 - t ∈ Set.Iic (1 : ℝ))
  exact Complex.ofReal_injective (tendsto_nhds_unique hF h)

/-- The density used in the fast certificate, with the mass-shell decay. -/
private def fastDensity (P : Prob) (k : ℕ) (c : FastLab NumOne) (D : ℝ) :
    (Fin c.on.length → ℝ) → ℝ :=
  GaussCert.dens P.L c.on.length (c.num.V P k) (c.num.bk P k) (fun i => 2 * fastPower c i) 1 D 1

/-- At dimension four one of the two endpoint densities dominates, according to the determinant. -/
private theorem fastDensity_le_add {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {D₁ D₂ : ℝ} (h₁ : D₁ ≤ 2) (h₂ : 2 ≤ D₂) {x : Fin c.on.length → ℝ}
    (hx : ∀ i, 0 < x i) (hdet : 0 < (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det) :
    fastDensity P k c 2 x ≤ fastDensity P k c D₁ x + fastDensity P k c D₂ x := by
  let U := (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det
  have hmono {a b : ℝ} (h : U ^ (-a) ≤ U ^ (-b)) :
      fastDensity P k c a x ≤ fastDensity P k c b x := by
    unfold fastDensity GaussCert.dens
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _)) (Real.exp_pos _).le
  have hnonneg (D : ℝ) : 0 ≤ fastDensity P k c D x := dens_nonneg hx hdet _ _ _ _
  by_cases hU : 1 ≤ U
  · exact (hmono (Real.rpow_le_rpow_of_exponent_le hU (neg_le_neg h₁))).trans
      (le_add_of_nonneg_right (hnonneg _))
  · exact (hmono (Real.rpow_le_rpow_of_exponent_ge hdet (le_of_not_ge hU) (neg_le_neg h₂))).trans
      (le_add_of_nonneg_left (hnonneg _))

/-- The fast regional bounds control the integral of the envelope at dimension four. -/
private theorem fastIntegral_le {P : Prob} {k q Dd a : ℕ} {c : FastLab NumOne}
    {T : NumOne → List NumTerm} (hgeo : c.geo P k = true) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd)
    (hsum : c.sum q Dd 1 T = some a) {G : (Fin c.on.length → ℝ) → ℝ} (hGm : Measurable G)
    (hG : ∀ r ∈ c.rs, ∀ x, (∀ i, 0 < x i) → |G x| ≤ lval (extY c.on.length x)
      (loopBlock (GaussCert.lineQ P.L c.on.length (c.num.V P k) x)).det (T r.o)) :
    (∫⁻ x in orth (Fin c.on.length), ENNReal.ofReal (|G x| * fastDensity P k c 2 x)) ≤
      ENNReal.ofReal (2 * ofUnit a) := by
  let D₁ : ℝ := ((2 * Dd - q : ℕ) : ℝ) / Dd
  let D₂ : ℝ := ((2 * Dd + q : ℕ) : ℝ) / Dd
  let J (D : ℝ) (x : Fin c.on.length → ℝ) := ENNReal.ofReal (|G x| * fastDensity P k c D x)
  have hlow : (∫⁻ x in orth (Fin c.on.length), J D₁ x) ≤ ENNReal.ofReal (ofUnit a) := by
    simpa only [J, D₁, fastDensity, fastPower, Real.one_rpow, mul_one] using
      c.lintegral_le hgeo one_pos hDd hsum le_rfl (by omega) hG (t := 1) le_rfl
  have hhigh : (∫⁻ x in orth (Fin c.on.length), J D₂ x) ≤ ENNReal.ofReal (ofUnit a) := by
    simpa only [J, D₂, fastDensity, fastPower, Real.one_rpow, mul_one] using
      c.lintegral_le hgeo one_pos hDd hsum (by omega) le_rfl hG (t := 1) le_rfl
  have hDd' : (0 : ℝ) < Dd := by exact_mod_cast hDd
  have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h₁ : D₁ ≤ 2 := (div_le_iff₀ hDd').2 (by rw [Nat.cast_sub hq]; push_cast; linarith)
  have h₂ : 2 ≤ D₂ := (le_div_iff₀ hDd').2 (by push_cast; linarith)
  have hJ : Measurable (J D₁) := (hGm.abs.mul (measurable_dens _ _ _ _)).ennreal_ofReal
  calc
    (∫⁻ x in orth (Fin c.on.length), J 2 x) ≤
        ∫⁻ x in orth (Fin c.on.length), J D₁ x + J D₂ x := by
      apply setLIntegral_mono' measurableSet_orth
      intro x hx
      have hx' := mem_orth.mp hx
      have hdet := det_pos_of_base (exists_base_of_geoF hgeo) hx'
      have hbound := fastDensity_le_add h₁ h₂ hx' hdet
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))).trans ?_
      change ENNReal.ofReal (|G x| * (fastDensity P k c D₁ x + fastDensity P k c D₂ x)) ≤ _
      have hnonneg (D : ℝ) : 0 ≤ |G x| * fastDensity P k c D x :=
        mul_nonneg (abs_nonneg _) (dens_nonneg hx' hdet _ _ _ _)
      rw [mul_add, ENNReal.ofReal_add (hnonneg D₁) (hnonneg D₂)]
    _ ≤ ENNReal.ofReal (2 * ofUnit a) := by
      rw [lintegral_add_left hJ, two_mul, ENNReal.ofReal_add (ofUnit_nonneg _) (ofUnit_nonneg _)]
      exact add_le_add hlow hhigh

/-- The integer comparison bounds the rounded sum after dividing out the rounding unit. -/
private theorem fastSum_le {P : Prob} {K k q Dd : ℕ} {c : FastLab NumOne}
    {T : NumOne → List NumTerm} (hDd : 0 < Dd) (h : c.ok P K k q Dd 1 2 T = true) :
    ∃ a, c.sum q Dd 1 T = some a ∧ ofUnit a ≤ (c.B : ℝ) * (facProd c.lab : ℝ) := by
  simp only [FastLab.ok, Bool.and_eq_true] at h
  obtain ⟨-, -, h⟩ := h
  split at h
  · next a ha =>
    have hsmall : Dd ^ 2 * (2 * a) ≤ Dd ^ 2 * (c.B * unit * (facProd c.lab * 2)) :=
      (Nat.mul_le_mul_right (2 * a) (by omega)).trans (Nat.le_of_ble_eq_true h)
    have hcancel := Nat.le_of_mul_le_mul_left hsmall (pow_pos hDd 2)
    have ha' : a ≤ c.B * unit * facProd c.lab := by
      rw [show c.B * unit * (facProd c.lab * 2) = 2 * (c.B * unit * facProd c.lab) by ring]
        at hcancel
      omega
    refine ⟨a, ha, (ofUnit_mono ha').trans_eq ?_⟩
    rw [ofUnit, Nat.cast_mul, Nat.cast_mul]
    field_simp [unit_pos.ne']
  · simp at h

/-- Twice the absolute contribution of the pairing and of the two centre values. -/
private def numeratorEnvelope {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (b : Var) : ℝ :=
  4 * |loopPair Q (toVec L b.u) (toVec L b.v)| +
    2 * |centerVal Q (toVec L b.u) * centerVal Q (toVec L b.v)|

/-- The numerator majorant is measurable in the line parameters. -/
private theorem measurable_numeratorEnvelope {L m : ℕ} (V : List (List ℤ)) (b : Var) :
    Measurable fun x => numeratorEnvelope (lineSum L m V x) b := by
  have hp := measurable_loopPair_lineSum (m := m) (V := V) (toVec L b.u) (toVec L b.v)
  have hu := measurable_centerVal_lineSum (m := m) (V := V) (toVec L b.u)
  have hv := measurable_centerVal_lineSum (m := m) (V := V) (toVec L b.v)
  exact (hp.abs.const_mul 4).add ((hu.mul hv).abs.const_mul 2)

/-- The three separate numerator checks bound the majorant on each region. -/
private theorem numeratorEnvelope_le {L m : ℕ} {V : List (List ℤ)} {x : Fin m → ℝ}
    {b : Var} {o : NumOne} (hx : ∀ i, 0 < x i)
    (hdet : 0 < (loopBlock (GaussCert.lineQ L m V x)).det) (h : o.ok L m V b.u b.v = true) :
    |numeratorEnvelope (GaussCert.lineQ L m V x) b| ≤
      lval (extY m x) (loopBlock (GaussCert.lineQ L m V x)).det (oneT L m V b 0 o) := by
  simp only [NumOne.ok, Bool.and_eq_true] at h
  have hp := PAlt.abs_le hx (extY_val x) (extY_pos hx) hdet h.1
  have hu := CAlt.abs_le hx (extY_val x) (extY_pos hx) hdet h.2.1
  have hv := CAlt.abs_le hx (extY_val x) (extY_pos hx) hdet h.2.2
  have hc := abs_mul_le_lval hu hv
  rw [abs_of_nonneg (by unfold numeratorEnvelope; positivity), oneT, NumOne.main,
    ← List.singleton_append, lval_append, lval_append, lval_scale, lval_scale, lval_const]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
    (mul_le_mul_of_nonneg_left hc (by norm_num))).trans (le_add_of_nonneg_left (by positivity))

/-- Multiplying the centre term by `z` scales the numerator bound by at most `max 1 |z|`. -/
private theorem affine_abs_le (A C z : ℝ) :
    |2 * A - z * C| ≤ max 1 |z| * ((4 * |A| + 2 * |C|) / 2) := by
  have h := abs_add_le (2 * A) (-(z * C))
  rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_two] at h
  calc
    _ ≤ 2 * |A| + |z| * |C| := h
    _ ≤ max 1 |z| * (2 * |A|) + max 1 |z| * |C| := add_le_add
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = _ := by ring

/-- Both densities use the same quadratic form in the coordinates of the fast certificate. -/
private theorem lineQ_eq_fast {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {f : Fin c.on.length ↪ Fin (P.sec k).N} (hf : ∀ i, (f i : ℕ) = c.on[i.val])
    (x : Fin c.on.length → ℝ) :
    lineQ (P.vecs k ∘ f) x = lineSum P.L c.on.length (c.num.V P k) x := by
  have hvec (i : Fin c.on.length) : (P.vecs k ∘ f) i = lineVec P.L _ (c.num.V P k) i := by
    funext j
    have hi : (i : ℕ) < (c.num.V P k).length := by simp [NumLab.V, FastLab.num]
    rw [lineVec, List.getD_eq_getElem _ _ hi]
    simp only [NumLab.V, FastLab.num, List.getElem_map, Function.comp_apply, Prob.vecs, Var.vec, hf]
  simp only [lineQ, lineSum, hvec]

/-- The fast certificate collects the factorial normalization into one product. -/
private theorem fastFactorials (c : FastLab NumOne) :
    (∏ i : Fin c.on.length, ((fastPower c i - 1).factorial : ℝ)) = (facProd c.lab : ℝ) := by
  have heq (i : Fin c.on.length) : (fastPower c i - 1).factorial =
      (dgt c.key c.on[i.val] - 7).factorial := by
    rw [fastPower, List.getD_eq_getElem _ _ i.isLt, Nat.sub_sub]
  simp only [heq, ← Nat.cast_prod, facProd, FastLab.lab]
  exact congrArg (fun n : ℕ => (n : ℝ))
    (Fin.prod_univ_fun_getElem c.on (fun i => (dgt c.key i - 7).factorial))

/-- The factorial normalization is positive even for an empty list of lines. -/
private theorem fastFactorials_pos (c : FastLab NumOne) : (0 : ℝ) < facProd c.lab := by
  rw [← fastFactorials]
  exact prod_pos fun _ _ => by positivity

/-- In the absence of parameter-dependent masses the fast density is the shell weight. -/
private theorem shell_weight_eq {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {f : Fin c.on.length ↪ Fin (P.sec k).N} (hf : ∀ i, (f i : ℕ) = c.on[i.val])
    (hp : ∀ i : Fin c.on.length, 1 ≤ fastPower c i)
    (hb : ∀ i, ((P.sec k).var (f i)).b = 0) (x : Fin c.on.length → ℝ) :
    wgt (P.vecs k ∘ f) (fun i => fastPower c i) x *
        Real.exp (-(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x))) =
      fastDensity P k c 2 x / (facProd c.lab : ℝ) := by
  let u := P.vecs k ∘ f
  have hmass : lineQ u x (Fin.last P.L) (Fin.last P.L) = mass u x := by
    simp only [lineQ, mass, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      pow_two]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hshell : shellExp (lineSum P.L c.on.length (c.num.V P k) x) =
      mass u x - schur (lineQ u x) := by
    rw [← lineQ_eq_fast hf x, shellExp, hmass]
  have hbk (i : Fin c.on.length) : (c.num.bk P k).getD i 0 ≠ 0 := by
    have hi : (i : ℕ) < (c.num.bk P k).length := by simp [NumLab.bk, FastLab.num]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [NumLab.bk, FastLab.num, List.getElem_map, ← hf i]
    by_cases he : ((P.sec k).var (f i)).u.getD P.L 0 = 0 <;>
      simp [Var.bk, isZ_eq, he, hb i, -List.getD_eq_getElem?_getD]
  have hsum : (∑ i ∈ (elec c.on.length (c.num.bk P k))ᶜ,
      (if (c.num.bk P k).getD i 0 = 0 then (1 : ℝ) else 0) * x i) = 0 :=
    sum_eq_zero fun i _ => by rw [ite_eq_right (hbk i), zero_mul]
  have hpow (i : Fin c.on.length) :
      x i ^ (((2 * fastPower c i : ℕ) : ℝ) / 2 - 1) = x i ^ (fastPower c i - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (hp i)]
    congr 1
    push_cast
    ring
  rw [fastDensity, GaussCert.dens, ← lineSum, hsum, one_mul, zero_add, hshell,
    ← lineQ_eq_fast hf x]
  simp only [hpow, wgt, prod_mul_distrib]
  rw [prod_inv_distrib, fastFactorials]
  ring

/-- Schur decay and the affine numerator compare the off-shell density to the shell majorant. -/
private theorem abs_labDens_le {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {f : Fin c.on.length ↪ Fin (P.sec k).N} {b : Fin ((P.sec k).N + (P.sec k).M)}
    (hf : ∀ i, (f i : ℕ) = c.on[i.val]) (hp : ∀ i : Fin c.on.length, 1 ≤ fastPower c i)
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2)
    (ha : ((P.sec k).var b).a = 0) (hb : ((P.sec k).var b).b = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin c.on.length → ℝ} (hx : ∀ i, 0 < x i)
    (hdet : 0 < (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det) :
    |labDens P k f (fun i => fastPower c i) (some b) 4 (1 - t) x| ≤
      (max 1 |1 - t| / (2 * (facProd c.lab : ℝ))) *
        (|numeratorEnvelope (lineSum P.L c.on.length (c.num.V P k) x) ((P.sec k).var b)| *
          fastDensity P k c 2 x) := by
  let u := P.vecs k ∘ f
  let Q := lineQ u x
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  let A := loopPair Q v w
  let C := centerVal Q v * centerVal Q w
  let S := mass u x - schur Q
  let W := wgt u (fun i => fastPower c i) x * Real.exp (-S)
  have hQ : Q = lineSum P.L c.on.length (c.num.V P k) x := lineQ_eq_fast hf x
  have hW : W = fastDensity P k c 2 x / (facProd c.lab : ℝ) :=
    shell_weight_eq hf hp (fun i => (hm i).1) x
  have hW₀ : 0 ≤ W := by
    rw [hW]
    exact div_nonneg (dens_nonneg hx hdet _ _ _ _) (fastFactorials_pos c).le
  have hR : 0 ≤ schur Q := (line_geometry hx (show 0 < (loopBlock Q).det from hQ ▸ hdet)).2.1
  have hE : Real.exp (-(t * schur Q)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht hR))
  have hform : labDens P k f (fun i => fastPower c i) (some b) 4 (1 - t) x =
      (W * (2 * A - (1 - t) * C)) * Real.exp (-(t * schur Q)) := by
    rw [(labDens_eq P k _ f _ t x hs₀ hs₁ hx hl hm).2 b ha hb]
    change wgt u _ x * (2 * A - C + t * C) * Real.exp (-S - t * schur Q) = _
    rw [sub_eq_add_neg (-S) (t * schur Q), Real.exp_add]
    dsimp only [W]
    ring
  have henv : numeratorEnvelope (lineSum P.L c.on.length (c.num.V P k) x) ((P.sec k).var b) =
      4 * |A| + 2 * |C| := by rw [← hQ]; rfl
  rw [hform, abs_mul, abs_mul, abs_of_nonneg hW₀, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ W * |2 * A - (1 - t) * C| := mul_le_of_le_one_right (by positivity) hE
    _ ≤ W * (max 1 |1 - t| * ((4 * |A| + 2 * |C|) / 2)) :=
      mul_le_mul_of_nonneg_left (affine_abs_le _ _ _) hW₀
    _ = _ := by
      rw [hW, henv, abs_of_nonneg (show 0 ≤ 4 * |A| + 2 * |C| by positivity)]
      ring

/-- A nonnegative majorant bounds the absolute value of the integral over the orthant. -/
private theorem abs_integral_le_bound {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hp : ∀ x ∈ orth (Fin m), |f x| ≤ C * g x)
    (hg : (∫⁻ x in orth (Fin m), ENNReal.ofReal (g x)) ≤ ENNReal.ofReal B) :
    |∫ x in orth (Fin m), f x| ≤ C * B := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)).mp
  calc
    ENNReal.ofReal |∫ x in orth (Fin m), f x| ≤
        ∫⁻ x in orth (Fin m), ENNReal.ofReal |f x| := by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := volume.restrict (orth (Fin m))) f)
    _ ≤ ∫⁻ x in orth (Fin m), ENNReal.ofReal (C * g x) :=
      setLIntegral_mono' measurableSet_orth fun x hx => ENNReal.ofReal_le_ofReal (hp x hx)
    _ = ENNReal.ofReal C * ∫⁻ x in orth (Fin m), ENNReal.ofReal (g x) := by
      simp only [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * B) := by
      rw [ENNReal.ofReal_mul hC]
      gcongr

/-- The label check sets the constant of the identified numerator to zero. -/
private theorem numerator_constant_zero {P : Prob} {k R κ : ℕ} {e : Lab}
    {b : Fin ((P.sec k).N + (P.sec k).M)} (h : labOk (P.sec k) P.L R κ e = true)
    (hb : e.b = some (b : ℕ)) : ((P.sec k).var b).a = 0 := by
  simp only [labOk, Bool.and_eq_true] at h
  have hn := h.1.2
  simp only [numOk, hb, Bool.and_eq_true, decide_eq_true_eq] at hn
  tauto

/-- A label with one numerator: the bound of a certificate on the mass shell holds for all
`t ≥ 0`, up to the factor `max 1 |1 - t|`. -/
theorem abs_le_shell :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R : ℕ) (e : Lab) (q Dd : ℕ) (c : FastLab NumOne),
    Fam L secs k K D R c.key → labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R c.key e = true →
    0 < Dd → q ≤ 2 * Dd → oneOkF ⟨L, -1, 0, secs⟩ K k q Dd c = true →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K c.key F t) →
      ∀ t : ℝ, 0 ≤ t → |F t| ≤ c.B * max 1 |1 - t| := by
  intro L secs k K D R e q Dd c hfam hlab hDd hq hfast F hF t ht
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  change oneOkF P₀ K k q Dd c = true at hfast
  simp only [oneOkF, oneDecF, Bool.and_eq_true] at hfast
  obtain ⟨hlen, hlt, -, hreg, hok⟩ := hfast
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true hlen)
  have hj' : c.bs.getD 0 0 = j := by rw [hj]; rfl
  rw [hj'] at hlt hreg hok
  let b : Fin ((P.sec k).N + (P.sec k).M) := ⟨j, hfam.hK.symm ▸ Nat.le_of_ble_eq_true hlt⟩
  let T := oneT P.L c.on.length (c.num.V P k) ((P.sec k).var b) 0
  change c.ok P K k q Dd 1 2 T = true at hok
  obtain ⟨a, hsum, ha⟩ := fastSum_le hDd hok
  simp only [FastLab.ok, Bool.and_eq_true] at hok
  obtain ⟨hline, hgeo, -⟩ := hok
  obtain ⟨f, hf, hil⟩ := fastIsLab (P := P) (b := b) hfam.hK hline hj hlab
  obtain ⟨m, g, p, b', hil', hmap, hlim⟩ :=
    exists_limit L secs k K D R c.key e hfam.shell hfam.b hfam.fine hfam.hK hfam.hk hfam.rank hlab
  have heq := numerator_of_negative hil' (hil.num b rfl).1
  subst b'
  have hb := numerator_constant_zero hlab hmap.symm
  have hvalue := limit_eq_integral ht (hF t ht) (hlim (1 - t) (sub_le_self _ ht)).2
  rw [hvalue, integral_reindex hil' hil 4 (1 - t)]
  let G (x : Fin c.on.length → ℝ) :=
    numeratorEnvelope (lineSum P.L c.on.length (c.num.V P k) x) ((P.sec k).var b)
  have hdet (x : Fin c.on.length → ℝ) (hx : ∀ i, 0 < x i) :
      0 < (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det :=
    det_pos_of_base (exists_base_of_geoF hgeo) hx
  have hG := fastIntegral_le hgeo hDd hq hsum (G := G) (measurable_numeratorEnvelope _ _)
    (fun r hr x hx => numeratorEnvelope_le hx (hdet x hx) (List.all_eq_true.mp hreg r hr))
  let C : ℝ := max 1 |1 - t| / (2 * (facProd c.lab : ℝ))
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hpoint (x : Fin c.on.length → ℝ) (hx : x ∈ orth (Fin c.on.length)) :=
    abs_labDens_le hf hil.one_le rfl rfl (fun i => hfam.shell.shell.line (f i))
      (fun i => ⟨hfam.b ((P.sec k).lines (f i)), (checked_line hlab (f i)).2⟩)
      hb (hfam.b b) ht (mem_orth.mp hx) (hdet x (mem_orth.mp hx))
  have h := abs_integral_le_bound (f := labDens P k f _ (some b) 4 (1 - t))
    hC (mul_nonneg two_pos.le (ofUnit_nonneg _)) hpoint hG
  refine h.trans ?_
  calc
    _ ≤ C * (2 * ((c.B : ℝ) * (facProd c.lab : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha two_pos.le) hC
    _ = _ := by
      dsimp [C]
      field_simp [(fastFactorials_pos c).ne']

end

end QED.FourLoop.Ends

end
