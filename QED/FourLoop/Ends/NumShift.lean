/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.NumShell
public import QED.FourLoop.Ends.Shift
import QED.DimReg.GaussCert.Route
import QED.DimReg.ThreeLoopVal8MellinCoords
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bound of a label with one numerator from a shifted family

* `numMove`: the numerator of a second family is that of the first one after a shift of the loop
  momenta;
* `abs_le_of_shift`: **the bound of a certificate for the second family** on the mass shell holds
  for the label, for all `t ≥ 0`, up to the factor `max 1 |1 - t|`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm QED.DimReg.LineBound
open QED.FourLoop.LoopA QED.FourLoop.Ends
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk
open scoped ENNReal

namespace QED.FourLoop.Ends

noncomputable section

/-- The vector `v` is the vector `u` after the shift of the loop momenta by `c`. -/
def vecMove (L : ℕ) (c u v : List ℤ) : Bool :=
  ((List.range L).all fun j => decide (v.getD j 0 = u.getD j 0)) &&
    decide (v.getD L 0 = u.getD L 0 + ((List.range L).map fun j => c.getD j 0 * u.getD j 0).sum)

/-- The numerator `b` of `S'` is the numerator `b` of `S` after the shift of the loop momenta by
`c`. -/
def numMove (S S' : Sec) (L b : ℕ) (c : List ℤ) : Bool :=
  decide ((S.var b).a = (S'.var b).a) && decide ((S'.var b).b = 0) &&
    (vecMove L c (S.var b).u (S'.var b).u && vecMove L c (S.var b).v (S'.var b).v)

/-- The powers read in the order of the fast certificate. -/
private def fastPower (c : FastLab NumOne) (i : ℕ) : ℕ := dgt c.key (c.on.getD i 0) - 6

/-- Matching digits transfer the powers and the numerator from the fast check. -/
private theorem fastIsLab {P P' : Prob} {K k k' R κ : ℕ} {c : FastLab NumOne}
    {e : Lab} {b : Fin ((P.sec k).N + (P.sec k).M)} (hK : (P.sec k).K = K)
    (hN : (P.sec k).N = (P'.sec k').N) (hdigits : ∀ j < K, dgt κ j = dgt c.key j)
    (hline : c.num.lineOk P' K k' = true) (hbs : c.bs = [(b : ℕ)])
    (hlab : labOk (P.sec k) P.L R κ e = true) :
    ∃ f : Fin c.on.length ↪ Fin (P.sec k).N, (∀ i, (f i : ℕ) = c.on[i.val]) ∧
      IsLab P k f (fun i => fastPower c i) (some b) (idx _ κ) := by
  have hkey (j : Fin ((P.sec k).N + (P.sec k).M)) : dgt κ j = dgt c.key j :=
    hdigits j (hK ▸ j.isLt)
  simp only [NumLab.lineOk, FastLab.num, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at hline
  obtain ⟨-, hinc, hon, hoff⟩ := hline
  have hget (i : Fin c.on.length) := hon _ (List.getElem_mem i.isLt)
  let f : Fin c.on.length ↪ Fin (P.sec k).N :=
    ⟨fun i => ⟨c.on[i], hN.symm ▸ Nat.blt_eq.mp (hget i).1⟩, fun i j hij =>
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
  have hb : dgt κ b = 5 := by
    rw [hkey]
    have h := hzero b hdisjoint
    simpa [hbs, cntL] using h
  refine ⟨f, fun _ => rfl, ⟨fun i => ?_, fun i => ?_, ?_, fun j hj hne => ?_⟩⟩
  · rw [hpower]
    have := hdigit i
    omega
  · change (dgt κ (f i) : ℤ) - 6 = (fastPower c i : ℤ)
    have h := hkey ((P.sec k).lines (f i))
    change dgt κ (f i) = dgt c.key (f i) at h
    rw [h, hpower]
    have := hdigit i
    omega
  · intro j hj
    obtain rfl := Option.some.inj hj
    refine ⟨by simp [idx, hb], fun i hi => ?_⟩
    have h := (checked_line hlab i).1
    have heq : (i : ℕ) = (b : ℕ) := congrArg Fin.val hi
    rw [heq, hb] at h
    omega
  · have hjb : (j : ℕ) ≠ (b : ℕ) := fun h => hne (congrArg some (Fin.ext h.symm))
    have hd : dgt c.key j = 6 := by simpa [hbs, cntL, Ne.symm hjb] using hzero j hj
    simp [idx, hkey j, hd]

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
  have hext : QED.FourLoop.Ends.ext P k f (x ∘ σ.symm) = QED.FourLoop.Ends.ext P k g x := by
    unfold QED.FourLoop.Ends.ext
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

/-- Nonnegative Schur decay leaves the scaled affine envelope as a bound. -/
private theorem affine_decay_abs_le {W t R : ℝ} (A C : ℝ)
    (hW : 0 ≤ W) (ht : 0 ≤ t) (hR : 0 ≤ R) :
    |(W * (2 * A - (1 - t) * C)) * Real.exp (-(t * R))| ≤
      W * (max 1 |1 - t| * ((4 * |A| + 2 * |C|) / 2)) := by
  have hE : Real.exp (-(t * R)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht hR))
  rw [abs_mul, abs_mul, abs_of_nonneg hW, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) hE).trans
    (mul_le_mul_of_nonneg_left (affine_abs_le A C _) hW)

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

/-- The shift adds the external momentum with coefficient `c` to each loop momentum. -/
private def shiftMatrix {L : ℕ} (c : List ℤ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (fun j => if i = j.castSucc then 1 else 0)
    (Fin.snoc (α := fun _ => ℝ) (fun j : Fin L => (c.getD j 0 : ℝ)) 1 i)

/-- The shift has identity loop block. -/
private theorem shift_loopBlock {L : ℕ} (c : List ℤ) :
    loopBlock (shiftMatrix (L := L) c) = 1 := by
  ext i j
  simp [loopBlock, shiftMatrix, Matrix.one_apply]

/-- The external momentum has no loop component after the shift. -/
private theorem shift_last_loop {L : ℕ} (c : List ℤ) (j : Fin L) :
    shiftMatrix c (Fin.last L) j.castSucc = 0 := by
  simp [shiftMatrix, (Fin.castSucc_ne_last j).symm]

/-- The external component of the shifted line is the old component plus the loop shift. -/
private theorem shift_vec_last {L : ℕ} (c : List ℤ) (u : Fin (L + 1) → ℝ) :
    vecMul u (shiftMatrix c) (Fin.last L) =
      u (Fin.last L) + ∑ j : Fin L, u j.castSucc * (c.getD j 0 : ℝ) := by
  simp [vecMul, dotProduct, shiftMatrix, Fin.sum_univ_castSucc, add_comm]

/-- A shifted line keeps its loop coefficients. -/
private theorem shift_vec_loop {L : ℕ} (c : List ℤ) (u : Fin (L + 1) → ℝ) (j : Fin L) :
    vecMul u (shiftMatrix c) j.castSucc = u j.castSucc := by
  simp [vecMul, dotProduct, shiftMatrix, mul_ite]

/-- The check supplies equal masses and a signed shift for every positive-power line. -/
private theorem checked_shift {S S' : Sec} {L κ : ℕ} {c : List ℤ} {i : ℕ}
    (hmove : moveOk S S' L κ c = true) (hi : i < S.N) (hp : 6 < dgt κ i) :
    (S'.var i).a + (S'.var i).b = (S.var i).a + (S.var i).b ∧
    ∃ s : ℝ, s ^ 2 = 1 ∧
      (S'.var i).vec L = s • vecMul ((S.var i).vec L) (shiftMatrix c) := by
  have h := List.all_eq_true.mp hmove i (List.mem_range.mpr hi)
  have hne : dgt κ i ≠ 6 := hp.ne'
  simp only [Bool.or_eq_true, Nat.beq_eq, hne, false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨hm, s, hs, hloop, hlast⟩ := h
  refine ⟨hm.symm, (s : ℝ), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> norm_num
  · funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Pi.smul_apply, smul_eq_mul, shift_vec_last]
      rw [list_sum_eq] at hlast
      simpa only [Var.vec, Fin.val_last, Fin.val_castSucc, Int.cast_mul, Int.cast_add,
        Int.cast_sum, mul_comm (c.getD _ 0 : ℝ)] using
        congrArg (fun a : ℤ => (a : ℝ)) hlast
    · rw [Pi.smul_apply, smul_eq_mul, shift_vec_loop]
      change ((S'.var i).u.getD j 0 : ℝ) = (s : ℝ) * ((S.var i).u.getD j 0 : ℝ)
      exact_mod_cast (decide_eq_true_eq.mp
        (List.all_eq_true.mp hloop j (List.mem_range.mpr j.isLt)))

/-- The shift preserves the loop block of the quadratic form. -/
private theorem shifted_loopBlock {L : ℕ} (c : List ℤ)
    (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    loopBlock ((shiftMatrix c)ᵀ * Q * shiftMatrix c) = loopBlock Q := by
  rw [loopBlock_congr (shift_last_loop c), shift_loopBlock, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- The checked vector is the original vector multiplied by the shift matrix. -/
private theorem vecMove_sound {L : ℕ} {c u v : List ℤ} (h : vecMove L c u v = true) :
    toVec L v = vecMul (toVec L u) (shiftMatrix c) := by
  simp only [vecMove, Bool.and_eq_true, decide_eq_true_eq] at h
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [shift_vec_last]
    have hlast := h.2
    rw [list_sum_eq] at hlast
    simpa only [toVec, Fin.val_last, Fin.val_castSucc, Int.cast_mul, Int.cast_add,
      Int.cast_sum, mul_comm (c.getD _ 0 : ℝ)] using
      congrArg (fun a : ℤ => (a : ℝ)) hlast
  · rw [shift_vec_loop]
    change (v.getD i 0 : ℝ) = (u.getD i 0 : ℝ)
    exact_mod_cast (decide_eq_true_eq.mp (List.all_eq_true.mp h.1 i (List.mem_range.mpr i.isLt)))

/-- A signed shift of a line acts by congruence on its outer product. -/
private theorem shifted_outer {L : ℕ} {c : List ℤ} {u u' : Fin (L + 1) → ℝ}
    {s : ℝ} (hs : s ^ 2 = 1) (hu : u' = s • vecMul u (shiftMatrix c)) :
    vecMulVec u' u' = (shiftMatrix c)ᵀ * vecMulVec u u * shiftMatrix c := by
  rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose, hu]
  ext a b
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (vecMul u (shiftMatrix c) a * vecMul u (shiftMatrix c) b) * hs

/-- Summing the line matrices preserves the congruence. -/
private theorem shifted_lineQ {L m : ℕ} {c : List ℤ} {u u' : Fin m → Fin (L + 1) → ℝ}
    (h : ∀ i, ∃ s : ℝ, s ^ 2 = 1 ∧ u' i = s • vecMul (u i) (shiftMatrix c))
    (x : Fin m → ℝ) :
    lineQ u' x = (shiftMatrix c)ᵀ * lineQ u x * shiftMatrix c := by
  have hline (i : Fin m) := (h i).elim fun _ hs => shifted_outer hs.1 hs.2
  simp only [lineQ, hline, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The Schur complement is preserved when the loop block is nonsingular. -/
private theorem shifted_schur {L : ℕ} (c : List ℤ)
    {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hQ : Q.IsSymm) (hdet : (loopBlock Q).det ≠ 0) :
    schur ((shiftMatrix c)ᵀ * Q * shiftMatrix c) = schur Q := by
  have hlast : shiftMatrix c (Fin.last L) (Fin.last L) ^ 2 = 1 := by simp [shiftMatrix]
  have hU : (loopBlock (shiftMatrix (L := L) c)).det ≠ 0 := by simp [shift_loopBlock]
  exact schur_congr (shift_last_loop c) hlast hU hQ hdet

/-- The loop coefficients of a vector are preserved. -/
private theorem shifted_loopVec {L : ℕ} (c : List ℤ) (u : Fin (L + 1) → ℝ) :
    QED.DimReg.loopVec (vecMul u (shiftMatrix c)) = QED.DimReg.loopVec u :=
  funext (shift_vec_loop c u)

/-- The pairing uses the unchanged loop block and loop coefficients. -/
private theorem shifted_loopPair {L : ℕ} (c : List ℤ)
    (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (u v : Fin (L + 1) → ℝ) :
    loopPair ((shiftMatrix c)ᵀ * Q * shiftMatrix c)
      (vecMul u (shiftMatrix c)) (vecMul v (shiftMatrix c)) = loopPair Q u v := by
  simp only [loopPair, shifted_loopBlock, shifted_loopVec]

/-- The external column gains the loop block times the vector of shift coefficients. -/
private theorem shifted_column {L : ℕ} (c : List ℤ)
    (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    (fun i : Fin L => ((shiftMatrix c)ᵀ * Q * shiftMatrix c :
      Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) i.castSucc (Fin.last L)) =
      (fun i : Fin L => Q i.castSucc (Fin.last L)) +
        (loopBlock Q) *ᵥ (fun j : Fin L => (c.getD j 0 : ℝ)) := by
  funext i
  have hrow (j : Fin (L + 1)) :
      ((shiftMatrix c)ᵀ * Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) i.castSucc j =
        Q i.castSucc j := by
    simpa only [Matrix.mul_apply, transpose_apply, vecMul, dotProduct, mul_comm] using
      shift_vec_loop c (fun a => Q a j) i
  change vecMul (fun j => ((shiftMatrix c)ᵀ * Q : Matrix _ _ ℝ) i.castSucc j)
    (shiftMatrix c) (Fin.last L) = _
  simp only [hrow, shift_vec_last]
  rfl

/-- The changes to a vector and to the external column cancel at the Gaussian centre. -/
private theorem shifted_centerVal {L : ℕ} (c : List ℤ)
    {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hdet : (loopBlock Q).det ≠ 0) (u : Fin (L + 1) → ℝ) :
    centerVal ((shiftMatrix c)ᵀ * Q * shiftMatrix c) (vecMul u (shiftMatrix c)) =
      centerVal Q u := by
  let a : Fin L → ℝ := fun j => (c.getD j 0 : ℝ)
  have hcancel : (loopBlock Q)⁻¹ *ᵥ ((loopBlock Q) *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
  unfold centerVal
  rw [shift_vec_last, shifted_loopVec, shifted_column, shifted_loopBlock, Matrix.mulVec_add,
    hcancel, dotProduct_add]
  have hsum : (∑ j : Fin L, u j.castSucc * (c.getD j 0 : ℝ)) =
      QED.DimReg.loopVec u ⬝ᵥ a := rfl
  rw [hsum]
  ring

/-- Both checked numerator contributions are invariant under the shift. -/
private theorem shifted_numerator {S S' : Sec} {L b : ℕ} {c : List ℤ}
    {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hdet : (loopBlock Q).det ≠ 0) (hnum : numMove S S' L b c = true) :
    let Q' := (shiftMatrix c)ᵀ * Q * shiftMatrix c
    loopPair Q' (toVec L (S'.var b).u) (toVec L (S'.var b).v) =
        loopPair Q (toVec L (S.var b).u) (toVec L (S.var b).v) ∧
      centerVal Q' (toVec L (S'.var b).u) * centerVal Q' (toVec L (S'.var b).v) =
        centerVal Q (toVec L (S.var b).u) * centerVal Q (toVec L (S.var b).v) := by
  intro Q'
  simp only [numMove, Bool.and_eq_true] at hnum
  dsimp only [Q']
  rw [vecMove_sound hnum.2.1, vecMove_sound hnum.2.2, shifted_loopPair,
    shifted_centerVal c hdet, shifted_centerVal c hdet]
  exact ⟨rfl, rfl⟩

/-- The fast line check supplies the kind and normalization of every listed line. -/
private theorem fast_normal {P : Prob} {K k : ℕ} {c : FastLab NumOne}
    {g : Fin c.on.length ↪ Fin (P.sec k).N} (hg : ∀ i, (g i : ℕ) = c.on[i.val])
    (hline : c.num.lineOk P K k = true) (i : Fin c.on.length) :
    ((P.sec k).var (g i)).normal P.L = true := by
  simp only [NumLab.lineOk, FastLab.num, Bool.and_eq_true, List.all_eq_true] at hline
  rw [hg i]
  exact (hline.2.2.1 _ (List.getElem_mem i.isLt)).2.2.1

/-- A checked line's mass at parameter one is its external square plus the kind-zero term. -/
private theorem normal_shell_mass {L : ℕ} {w : Var} (hn : w.normal L = true)
    (hs : w.u.getD L 0 = 0 ∨ w.b = 0 ∧ w.a = w.u.getD L 0 * w.u.getD L 0) :
    (w.a : ℝ) + (w.b : ℝ) = (w.u.getD L 0 : ℝ) ^ 2 + (if w.bk L = 0 then 1 else 0) := by
  by_cases he : w.u.getD L 0 = 0
  · have h : w.a = 0 ∧ (w.b = 0 ∨ w.b = 1) := by
      simpa [Var.normal, isZ_eq, he, -List.getD_eq_getElem?_getD] using hn
    obtain ⟨ha, hb | hb⟩ := h <;>
      norm_num [Var.bk, isZ_eq, he, ha, hb, -List.getD_eq_getElem?_getD]
  · obtain ⟨hb, ha⟩ := hs.resolve_left he
    simp [Var.bk, isZ_eq, he, ha, hb, pow_two, -List.getD_eq_getElem?_getD]

/-- The total mass less the Schur complement is the decay used by the fast check. -/
private theorem fast_shell_mass {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {g : Fin c.on.length ↪ Fin (P.sec k).N} (hg : ∀ i, (g i : ℕ) = c.on[i.val])
    (hs : (P.sec k).Shell P.L) (hn : ∀ i, ((P.sec k).var (g i)).normal P.L = true)
    (x : Fin c.on.length → ℝ) :
    (∑ i, x i * ((((P.sec k).var (g i)).a : ℝ) + ((P.sec k).var (g i)).b)) -
        schur (lineQ (P.vecs k ∘ g) x) =
      (∑ i ∈ (elec c.on.length (c.num.bk P k))ᶜ,
        (if (c.num.bk P k).getD i 0 = 0 then (1 : ℝ) else 0) * x i) +
        shellExp (lineSum P.L c.on.length (c.num.V P k) x) := by
  let bk := c.num.bk P k
  have hbk (i : Fin c.on.length) : bk.getD i 0 = ((P.sec k).var (g i)).bk P.L := by
    have hi : (i : ℕ) < bk.length := by simp [bk, NumLab.bk, FastLab.num]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [bk, NumLab.bk, FastLab.num, List.getElem_map, hg i]
  have hmass (i : Fin c.on.length) :
      (((P.sec k).var (g i)).a : ℝ) + ((P.sec k).var (g i)).b =
        ((P.vecs k ∘ g) i (Fin.last P.L)) ^ 2 + (if bk.getD i 0 = 0 then 1 else 0) := by
    rw [hbk]
    exact normal_shell_mass (hn i) (hs.kind (g i))
  have hlast : lineQ (P.vecs k ∘ g) x (Fin.last P.L) (Fin.last P.L) =
      ∑ i, x i * ((P.vecs k ∘ g) i (Fin.last P.L)) ^ 2 := by
    simp only [lineQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, pow_two]
  have hsum :
      (∑ i ∈ (elec c.on.length bk)ᶜ, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i) =
        ∑ i : Fin c.on.length, x i * (if bk.getD i 0 = 0 then (1 : ℝ) else 0) := by
    rw [sum_subset (subset_univ _) (fun i _ hi => ?_)]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · rw [mem_compl, not_not, elec, mem_filter] at hi
      rw [hi.2]
      simp
  change _ =
    (∑ i ∈ (elec c.on.length bk)ᶜ, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i) + _
  rw [shellExp, ← lineQ_eq_fast hg x, hlast, hsum]
  simp only [hmass, mul_add, Finset.sum_add_distrib]
  ring

/-- The fast density differs from the shell weight by the factorial normalization. -/
private theorem shell_weight_eq {P : Prob} {k : ℕ} {c : FastLab NumOne}
    {g : Fin c.on.length ↪ Fin (P.sec k).N} (hg : ∀ i, (g i : ℕ) = c.on[i.val])
    (hp : ∀ i : Fin c.on.length, 1 ≤ fastPower c i)
    (hs : (P.sec k).Shell P.L) (hn : ∀ i, ((P.sec k).var (g i)).normal P.L = true)
    (x : Fin c.on.length → ℝ) :
    wgt (P.vecs k ∘ g) (fun i => fastPower c i) x *
        Real.exp (-((∑ i, x i * ((((P.sec k).var (g i)).a : ℝ) + ((P.sec k).var (g i)).b)) -
          schur (lineQ (P.vecs k ∘ g) x))) =
      fastDensity P k c 2 x / (facProd c.lab : ℝ) := by
  have hpow (i : Fin c.on.length) :
      x i ^ (((2 * fastPower c i : ℕ) : ℝ) / 2 - 1) = x i ^ (fastPower c i - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (hp i)]
    congr 1
    push_cast
    ring
  rw [fastDensity, GaussCert.dens, ← lineSum, one_mul, ← fast_shell_mass hg hs hn x,
    ← lineQ_eq_fast hg x]
  simp only [hpow, wgt, prod_mul_distrib]
  rw [prod_inv_distrib, fastFactorials]
  ring

/-- Matching line masses identify the shifted mass sum with the original mass. -/
private theorem shifted_mass {P P' : Prob} {k k' m : ℕ}
    (g : Fin m ↪ Fin (P.sec k).N) (g' : Fin m ↪ Fin (P'.sec k').N)
    (hm : ∀ i, ((P.sec k).var (g i)).b = 0 ∧
      ((P.sec k).var (g i)).a = ((P.sec k).var (g i)).u.getD P.L 0 ^ 2)
    (hshift : ∀ i, ((P'.sec k').var (g' i)).a + ((P'.sec k').var (g' i)).b =
      ((P.sec k).var (g i)).a + ((P.sec k).var (g i)).b)
    (x : Fin m → ℝ) :
    (∑ i, x i * ((((P'.sec k').var (g' i)).a : ℝ) + ((P'.sec k').var (g' i)).b)) =
      mass (P.vecs k ∘ g) x := by
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  have h : (((P.sec k).var (g i)).a : ℝ) = ((P.vecs k ∘ g) i (Fin.last P.L)) ^ 2 := by
    simpa only [Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ℝ)) (hm i).2
  have heq := congrArg (fun n : ℤ => (n : ℝ)) (hshift i)
  push_cast at heq
  rw [heq, (hm i).1, Int.cast_zero, add_zero, h, mul_comm]

/-- After the shift, the shell weight and numerator envelope bound the original density. -/
private theorem abs_shifted_labDens_le {P' : Prob} {secs : List Sec} {k k' κ : ℕ}
    {c : List ℤ} {f : FastLab NumOne} :
    let P : Prob := ⟨P'.L, 0, -1, secs⟩
    ∀ {g : Fin f.on.length ↪ Fin (P.sec k).N} {g' : Fin f.on.length ↪ Fin (P'.sec k').N}
      {b : Fin ((P.sec k).N + (P.sec k).M)},
    (∀ i, (g' i : ℕ) = g i) → (∀ i, (g' i : ℕ) = f.on[i.val]) →
    (∀ i, 6 < dgt κ (g i)) → (∀ i : Fin f.on.length, 1 ≤ fastPower f i) →
    (P.sec k).Shell P.L → (P'.sec k').Shell P'.L →
    (∀ i, ((P'.sec k').var (g' i)).normal P'.L = true) →
    (∀ i, ((P.sec k).var (g i)).b = 0 ∧
      ((P.sec k).var (g i)).a = ((P.sec k).var (g i)).u.getD P.L 0 ^ 2) →
    ((P.sec k).var b).a = 0 → ((P.sec k).var b).b = 0 →
    moveOk (P.sec k) (P'.sec k') P.L κ c = true →
    numMove (P.sec k) (P'.sec k') P.L b c = true →
    ∀ {t : ℝ} {x : Fin f.on.length → ℝ}, 0 ≤ t → (∀ i, 0 < x i) →
    0 < (loopBlock (lineSum P'.L f.on.length (f.num.V P' k') x)).det →
    |labDens P k g (fun i => fastPower f i) (some b) 4 (1 - t) x| ≤
      (max 1 |1 - t| / (2 * (facProd f.lab : ℝ))) *
        (|numeratorEnvelope (lineSum P'.L f.on.length (f.num.V P' k') x) ((P'.sec k').var b)| *
          fastDensity P' k' f 2 x) := by
  intro P g g' b hindices hg' hselected hp hs hs' hn hm ha hb hmove hnum t x ht hx hdet
  let u := P.vecs k ∘ g
  let u' := P'.vecs k' ∘ g'
  let Q := lineQ u x
  let Q' := lineQ u' x
  have hmove' (i : Fin f.on.length) := checked_shift hmove (g i).isLt (hselected i)
  have hline (i : Fin f.on.length) :
      ∃ s : ℝ, s ^ 2 = 1 ∧ u' i = s • vecMul (u i) (shiftMatrix c) := by
    change ∃ s : ℝ, s ^ 2 = 1 ∧ ((P'.sec k').var (g' i)).vec P'.L =
      s • vecMul (((P.sec k).var (g i)).vec P.L) (shiftMatrix c)
    rw [hindices i]
    exact (hmove' i).2
  have hQ : Q' = (shiftMatrix c)ᵀ * Q * shiftMatrix c := shifted_lineQ hline x
  have hQfast : Q' = lineSum P'.L f.on.length (f.num.V P' k') x := lineQ_eq_fast hg' x
  have hloop : loopBlock Q' = loopBlock Q := by rw [hQ, shifted_loopBlock]
  have hdet₀ : 0 < (loopBlock Q).det := by rwa [← hloop, hQfast]
  have hschur : schur Q' = schur Q := by
    rw [hQ]
    exact shifted_schur c (isSymm_sum_vecMulVec u x) hdet₀.ne'
  have hmass := shifted_mass g g' hm (fun i => by rw [hindices i]; exact (hmove' i).1) x
  let W := wgt u (fun i => fastPower f i) x * Real.exp (-(mass u x - schur Q))
  have hW : W = fastDensity P' k' f 2 x / (facProd f.lab : ℝ) := by
    have hwgt : wgt u (fun i => fastPower f i) x = wgt u' (fun i => fastPower f i) x := by
      unfold wgt
      change _ * (loopBlock Q).det ^ (-2 : ℝ) = _ * (loopBlock Q').det ^ (-2 : ℝ)
      rw [hloop]
    dsimp only [W]
    rw [hwgt, ← hmass, ← hschur]
    exact shell_weight_eq hg' hp hs' hn x
  have hW₀ : 0 ≤ W := by
    rw [hW]
    exact div_nonneg (dens_nonneg hx hdet _ _ _ _) (fastFactorials_pos f).le
  let v := toVec P'.L ((P'.sec k').var b).u
  let w := toVec P'.L ((P'.sec k').var b).v
  let A := loopPair Q' v w
  let C := centerVal Q' v * centerVal Q' w
  obtain ⟨hA, hC⟩ := shifted_numerator hdet₀.ne' hnum
  rw [← hQ] at hA hC
  change A = _ at hA
  change C = _ at hC
  have hform : labDens P k g (fun i => fastPower f i) (some b) 4 (1 - t) x =
      (W * (2 * A - (1 - t) * C)) * Real.exp (-(t * schur Q)) := by
    rw [(labDens_eq P k _ g _ t x rfl rfl hx (fun i => hs.line (g i)) hm).2 b ha hb]
    change wgt u _ x * ((2 * _ - _) + t * _) *
      Real.exp (-(mass u x - schur Q) - t * schur Q) = _
    rw [← hA, ← hC, sub_eq_add_neg (-(mass u x - schur Q)) (t * schur Q), Real.exp_add]
    dsimp only [W]
    ring
  have henv : numeratorEnvelope (lineSum P'.L f.on.length (f.num.V P' k') x) ((P'.sec k').var b) =
      4 * |A| + 2 * |C| := by
    rw [← hQfast]
    rfl
  rw [hform]
  calc
    _ ≤ W * (max 1 |1 - t| * ((4 * |A| + 2 * |C|) / 2)) :=
      affine_decay_abs_le A C hW₀ ht (line_geometry hx hdet₀).2.1
    _ = _ := by
      rw [hW, henv, abs_of_nonneg (show 0 ≤ 4 * |A| + 2 * |C| by positivity)]
      ring

/-- The checked regional sums bound the integral of any density under the envelope. -/
private theorem fast_bound {P : Prob} {K k q Dd b : ℕ} {f : FastLab NumOne}
    (hDd : 0 < Dd) (hq : q ≤ 2 * Dd)
    (hreg : f.rs.all (fun r => r.o.ok P.L f.on.length (f.num.V P k)
      ((P.sec k).var b).u ((P.sec k).var b).v) = true)
    (hok : f.ok P K k q Dd 1 2 (oneT P.L f.on.length (f.num.V P k) ((P.sec k).var b) 0) = true)
    {t : ℝ} {H : (Fin f.on.length → ℝ) → ℝ}
    (hpoint : ∀ x, (∀ i, 0 < x i) →
      0 < (loopBlock (lineSum P.L f.on.length (f.num.V P k) x)).det →
      |H x| ≤ (max 1 |1 - t| / (2 * (facProd f.lab : ℝ))) *
        (|numeratorEnvelope (lineSum P.L f.on.length (f.num.V P k) x) ((P.sec k).var b)| *
          fastDensity P k f 2 x)) :
    |∫ x in orth (Fin f.on.length), H x| ≤ f.B * max 1 |1 - t| := by
  obtain ⟨a, hsum, ha⟩ := fastSum_le hDd hok
  simp only [FastLab.ok, Bool.and_eq_true] at hok
  obtain ⟨-, hgeo, -⟩ := hok
  let G (x : Fin f.on.length → ℝ) :=
    numeratorEnvelope (lineSum P.L f.on.length (f.num.V P k) x) ((P.sec k).var b)
  have hdet (x : Fin f.on.length → ℝ) (hx : ∀ i, 0 < x i) :
      0 < (loopBlock (lineSum P.L f.on.length (f.num.V P k) x)).det :=
    det_pos_of_base (exists_base_of_geoF hgeo) hx
  have hG := fastIntegral_le hgeo hDd hq hsum (G := G) (measurable_numeratorEnvelope _ _)
    (fun r hr x hx => numeratorEnvelope_le hx (hdet x hx) (List.all_eq_true.mp hreg r hr))
  let C : ℝ := max 1 |1 - t| / (2 * (facProd f.lab : ℝ))
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have h := abs_integral_le_bound (f := H) hC (mul_nonneg two_pos.le (ofUnit_nonneg _))
    (fun x hx => hpoint x (mem_orth.mp hx) (hdet x (mem_orth.mp hx))) hG
  refine h.trans ?_
  calc
    _ ≤ C * (2 * ((f.B : ℝ) * (facProd f.lab : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha two_pos.le) hC
    _ = _ := by
      dsimp [C]
      field_simp [(fastFactorials_pos f).ne']


/-- The bound `abs_le_shell` with a certificate `f` for a second family, whose lines and whose
numerator are those of the label after the shift `c` of the loop momenta. -/
theorem abs_le_of_shift :
  ∀ (L : ℕ) (secs secs' : List Sec) (k k' K : ℕ) (D D' : ℤ) (R κ : ℕ) (e : Lab) (b q Dd : ℕ)
    (c : List ℤ) (f : FastLab NumOne), Fam L secs k K D R κ →
    (⟨L, -1, 0, secs'⟩ : Prob).Shell k' 0 D' →
    ((⟨L, 0, -1, secs⟩ : Prob).sec k).N = ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N →
    ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N + ((⟨L, -1, 0, secs'⟩ : Prob).sec k').M = K →
    f.key / 16 ^ K = k' → (∀ a < K, dgt κ a = dgt f.key a) →
    labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true → e.b = some b → f.bs = [b] →
    moveOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) ((⟨L, -1, 0, secs'⟩ : Prob).sec k') L κ c = true →
    numMove ((⟨L, 0, -1, secs⟩ : Prob).sec k) ((⟨L, -1, 0, secs'⟩ : Prob).sec k') L b c = true →
    0 < Dd → q ≤ 2 * Dd → oneOkF ⟨L, -1, 0, secs'⟩ K k' q Dd f = true →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) →
      ∀ t : ℝ, 0 ≤ t → |F t| ≤ f.B * max 1 |1 - t| := by
  intro L secs secs' k k' K D D' R κ e b q Dd c f hfam hs' hN _hK' _hk' hdigits
    hlab he hbs hmove hnum hDd hq hfast F hF t ht
  let P : Prob := ⟨L, 0, -1, secs⟩
  let P' : Prob := ⟨L, -1, 0, secs'⟩
  change oneOkF P' K k' q Dd f = true at hfast
  simp only [oneOkF, oneDecF, Bool.and_eq_true] at hfast
  obtain ⟨-, hlt, -, hreg, hok⟩ := hfast
  have hbget : f.bs.getD 0 0 = b := by rw [hbs]; rfl
  rw [hbget] at hlt hreg hok
  let j : Fin ((P.sec k).N + (P.sec k).M) := ⟨b, hfam.hK.symm ▸ Nat.blt_eq.mp hlt⟩
  have hline : f.num.lineOk P' K k' = true := by
    simp only [FastLab.ok, Bool.and_eq_true] at hok
    exact hok.1
  obtain ⟨g, hg, hil⟩ := fastIsLab (P := P) (b := j)
    hfam.hK hN hdigits hline hbs hlab
  obtain ⟨m, g₀, p, b₀, hil₀, -, hlim⟩ :=
    exists_limit L secs k K D R κ e hfam.shell hfam.b hfam.fine hfam.hK hfam.hk hfam.rank hlab
  have heq := numerator_of_negative hil₀ (hil.num j rfl).1
  subst b₀
  have hvalue := limit_eq_integral ht (hF t ht) (hlim (1 - t) (sub_le_self _ ht)).2
  rw [hvalue, integral_reindex hil₀ hil 4 (1 - t)]
  let g' : Fin f.on.length ↪ Fin (P'.sec k').N := g.trans (finCongr hN).toEmbedding
  have hmatch (i : Fin f.on.length) : (g' i : ℕ) = g i := rfl
  have hg' (i : Fin f.on.length) : (g' i : ℕ) = f.on[i.val] := hg i
  have hselected (i : Fin f.on.length) : 6 < dgt κ (g i) := by
    have h := hil.line i
    change (dgt κ (g i) : ℤ) - 6 = (fastPower f i : ℤ) at h
    have := hil.one_le i
    omega
  have ha := numerator_constant_zero (P := P) (b := j) hlab he
  have hm (i : Fin f.on.length) : ((P.sec k).var (g i)).b = 0 ∧
      ((P.sec k).var (g i)).a = ((P.sec k).var (g i)).u.getD L 0 ^ 2 :=
    ⟨hfam.b ((P.sec k).lines (g i)), (checked_line hlab (g i)).2⟩
  refine fast_bound hDd hq hreg hok (t := t) (H := labDens P k g _ (some j) 4 (1 - t)) ?_
  intro x hx hdet
  exact abs_shifted_labDens_le (P' := P') (secs := secs) (b := j)
    hmatch hg' hselected hil.one_le hfam.shell.shell hs'.shell
    (fast_normal hg' hline) hm ha (hfam.b j) hmove hnum ht hx hdet

end

end QED.FourLoop.Ends

end
