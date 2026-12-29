/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineBelow
public import QED.DimReg.GaussCert.NumLabel
import QED.DimReg.GaussSub
import Mathlib.NumberTheory.Real.Irrational

/-!
# A label with at most one numerator as an integral over parameters

The label has the powers `p i` of the lines `f i`, and possibly one numerator, at a general external
square.

* `labDens`: the integrand; `IsLab`: the powers and the numerator of a label;
* `val_eq_integral`: **the value of the label is the integral**, if it converges;
* `tendsto_val`: **the limit for `d → 4` and `z → z₀`** is the integral at `d = 4`, if there is a
  common integrable bound.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.GaussCert

namespace QED.FourLoop.Ends

noncomputable section

variable (P : Prob) (k : ℕ) {m : ℕ}

/-- The parameters of the lines `f`, and `0` for the other variables. -/
def ext (f : Fin m ↪ Fin (P.sec k).N) (x : Fin m → ℝ) : Fin ((P.sec k).N + (P.sec k).M) → ℝ :=
  mellinZeroExtend (f.trans (P.sec k).lines) x

/-- The factor of the numerator `b`, or `1` without a numerator. -/
def numFac (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (d z : ℝ)
    (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) : ℝ :=
  match b with
  | none => 1
  | some b => ((P.sec k).form P.L z).insFac d (P.sq z) (((P.sec k).form P.L z).m b)
      (toVec P.L ((P.sec k).var b).u) (toVec P.L ((P.sec k).var b).v) y

/-- The integrand of the label with the powers `p i ≥ 1` of the lines `f i` and the
numerator `b`. -/
def labDens (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (d z : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) *
    (numFac P k b d z (ext P k f x) *
      ((P.sec k).form P.L z).gauss d (P.sq z) (ext P k f x))

/-- The powers `n` are `p i` on the lines `f i`, `-1` on the numerator `b`, and `0` elsewhere. -/
structure IsLab (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ) :
    Prop where
  one_le : ∀ i, 1 ≤ p i
  line : ∀ i, n ((P.sec k).lines (f i)) = p i
  num : ∀ c, b = some c → n c = -1 ∧ ∀ i, (P.sec k).lines i ≠ c
  off : ∀ c, (∀ i, (P.sec k).lines (f i) ≠ c) → b ≠ some c → n c = 0

variable {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
  {p : Fin m → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))}
  {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}

/-- The kernel of the loop block annihilates the first linear form. -/
private theorem dot_of_symProd_kernel {L : ℕ} {u w : Fin (L + 1) → ℝ}
    {v : Fin L → ℝ} {j : Fin L} (hw : w j.castSucc ≠ 0)
    (hv : (loopBlock (symProd u w)) *ᵥ v = 0) :
    QED.DimReg.loopVec u ⬝ᵥ v = 0 := by
  rw [symProd_block_mulVec] at hv
  have h := congrArg (fun a => a ⬝ᵥ v) hv
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
  by_contra hu
  have hw' : QED.DimReg.loopVec w ⬝ᵥ v = 0 :=
    (mul_eq_zero.mp (by linarith only [h] :
      (QED.DimReg.loopVec u ⬝ᵥ v) * (QED.DimReg.loopVec w ⬝ᵥ v) = 0)).resolve_left hu
  have hj := congrFun hv j
  simp only [hw', zero_div, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, QED.DimReg.loopVec] at hj
  exact (div_ne_zero hu (by norm_num)) ((mul_eq_zero.mp hj).resolve_right hw)

/-- The selected lines inherit the line conditions once their first forms span the loop space. -/
private theorem selected_lines {z s : ℝ}
    (hL : ((P.sec k).form P.L z).Lines (P.sec k).lines s)
    (hb : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) :
    ((P.sec k).form P.L z).Lines (f.trans (P.sec k).lines) s := by
  let S := P.sec k
  let E := S.form P.L z
  refine lines_of_span hL.symm (fun i => hL.line (f i)) (fun i => hL.mass (f i)) ?_
  intro v hv
  obtain ⟨q, hq⟩ := hb
  by_contra hv0
  apply hq
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv0, ?_⟩
  funext a
  let i := q a
  let c := S.lines (f i)
  let u := toVec P.L (S.var c).u
  let w := toVec P.L (S.var c).v
  have hB : E.B c = symProd u w := S.form_eq_symProd P.L z c
  obtain ⟨r, hr, j, hj⟩ := hL.line (f i)
  have hdiag := congrArg (fun A : Matrix _ _ ℝ => A j.castSucc j.castSucc) (hB.symm.trans hr)
  simp only [symProd, Matrix.of_apply, vecMulVec_apply] at hdiag
  have hw : w j.castSucc ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul, add_zero, zero_div] at hdiag
    exact (mul_ne_zero hj hj) hdiag.symm
  have hk : (loopBlock (symProd u w)) *ᵥ v = 0 := by
    rw [← hB]
    funext j
    have hh := congrFun (hv i) j.castSucc
    rw [Matrix.mulVec, dotProduct_loopVec, Pi.zero_apply] at hh
    exact hh
  exact dot_of_symProd_kernel hw hk

/-- The insertion order is one at the optional numerator and zero at every other variable. -/
private def numLift {K : ℕ} (b : Option (Fin K)) : Fin K → ℕ :=
  match b with
  | none => 0
  | some c => Pi.single c 1

/-- The insertion order vanishes on the selected lines. -/
private theorem numLift_line (h : IsLab P k f p b n) (i : Fin m) :
    numLift b ((P.sec k).lines (f i)) = 0 := by
  cases b with
  | none => rfl
  | some c =>
    simp [numLift, Pi.single_eq_of_ne ((h.num c rfl).2 (f i))]

/-- The insertion lifts the given powers, including the powers off the selected lines. -/
private theorem label_lift (h : IsLab P k f p b n) :
    Lift (f.trans (P.sec k).lines) n (numLift b) := by
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · change 1 ≤ n ((P.sec k).lines (f i)) + (numLift b ((P.sec k).lines (f i)) : ℤ)
    rw [h.line i, numLift_line h i, Nat.cast_zero, add_zero]
    exact_mod_cast h.one_le i
  · have hf : ∀ i, (P.sec k).lines (f i) ≠ c := fun i hi => hc ⟨i, hi⟩
    cases b with
    | none => simp [numLift, h.off c hf (by simp)]
    | some a =>
      by_cases ha : c = a
      · subst c
        simp [numLift, (h.num a rfl).1]
      · have hne : (some a : Option (Fin ((P.sec k).N + (P.sec k).M))) ≠ some c :=
          fun he => ha (Option.some.inj he).symm
        simp [numLift, Pi.single_eq_of_ne ha, h.off c hf hne]

/-- On the Gaussian domain the insertion gives the real numerator factor. -/
private theorem numLift_gauss (P : Prob) (k : ℕ) (d z : ℝ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M)))
    {y : Fin ((P.sec k).N + (P.sec k).M) → ℝ}
    (hy : y ∈ ((P.sec k).form P.L z).dom) :
    insPow (numLift b) (fun y => (((P.sec k).form P.L z).gauss d (P.sq z) y : ℂ)) y =
      ((numFac P k b d z y * ((P.sec k).form P.L z).gauss d (P.sq z) y : ℝ) : ℂ) := by
  cases b with
  | none => simp [numLift, numFac, insPow_zero]
  | some c =>
    exact insPow_gauss_one ((P.sec k).form_symm P.L z)
      ((P.sec k).form_eq_symProd P.L z c) hy

/-- The lifted density agrees with the factorial-normalized real integrand on the orthant. -/
private theorem label_dens (h : IsLab P k f p b n) {d z : ℝ}
    (hL : ((P.sec k).form P.L z).Lines (f.trans (P.sec k).lines) (P.sq z))
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    ((P.sec k).form P.L z).dens (f.trans (P.sec k).lines) d (P.sq z) n (numLift b) x =
      (labDens P k f p b d z x : ℂ) := by
  rw [GaussForm.dens, numLift_gauss P k d z b (hL.mem_dom (mem_orth.mp hx))]
  simp only [labDens, ext, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  let c := (P.sec k).lines (f i)
  change (x i : ℂ) ^ (n c + (numLift b c : ℤ) - 1) *
      (Complex.Gamma (n c + (numLift b c : ℂ)))⁻¹ = _
  have hp : p i - 1 + 1 = p i := Nat.sub_add_cancel (h.one_le i)
  have hz : (p i : ℤ) - 1 = ((p i - 1 : ℕ) : ℤ) := by omega
  have hc : ((p i : ℕ) : ℂ) = ((p i - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast hp.symm
  rw [show n c = p i from h.line i, show numLift b c = 0 from numLift_line h i]
  simp only [Nat.cast_zero, add_zero, Int.cast_natCast, hz, zpow_natCast, hc,
    Complex.Gamma_nat_eq_factorial, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Pairing with the inverse loop block is measurable for measurable vectors. -/
private theorem measurable_loopPairing {L : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {Q : X → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Continuous Q)
    {a c : X → (Fin L → ℝ)}
    (ha : ∀ i, Measurable fun x => a x i) (hc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x => a x ⬝ᵥ (loopBlock (Q x))⁻¹ *ᵥ c x := by
  have hb := hQ.matrix_submatrix Fin.castSucc Fin.castSucc
  have hi (i j : Fin L) : Measurable fun x => (loopBlock (Q x))⁻¹ i j := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hb.matrix_det.measurable.inv.mul (hb.matrix_adjugate.matrix_elem i j).measurable
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (ha i).mul (Finset.measurable_sum _ fun j _ => (hi i j).mul (hc j))

/-- The density is measurable in the line parameters at fixed dimension and external square. -/
private theorem measurable_labDens (P : Prob) (k : ℕ) {m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (d z : ℝ) :
    Measurable (labDens P k f p b d z) := by
  let E := (P.sec k).form P.L z
  let Q := fun y => E.Q y
  have hQ : Continuous Q := continuous_matrix fun i j => (E.contDiff_Q i j).continuous
  have hdet : Measurable fun y => (loopBlock (Q y)).det :=
    (hQ.matrix_submatrix _ _).matrix_det.measurable
  have hcol (i : Fin P.L) : Measurable fun y => Q y i.castSucc (Fin.last P.L) :=
    (hQ.matrix_elem _ _).measurable
  have hs : Measurable fun y => schur (Q y) :=
    (hQ.matrix_elem _ _).measurable.sub (measurable_loopPairing hQ hcol hcol)
  have hg : Measurable (E.gauss d (P.sq z)) := by
    unfold GaussForm.gauss
    have hm : Measurable fun y : Fin ((P.sec k).N + (P.sec k).M) → ℝ =>
        ∑ h, y h * E.m h :=
      Finset.measurable_sum _ fun h _ => (measurable_pi_apply h).mul measurable_const
    exact (hdet.pow_const _).mul (Real.measurable_exp.comp
      (hm.neg.sub (measurable_const.mul hs)))
  have hnum : Measurable (numFac P k b d z) := by
    cases b with
    | none => exact measurable_const
    | some c =>
      have hp (w w' : Fin (P.L + 1) → ℝ) : Measurable fun y => loopPair (Q y) w w' :=
        measurable_loopPairing hQ (fun _ => measurable_const) (fun _ => measurable_const)
      have hc (w : Fin (P.L + 1) → ℝ) : Measurable fun y => centerVal (Q y) w :=
        measurable_const.sub (measurable_loopPairing hQ (fun _ => measurable_const) hcol)
      exact (measurable_const.add (measurable_const.mul (hp _ _))).add
        (measurable_const.mul ((hc _).mul (hc _)))
  have he : Measurable (ext P k f) := measurable_mellinZeroExtend _
  have hp : Measurable (fun x : Fin m → ℝ => ∏ i, x i ^ (p i - 1) *
      ((p i - 1).factorial : ℝ)⁻¹) :=
    Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply i).pow_const _).mul measurable_const
  exact hp.mul ((hnum.comp he).mul (hg.comp he))

/-- The optional numerator factor varies continuously with dimension and external square. -/
private theorem continuous_numFac (P : Prob) (k : ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M)))
    (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) :
    Continuous (fun q : ℝ × ℝ => numFac P k b q.1 q.2 y) := by
  cases b with
  | none => exact continuous_const
  | some c =>
    let S := P.sec k
    let Q := (S.form P.L 0).Q y
    let u := toVec P.L (S.var c).u
    let w := toVec P.L (S.var c).v
    change Continuous (fun q : ℝ × ℝ =>
      ((S.var c).a + (S.var c).b * q.2) + q.1 / 2 * loopPair Q u w +
        P.sq q.2 * (centerVal Q u * centerVal Q w))
    unfold Prob.sq
    fun_prop

/-- At positive determinant the density varies continuously in both real parameters. -/
private theorem continuous_labDens (P : Prob) (k : ℕ) {m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (x : Fin m → ℝ)
    (hdet : (loopBlock (((P.sec k).form P.L 0).Q (ext P k f x))).det ≠ 0) :
    Continuous (fun q : ℝ × ℝ => labDens P k f p b q.1 q.2 x) := by
  let S := P.sec k
  let y := ext P k f x
  let Q := (S.form P.L 0).Q y
  have hg : Continuous (fun q : ℝ × ℝ => (S.form P.L q.2).gauss q.1 (P.sq q.2) y) := by
    change Continuous (fun q : ℝ × ℝ => (loopBlock Q).det ^ (-q.1 / 2) *
      Real.exp (-(∑ h, y h * ((S.var h).a + (S.var h).b * q.2)) - P.sq q.2 * schur Q))
    refine (continuous_const.rpow (by fun_prop) (fun _ => Or.inl hdet)).mul ?_
    unfold Prob.sq
    fun_prop
  exact continuous_const.mul ((continuous_numFac P k b y).mul hg)

/-- The real square root of two is an admissible positive dimension. -/
private theorem irr_sqrt_two : Irr (Real.sqrt 2 : ℂ) := by
  intro q hq
  exact irrational_sqrt_two ⟨q, by simpa using (congrArg Complex.re hq).symm⟩

/-- In a dimension `d > 0` that is not rational, the value of the label is its integral, if
the integral converges. -/
theorem val_eq_integral :
  ∀ (P : Prob) (k m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ)
    (d z : ℝ), IsLab P k f p b n → Irr (d : ℂ) → 0 < d → P.Fine d z k →
    (∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) →
    IntegrableOn (labDens P k f p b d z) (orth (Fin m)) →
    P.val d z k n = ((∫ x in orth (Fin m), labDens P k f p b d z x : ℝ) : ℂ) := by
  intro P k m f p b n d z hn _ hd hF hb hi
  let g := f.trans (P.sec k).lines
  have hL := selected_lines hF.1 hb
  have hlift := label_lift hn
  have hoff : Off g n := fun c hc => by
    have he := hlift.off c hc
    omega
  have hr : Set.range g ⊆ Set.range (P.sec k).lines := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hv := (hF.2.val_sub hd hF.1 hL hr hoff).2 (numLift b) hlift
  refine hv.unique ?_
  rw [← integral_complex_ofReal]
  exact (HasVal.of_integrableOn hi.ofReal).congr fun x hx => (label_dens hn hL hx).symm

/-- The limit of the label for `d → 4` and `z → z₀` in `Z` is the integral at `d = 4` and
`z₀`, if the integrands have a common integrable bound. -/
theorem tendsto_val :
  ∀ (P : Prob) (k m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Option (Fin ((P.sec k).N + (P.sec k).M))) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ)
    (Z : Set ℝ) (z₀ : ℝ) (g : (Fin m → ℝ) → ℝ) (l : Filter ℝ), IsLab P k f p b n → z₀ ∈ Z →
    (∀ d z : ℝ, Irr (d : ℂ) → 0 < d → z ∈ Z → P.Fine d z k) →
    (∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) → IntegrableOn g (orth (Fin m)) →
    (∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Z] z₀, ∀ x ∈ orth (Fin m), |labDens P k f p b q.1 q.2 x| ≤ g x) →
    l.IsCountablyGenerated → l ≤ 𝓝 4 → (∀ᶠ d : ℝ in l, Irr d) →
    IntegrableOn (labDens P k f p b 4 z₀) (orth (Fin m)) ∧
    Tendsto (fun q : ℝ × ℝ => P.val q.1 q.2 k n) (l ×ˢ 𝓝[Z] z₀)
      (𝓝 ((∫ x in orth (Fin m), labDens P k f p b 4 z₀ x : ℝ) : ℂ))
 := by
  intro P k m f p b n Z z₀ g l hn hz₀ hF hb hg hbound hl h₄ hI
  let D := fun q : ℝ × ℝ => labDens P k f p b q.1 q.2
  let μ := volume.restrict (orth (Fin m))
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_orth
  have hm (q : ℝ × ℝ) : AEStronglyMeasurable (D q) μ :=
    (measurable_labDens P k f p b q.1 q.2).aestronglyMeasurable
  have hlimit : IntegrableOn (D (4, z₀)) (orth (Fin m)) := by
    obtain ⟨_, ha, _, hc, hd⟩ := eventually_prod_iff.mp hbound
    have he := hd (mem_of_mem_nhds ha) (mem_of_mem_nhdsWithin hz₀ hc)
    refine hg.mono' (hm (4, z₀)) ?_
    filter_upwards [ae_restrict_mem hO] with x hx
    exact Real.norm_eq_abs _ ▸ he x hx
  refine ⟨hlimit, ?_⟩
  have hD : ∀ᶠ q in l ×ˢ 𝓝[Z] z₀, ∀ᵐ x ∂μ, ‖D q x‖ ≤ g x := by
    filter_upwards [hbound.filter_mono (Filter.prod_mono_left _ h₄)] with q hq
    filter_upwards [ae_restrict_mem hO] with x hx
    exact Real.norm_eq_abs _ ▸ hq x hx
  have hL := selected_lines
    (hF (Real.sqrt 2) z₀ irr_sqrt_two (by positivity) hz₀).1 hb
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun q => D q x) (l ×ˢ 𝓝[Z] z₀) (𝓝 (D (4, z₀) x)) := by
    filter_upwards [ae_restrict_mem hO] with x hx
    have hpos := hL.mem_dom (mem_orth.mp hx)
    have hdet : 0 < (loopBlock (((P.sec k).form P.L 0).Q (ext P k f x))).det := hpos
    refine ((continuous_labDens P k f p b x hdet.ne').tendsto (4, z₀)).mono_left ?_
    rw [nhds_prod_eq]
    exact Filter.prod_mono h₄ nhdsWithin_le_nhds
  have hInt := tendsto_integral_filter_of_dominated_convergence g (.of_forall hm) hD hg hpoint
  refine ((Complex.continuous_ofReal.tendsto _).comp hInt).congr' ?_
  have hpos : ∀ᶠ d : ℝ in l, 0 < d := h₄ (lt_mem_nhds (by norm_num))
  have hz : ∀ᶠ z in 𝓝[Z] z₀, z ∈ Z := self_mem_nhdsWithin
  filter_upwards [((hI.and hpos).prod_mk hz), hD] with q hq hdom
  exact (val_eq_integral P k m f p b n q.1 q.2 hn hq.1.1 hq.1.2
    (hF q.1 q.2 hq.1.1 hq.1.2 hq.2) hb (hg.mono' (hm q) hdom)).symm

end

end QED.FourLoop.Ends

end
