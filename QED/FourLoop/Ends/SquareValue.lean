/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.SquareCheck
import all QED.FourLoop.Ends.LabelIntegral
import all QED.FourLoop.Ends.LabelLimit
import all QED.FourLoop.Ends.Circuits
import all QED.FourLoop.Ends.LineCentre
import QED.DimReg.GaussSub

/-!
# Labels with a squared numerator: the value, the integrand and the label

* `val_eq_integral_square` identifies the label value with the integral for positive irrational
  dimension under the family, basis and integrability hypotheses.
* `tendsto_val_square`: the limit of the value under a common integrable bound;
* `squareDens_gauss`, `squareDens_eq`: the integrand in the lines, in any dimension and at `d = 4`;
* `squareNum`, `abs_squareNum_le`, `squareNum_eq`: the factor of the squared numerator at `d = 4`,
  its bound, and the factor as a polynomial in `t`;
* `square_pairing_bounds`: the pairings of the two forms;
* `squareOk_data`, `squareLines_line`, `squareLines_num`, `isSquareLab_of_check`: what the checks
  say about a label;
* `EulerBound`: analytic functions with a common power bound of all `(t d/dt)^n`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-! ### The value as an integral -/

section

variable {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N} {p : Fin m → ℕ}
  {b : Fin ((P.sec k).N + (P.sec k).M)} {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}

/-- The squared numerator has insertion order two at its index and zero elsewhere. -/
private def squareLift {K : ℕ} (b : Fin K) : Fin K → ℕ := Pi.single b 2

/-- The squared numerator has insertion order zero on each selected line. -/
private theorem squareLift_line (h : IsSquareLab P k f p b n) (i : Fin m) :
    squareLift b ((P.sec k).lines (f i)) = 0 := by
  simp [squareLift, Pi.single_eq_of_ne (h.not_line (f i))]

/-- Inserting the numerator twice lifts the powers of a square label. -/
private theorem square_label_lift (h : IsSquareLab P k f p b n) :
    Lift (f.trans (P.sec k).lines) n (squareLift b) := by
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · change 1 ≤ n ((P.sec k).lines (f i)) + (squareLift b ((P.sec k).lines (f i)) : ℤ)
    rw [h.line i, squareLift_line h i, Nat.cast_zero, add_zero]
    exact_mod_cast h.one_le i
  · have hf : ∀ i, (P.sec k).lines (f i) ≠ c := fun i hi => hc ⟨i, hi⟩
    by_cases he : c = b
    · subst c
      simp [squareLift, h.num]
    · simp [squareLift, Pi.single_eq_of_ne he, h.off c hf (Ne.symm he)]

/-- The double insertion gives the factor of the squared numerator on the Gaussian domain. -/
private theorem square_lift_gauss (P : Prob) (k : ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (d z : ℝ) {y : Fin ((P.sec k).N + (P.sec k).M) → ℝ}
    (hy : y ∈ ((P.sec k).form P.L z).dom) :
    insPow (squareLift b) (fun y => (((P.sec k).form P.L z).gauss d (P.sq z) y : ℂ)) y =
      ((squareFac P k b d z y * ((P.sec k).form P.L z).gauss d (P.sq z) y : ℝ) : ℂ) := by
  have hlift : squareLift b = Pi.single b 1 + Pi.single b 1 := by
    rw [← Pi.single_add]
    rfl
  rw [hlift]
  have hb := (P.sec k).form_eq_symProd P.L z b
  simpa only [squareFac, pow_two] using
    insPow_gauss_two (d := d) (s := P.sq z) ((P.sec k).form_symm P.L z) hb hb hy

/-- On the orthant, the lifted density equals the real square density cast to complex numbers. -/
private theorem square_label_dens (h : IsSquareLab P k f p b n) {d z : ℝ}
    (hL : ((P.sec k).form P.L z).Lines (f.trans (P.sec k).lines) (P.sq z))
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    ((P.sec k).form P.L z).dens (f.trans (P.sec k).lines) d (P.sq z) n (squareLift b) x =
      (squareDens P k f p b d z x : ℂ) := by
  rw [GaussForm.dens, square_lift_gauss P k b d z (hL.mem_dom (mem_orth.mp hx))]
  simp only [squareDens, ext, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  let c := (P.sec k).lines (f i)
  change (x i : ℂ) ^ (n c + (squareLift b c : ℤ) - 1) *
      (Complex.Gamma (n c + (squareLift b c : ℂ)))⁻¹ = _
  have hz : (p i : ℤ) - 1 = ((p i - 1 : ℕ) : ℤ) := by
    have hp := h.one_le i
    omega
  have hc : (p i : ℂ) = ((p i - 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (h.one_le i)).symm
  rw [show n c = p i from h.line i,
    show squareLift b c = 0 from squareLift_line h i]
  simp only [Nat.cast_zero, add_zero, Int.cast_natCast, hz, zpow_natCast, hc,
    Complex.Gamma_nat_eq_factorial, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- In a positive irrational dimension, the label value is the integral under the stated
family, basis and integrability hypotheses. -/
theorem val_eq_integral_square :
  ∀ (P : Prob) (k m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ)
    (d z : ℝ), IsSquareLab P k f p b n → Irr (d : ℂ) → 0 < d → P.Fine d z k →
    (∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) →
    IntegrableOn (squareDens P k f p b d z) (orth (Fin m)) →
    P.val d z k n = ((∫ x in orth (Fin m), squareDens P k f p b d z x : ℝ) : ℂ) := by
  intro P k m f p b n d z hn _ hd hF hb hi
  let g := f.trans (P.sec k).lines
  have hL := selected_lines hF.1 hb
  have hlift := square_label_lift hn
  have hoff : Off g n := fun c hc => by
    have he := hlift.off c hc
    omega
  have hr : Set.range g ⊆ Set.range (P.sec k).lines := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hv := (hF.2.val_sub hd hF.1 hL hr hoff).2 (squareLift b) hlift
  refine hv.unique ?_
  rw [← integral_complex_ofReal]
  exact (HasVal.of_integrableOn hi.ofReal).congr fun x hx => (square_label_dens hn hL hx).symm

/-- The square density is the ordinary line density multiplied by the squared numerator factor. -/
private theorem square_dens_factor (P : Prob) (k : ℕ) {m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (d z : ℝ) : squareDens P k f p b d z =
      fun x => squareFac P k b d z (ext P k f x) * labDens P k f p none d z x := by
  funext x
  simp only [squareDens, labDens, numFac, one_mul]
  exact mul_left_comm _ _ _

/-- The squared numerator factor is measurable in the Gaussian parameters. -/
private theorem measurable_squareFac (P : Prob) (k : ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (d z : ℝ) : Measurable (squareFac P k b d z) := by
  let E := (P.sec k).form P.L z
  have hQ : Continuous E.Q := continuous_matrix fun i j => (E.contDiff_Q i j).continuous
  have hcol (i : Fin P.L) : Measurable fun y => E.Q y i.castSucc (Fin.last P.L) :=
    (hQ.matrix_elem _ _).measurable
  have hp (v w : Fin (P.L + 1) → ℝ) : Measurable fun y => loopPair (E.Q y) v w :=
    measurable_loopPairing hQ (fun _ => measurable_const) (fun _ => measurable_const)
  have hc (v : Fin (P.L + 1) → ℝ) : Measurable fun y => centerVal (E.Q y) v :=
    measurable_const.sub (measurable_loopPairing hQ (fun _ => measurable_const) hcol)
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  change Measurable fun y =>
    E.insFac d (P.sq z) (E.m b) v w y ^ 2 + E.insCross d (P.sq z) v w v w y
  simp only [insFac, insCross]
  fun_prop

/-- At fixed dimension and external square, the square density is measurable in the lines. -/
private theorem measurable_squareDens (P : Prob) (k : ℕ) {m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (d z : ℝ) : Measurable (squareDens P k f p b d z) := by
  simp_rw [square_dens_factor]
  exact ((measurable_squareFac P k b d z).comp (measurable_mellinZeroExtend _)).mul
    (measurable_labDens P k f p none d z)

/-- At fixed Gaussian parameters, the squared numerator factor is continuous in dimension and
external square. -/
private theorem continuous_squareFac (P : Prob) (k : ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) :
    Continuous (fun q : ℝ × ℝ => squareFac P k b q.1 q.2 y) := by
  have hQ (z : ℝ) : ((P.sec k).form P.L z).Q y = ((P.sec k).form P.L 0).Q y := rfl
  simp only [squareFac, insFac, insCross, Sec.form_m, hQ, Prob.sq]
  fun_prop

/-- At nonzero loop determinant, the square density is continuous in dimension and external
square. -/
private theorem continuous_squareDens (P : Prob) (k : ℕ) {m : ℕ}
    (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ) (b : Fin ((P.sec k).N + (P.sec k).M))
    (x : Fin m → ℝ) (hdet : (loopBlock (((P.sec k).form P.L 0).Q (ext P k f x))).det ≠ 0) :
    Continuous (fun q : ℝ × ℝ => squareDens P k f p b q.1 q.2 x) := by
  simp_rw [square_dens_factor]
  exact (continuous_squareFac P k b (ext P k f x)).mul
    (continuous_labDens P k f p none x hdet)

/-- A common integrable bound gives the limit of the value as the integral at `(4, z₀)`. -/
theorem tendsto_val_square :
  ∀ (P : Prob) (k m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ)
    (Z : Set ℝ) (z₀ : ℝ) (g : (Fin m → ℝ) → ℝ) (l : Filter ℝ), IsSquareLab P k f p b n → z₀ ∈ Z →
    (∀ d z : ℝ, Irr (d : ℂ) → 0 < d → z ∈ Z → P.Fine d z k) →
    (∃ q, IsBase (loopPart (P.vecs k ∘ f)) q) → IntegrableOn g (orth (Fin m)) →
    (∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Z] z₀, ∀ x ∈ orth (Fin m),
      |squareDens P k f p b q.1 q.2 x| ≤ g x) →
    l.IsCountablyGenerated → l ≤ 𝓝 4 → (∀ᶠ d : ℝ in l, Irr d) →
    IntegrableOn (squareDens P k f p b 4 z₀) (orth (Fin m)) ∧
    Tendsto (fun q : ℝ × ℝ => P.val q.1 q.2 k n) (l ×ˢ 𝓝[Z] z₀)
      (𝓝 ((∫ x in orth (Fin m), squareDens P k f p b 4 z₀ x : ℝ) : ℂ)) := by
  intro P k m f p b n Z z₀ g l hn hz₀ hF hb hg hbound hl h₄ hI
  let D := fun q : ℝ × ℝ => squareDens P k f p b q.1 q.2
  let μ := volume.restrict (orth (Fin m))
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_orth
  have hm (q : ℝ × ℝ) : AEStronglyMeasurable (D q) μ :=
    (measurable_squareDens P k f p b q.1 q.2).aestronglyMeasurable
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
  have hL := selected_lines (hF (Real.sqrt 2) z₀ irr_sqrt_two (by positivity) hz₀).1 hb
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun q => D q x) (l ×ˢ 𝓝[Z] z₀) (𝓝 (D (4, z₀) x)) := by
    filter_upwards [ae_restrict_mem hO] with x hx
    have hdet : 0 < (loopBlock (((P.sec k).form P.L 0).Q (ext P k f x))).det :=
      hL.mem_dom (mem_orth.mp hx)
    refine ((continuous_squareDens P k f p b x hdet.ne').tendsto (4, z₀)).mono_left ?_
    rw [nhds_prod_eq]
    exact Filter.prod_mono h₄ nhdsWithin_le_nhds
  have hInt := tendsto_integral_filter_of_dominated_convergence g (.of_forall hm) hD hg hpoint
  refine ((Complex.continuous_ofReal.tendsto _).comp hInt).congr' ?_
  have hpos : ∀ᶠ d : ℝ in l, 0 < d := h₄ (lt_mem_nhds (by norm_num))
  have hz : ∀ᶠ z in 𝓝[Z] z₀, z ∈ Z := self_mem_nhdsWithin
  filter_upwards [((hI.and hpos).prod_mk hz), hD] with q hq hdom
  exact (val_eq_integral_square P k m f p b n q.1 q.2 hn hq.1.1 hq.1.2
    (hF q.1 q.2 hq.1.1 hq.1.2 hq.2) hb (hg.mono' (hm q) hdom)).symm

end

/-! ### The integrand in the lines -/

/-- The factor of the square of the numerator `v ⬝ w` at `d = 4` and the external square `s`. -/
def squareNum {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (v w : Fin (L + 1) → ℝ) (s : ℝ) :
    ℝ :=
  (2 * loopPair Q v w + s * (centerVal Q v * centerVal Q w)) ^ 2 +
    (loopPair Q v v * loopPair Q w w + loopPair Q v w ^ 2) +
    s / 2 * (loopPair Q v v * centerVal Q w ^ 2 + loopPair Q w w * centerVal Q v ^ 2 +
      (loopPair Q v w + loopPair Q w v) * (centerVal Q v * centerVal Q w))

/-- The integrand of a squared numerator at the external square `t - 1`, in any dimension: the
weight of the lines, the factor of the numerator, and the exponential. -/
theorem squareDens_gauss (P : Prob) (k : ℕ) {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (d t : ℝ) (x : Fin m → ℝ) (hs₀ : P.s₀ = 0)
    (hs₁ : P.s₁ = -1) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    squareDens P k f p b d (1 - t) x =
      (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) *
        (loopBlock (lineQ (P.vecs k ∘ f) x)).det ^ (-d / 2) *
        squareFac P k b d (1 - t) (ext P k f x) *
        Real.exp (-(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x)) -
          t * schur (lineQ (P.vecs k ∘ f) x)) := by
  have hsq : P.sq (1 - t) = t - 1 := by rw [Prob.sq, hs₀, hs₁]; ring
  have he : -(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x)) -
      t * schur (lineQ (P.vecs k ∘ f) x) =
      -mass (P.vecs k ∘ f) x - (t - 1) * schur (lineQ (P.vecs k ∘ f) x) := by ring
  rw [squareDens, gauss, hsq, label_form f _ x hl, label_mass f _ x hm, he]
  ring

/-- **The integrand** of a label with a squared numerator, in the lines. -/
theorem squareDens_eq (P : Prob) (k : ℕ) {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (t : ℝ) (x : Fin m → ℝ) (hs₀ : P.s₀ = 0)
    (hs₁ : P.s₁ = -1) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2)
    (ha : ((P.sec k).var b).a = 0) (hb : ((P.sec k).var b).b = 0) :
    squareDens P k f p b 4 (1 - t) x = wgt (P.vecs k ∘ f) p x *
      squareNum (lineQ (P.vecs k ∘ f) x) (toVec P.L ((P.sec k).var b).u)
        (toVec P.L ((P.sec k).var b).v) (t - 1) *
      Real.exp (-(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x)) -
        t * schur (lineQ (P.vecs k ∘ f) x)) := by
  have hsq : P.sq (1 - t) = t - 1 := by rw [Prob.sq, hs₀, hs₁]; ring
  have hD : (-4 : ℝ) / 2 = -2 := by norm_num
  rw [squareDens_gauss P k f p b 4 t x hs₀ hs₁ hl hm, hD, wgt, squareFac]
  rw [insFac, insCross, hsq, label_form f _ x hl, Sec.form_m, ha, hb, squareNum]
  push_cast
  ring

/-- **The bound of the factor.** Let `V` and `W` bound the square roots of the pairings of the two
forms with themselves, and let `V √T`, `W √T` bound their values at the centre. -/
theorem abs_squareNum_le {L : ℕ} {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    {v w : Fin (L + 1) → ℝ} {V W T : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hv₀ : 0 ≤ loopPair Q v v) (hw₀ : 0 ≤ loopPair Q w w) (hv : loopPair Q v v ≤ V ^ 2)
    (hw : loopPair Q w w ≤ W ^ 2) (hvw : |loopPair Q v w| ≤ V * W)
    (hwv : |loopPair Q w v| ≤ V * W) (hcv : centerVal Q v ^ 2 ≤ V ^ 2 * T)
    (hcw : centerVal Q w ^ 2 ≤ W ^ 2 * T) (s : ℝ) :
    |squareNum Q v w s| ≤ (V * W) ^ 2 * (6 + 6 * (|s| * T) + (|s| * T) ^ 2) := by
  have hVW : 0 ≤ V * W := mul_nonneg hV hW
  have hs := abs_nonneg s
  have hc : |centerVal Q v * centerVal Q w| ≤ V * W * T := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hVW hT)
    calc (centerVal Q v * centerVal Q w) ^ 2 = centerVal Q v ^ 2 * centerVal Q w ^ 2 := by ring
      _ ≤ (V ^ 2 * T) * (W ^ 2 * T) := mul_le_mul hcv hcw (sq_nonneg _) (by positivity)
      _ = (V * W * T) ^ 2 := by ring
  have h₁ : |2 * loopPair Q v w + s * (centerVal Q v * centerVal Q w)| ≤
      V * W * (2 + |s| * T) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith only [hvw, mul_le_mul_of_nonneg_left hc hs]
  have h₁' : (2 * loopPair Q v w + s * (centerVal Q v * centerVal Q w)) ^ 2 ≤
      (V * W * (2 + |s| * T)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂ : loopPair Q v v * loopPair Q w w ≤ (V * W) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hv hw hw₀ (sq_nonneg _)
  have h₃ : |loopPair Q v w ^ 2| ≤ (V * W) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hvw 2
  have h₄ : loopPair Q v v * centerVal Q w ^ 2 ≤ (V * W) ^ 2 * T :=
    (mul_le_mul hv hcw (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h₅ : loopPair Q w w * centerVal Q v ^ 2 ≤ (V * W) ^ 2 * T :=
    (mul_le_mul hw hcv (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h₆ : |(loopPair Q v w + loopPair Q w v) * (centerVal Q v * centerVal Q w)| ≤
      2 * ((V * W) ^ 2 * T) := by
    rw [abs_mul]
    refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add hvw hwv)) hc (abs_nonneg _)
      (add_nonneg hVW hVW)).trans_eq ?_
    ring
  have h₇ : |loopPair Q v v * centerVal Q w ^ 2 + loopPair Q w w * centerVal Q v ^ 2 +
      (loopPair Q v w + loopPair Q w v) * (centerVal Q v * centerVal Q w)| ≤
      4 * ((V * W) ^ 2 * T) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hv₀ (sq_nonneg _)) (mul_nonneg hw₀ (sq_nonneg _)))]
    linarith
  rw [squareNum]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_of_nonneg (sq_nonneg _), abs_mul (s / 2), abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h₈ := (abs_add_le (loopPair Q v v * loopPair Q w w) (loopPair Q v w ^ 2)).trans
    (add_le_add ((abs_of_nonneg (mul_nonneg hv₀ hw₀)).trans_le h₂) h₃)
  have h₉ := mul_le_mul_of_nonneg_left h₇ (div_nonneg hs two_pos.le)
  calc _ ≤ (V * W * (2 + |s| * T)) ^ 2 + ((V * W) ^ 2 + (V * W) ^ 2) +
        |s| / 2 * (4 * ((V * W) ^ 2 * T)) := add_le_add (add_le_add h₁' h₈) h₉
    _ = _ := by ring

/-- The factor as a polynomial of degree two in `t`, where the external square is `t - 1`. The
coefficients are combinations of the values at `t = 0, 1, 2`. -/
theorem squareNum_eq {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (v w : Fin (L + 1) → ℝ)
    (t : ℝ) :
    squareNum Q v w (t - 1) = squareNum Q v w (-1) +
      t * ((4 * squareNum Q v w 0 - squareNum Q v w 1 - 3 * squareNum Q v w (-1)) / 2) +
      t ^ 2 * ((squareNum Q v w 1 + squareNum Q v w (-1) - 2 * squareNum Q v w 0) / 2) := by
  simp only [squareNum]
  ring

/-- The pairings of two forms without external momentum: with `V`, `W` the square roots of the
self-pairings and `S` the mass minus the Schur complement, the mixed pairings are at most `V W`,
and the values at the centre are at most `V √S` and `W √S`. -/
theorem square_pairing_bounds {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ} {x : Fin m → ℝ}
    {v w : Fin (L + 1) → ℝ} (hp : (loopBlock (lineQ u x)).PosDef) (hv : v (Fin.last L) = 0)
    (hw : w (Fin.last L) = 0) (hS : 0 ≤ mass u x - schur (lineQ u x)) :
    let Q := lineQ u x
    let V := √(loopPair Q v v)
    let W := √(loopPair Q w w)
    let S := mass u x - schur Q
    0 ≤ loopPair Q v v ∧ 0 ≤ loopPair Q w w ∧ loopPair Q v v ≤ V ^ 2 ∧
      loopPair Q w w ≤ W ^ 2 ∧ |loopPair Q v w| ≤ V * W ∧ |loopPair Q w v| ≤ V * W ∧
      centerVal Q v ^ 2 ≤ V ^ 2 * S ∧ centerVal Q w ^ 2 ≤ W ^ 2 * S := by
  intro Q V W S
  have hsym : Q.IsSymm := isSymm_sum_vecMulVec u x
  have h₁ : 0 ≤ loopPair Q v v := loopPair_self_nonneg hp v
  have h₂ : 0 ≤ loopPair Q w w := loopPair_self_nonneg hp w
  have hsq : ∀ y : Fin (L + 1) → ℝ, y (Fin.last L) = 0 → 0 ≤ loopPair Q y y →
      centerVal Q y ^ 2 ≤ √(loopPair Q y y) ^ 2 * S := by
    intro y hy hy0
    have h := abs_BB_le_mass_gap u x y y hp hy hy hS
    rw [BB, ← pow_two, abs_of_nonneg (sq_nonneg _), ← pow_two] at h
    exact h
  refine ⟨h₁, h₂, (Real.sq_sqrt h₁).ge, (Real.sq_sqrt h₂).ge, abs_loopPair_le hsym hp v w,
    ?_, hsq v hv h₁, hsq w hw h₂⟩
  rw [mul_comm V]
  exact abs_loopPair_le hsym hp w v

/-! ### The label -/

/-- A label that passes the check on the mass shell has a numerator, and it passes the check of
the lines, the two checks of the circuits of the forms and the check of the powers. -/
theorem squareOk_data {S : Sec} {L R κ : ℕ} {e : Lab} (h : squareOk S L R κ e = true) :
    ∃ b, e.b = some b ∧ squareLines S L κ b = true ∧
      circOk S L (2 * e.den) (S.var b).u e.cv = true ∧
      circOk S L (2 * e.den) (S.var b).v e.cw = true ∧ (e.cert S L κ).ok L R = true := by
  cases he : e.b with
  | none => simp [squareOk, he] at h
  | some b =>
    simp only [squareOk, he, Bool.and_eq_true] at h
    exact ⟨b, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The check of the lines gives that the digit of each line is at least `6` and that its constant
is the square of its external component. -/
theorem squareLines_line {S : Sec} {L κ b : ℕ} (h : squareLines S L κ b = true) (i : Fin S.N) :
    6 ≤ dgt κ i ∧ (S.var i).a = (S.var i).u.getD L 0 ^ 2 := by
  simp only [squareLines, Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.1 i (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  rcases hi.2 with ⟨ha, hu⟩ | ha
  · rw [ha, hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · simpa [pow_two] using ha

/-- The check of the lines gives the number of the numerator, the digits of the numerators, and
that the numerator has no constant and no external momentum. -/
theorem squareLines_num {S : Sec} {L κ b : ℕ} (h : squareLines S L κ b = true) :
    S.N ≤ b ∧ b < S.N + S.M ∧ dgt κ b = 4 ∧ (∀ a < S.M, S.N + a ≠ b → dgt κ (S.N + a) = 6) ∧
      (S.var b).a = 0 ∧ (S.var b).u.getD L 0 = 0 ∧ (S.var b).v.getD L 0 = 0 := by
  simp only [squareLines, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨_, ⟨⟨⟨⟨hN, hK⟩, hd⟩, ha⟩, hu⟩, hv⟩ := h
  have hdig : ∀ a < S.M, dgt κ (S.N + a) = if S.N + a = b then 4 else 6 := fun a haM => by
    have := List.all_eq_true.mp hd a (List.mem_range.mpr haM)
    simpa [Nat.beq_eq, Bool.cond_eq_ite] using this
  refine ⟨hN, hK, ?_, fun a haM hab => ?_, ha, hu, hv⟩
  · have h4 := hdig (b - S.N) (by omega)
    simpa only [Nat.add_sub_of_le hN, ite_true] using h4
  · simpa only [hab, ite_false] using hdig a haM

/-- A packed label whose lines pass the check has the powers of a label with a squared
numerator. -/
theorem isSquareLab_of_check {P : Prob} {k κ b : ℕ} (h : squareLines (P.sec k) P.L κ b = true)
    (B : Fin ((P.sec k).N + (P.sec k).M)) (hB : (B : ℕ) = b) :
    IsSquareLab P k (lineEmb (P.sec k) κ) (fun i => dgt κ (lineEmb (P.sec k) κ i) - 6) B
      (idx _ κ) := by
  classical
  obtain ⟨hN, hK, h4, h6', _⟩ := squareLines_num h
  have hpos (j : Fin (selected (P.sec k) κ).length) : 6 < dgt κ (lineEmb (P.sec k) κ j) :=
    (selected_iff _).1 ⟨j, rfl⟩
  refine ⟨fun j => ?_, fun j => ?_, ?_, fun i => ?_, fun i hline hnum => ?_⟩
  · have := hpos j
    omega
  · change (dgt κ (lineEmb (P.sec k) κ j) : ℤ) - 6 =
      ((dgt κ (lineEmb (P.sec k) κ j) - 6 : ℕ) : ℤ)
    have := hpos j
    omega
  · simp [idx, hB, h4]
  · intro hi
    have hlt : (B : ℕ) < (P.sec k).N := (mem_range_lines (S := P.sec k)).1 ⟨i, hi⟩
    omega
  · by_cases hi : (i : ℕ) < (P.sec k).N
    · obtain ⟨j, hj⟩ := (mem_range_lines (S := P.sec k)).2 hi
      have hp : ¬6 < dgt κ j := fun hp => by
        obtain ⟨a, ha⟩ := (selected_iff j).2 hp
        exact hline a (ha ▸ hj)
      have h6 := (squareLines_line h j).1
      change (dgt κ i : ℤ) - 6 = 0
      have hj' : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      rw [← hj']
      omega
    · have hne : (i : ℕ) ≠ b := fun he => hnum (Fin.ext (hB.trans he.symm))
      have h6 := h6' (i - (P.sec k).N) (by have := i.isLt; omega) (by omega)
      rw [show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i by omega] at h6
      simp [idx, h6]

/-! ### The operator `t d/dt` -/

/-- On the set `s` the function `F` is analytic, and all `(t d/dt)^n F` are at most a constant
times `t ^ c`. -/
def EulerBound (s : Set ℝ) (c : ℝ) (F : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ F s ∧ ∀ n : ℕ, ∃ C, ∀ t ∈ s, |theta^[n] F t| ≤ C * t ^ c

/-- The operator `t d/dt` keeps analytic functions analytic. -/
private theorem analytic_theta {F : ℝ → ℝ} {s : Set ℝ} (hF : AnalyticOnNhd ℝ F s) :
    AnalyticOnNhd ℝ (theta F) s :=
  fun t ht => analyticAt_id.mul ((hF t ht).deriv)

/-- Functions that agree on an open set have the same powers of `t d/dt` there. -/
private theorem theta_congr_on {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h : Set.EqOn F G s)
    (n : ℕ) :
    Set.EqOn (theta^[n] F) (theta^[n] G) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t ht
    simp only [Function.iterate_succ_apply']
    change t * deriv (theta^[n] F) t = t * deriv (theta^[n] G) t
    rw [(ih.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

/-- The powers of `t d/dt` of a sum of analytic functions on an open set. -/
theorem theta_add_on {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hF : AnalyticOnNhd ℝ F s)
    (hG : AnalyticOnNhd ℝ G s) (n : ℕ) :
    Set.EqOn (theta^[n] fun t => F t + G t) (fun t => theta^[n] F t + theta^[n] G t) s := by
  have han : ∀ (H : ℝ → ℝ), AnalyticOnNhd ℝ H s → ∀ n : ℕ, AnalyticOnNhd ℝ (theta^[n] H) s := by
    intro H hH n
    induction n with
    | zero => exact hH
    | succ n ih => rw [Function.iterate_succ_apply']; exact analytic_theta ih
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    simp only [Function.iterate_succ_apply']
    change t * deriv (theta^[n] fun t => F t + G t) t =
      t * deriv (theta^[n] F) t + t * deriv (theta^[n] G) t
    rw [(ih.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq,
      deriv_fun_add (han F hF n t ht).differentiableAt (han G hG n t ht).differentiableAt, mul_add]

/-- The bounds of two functions add. -/
theorem EulerBound.add {s : Set ℝ} {c : ℝ} {F G : ℝ → ℝ} (hs : IsOpen s)
    (hF : EulerBound s c F) (hG : EulerBound s c G) : EulerBound s c (fun t => F t + G t) := by
  refine ⟨hF.1.add hG.1, fun n => ?_⟩
  obtain ⟨CF, hCF⟩ := hF.2 n
  obtain ⟨CG, hCG⟩ := hG.2 n
  refine ⟨CF + CG, fun t ht => ?_⟩
  rw [theta_add_on hs hF.1 hG.1 n ht, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hCF t ht) (hCG t ht))

/-- The operator `t d/dt` keeps the bound. -/
private theorem EulerBound.step {s : Set ℝ} {c : ℝ} {F : ℝ → ℝ} (hF : EulerBound s c F) :
    EulerBound s c (theta F) := by
  refine ⟨analytic_theta hF.1, fun n => ?_⟩
  simpa only [Function.iterate_succ_apply] using hF.2 (n + 1)

/-- Multiplication by `t` raises the exponent of the bound by one. -/
theorem EulerBound.mul_id {s : Set ℝ} {c : ℝ} {F : ℝ → ℝ} (hs : IsOpen s) (hp : ∀ t ∈ s, 0 < t)
    (hF : EulerBound s c F) : EulerBound s (c + 1) (fun t => t * F t) := by
  refine ⟨fun t ht => analyticAt_id.mul (hF.1 t ht), fun n => ?_⟩
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := hF.2 0
    refine ⟨C, fun t ht => ?_⟩
    have ht₀ : 0 < t := hp t ht
    simp only [Function.iterate_zero, id_eq] at hC ⊢
    rw [abs_mul, abs_of_pos ht₀, Real.rpow_add ht₀, Real.rpow_one, ← mul_assoc, mul_comm t]
    exact mul_le_mul_of_nonneg_right (hC t ht) ht₀.le
  | succ n ih =>
    have he : Set.EqOn (theta (fun t => t * F t)) (fun t => t * (F t + theta F t)) s := by
      intro t ht
      change t * deriv (id * F) t = _
      rw [deriv_mul differentiableAt_id (hF.1 t ht).differentiableAt]
      simp [theta]
    obtain ⟨C, hC⟩ := ih (hF.add hs hF.step)
    refine ⟨C, fun t ht => ?_⟩
    rw [Function.iterate_succ_apply, theta_congr_on hs he n ht]
    exact hC t ht

end

end QED.FourLoop.Ends

end
