/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Cone
public import QED.FourLoop.Shares.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Euclidean value of the dressed integrands

On the imaginary axis the self-energy integrand is `q(K) · rest`, whose angular average is the
radial kernel. The vertex integrand is minus its derivative in `z = -w`, and so is its average.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
noncomputable section

variable {q : ℂ → ℂ} {m w z K c : ℝ} {R : ℝ → ℝ}

/-- The `z`-derivative of the rest matrix element. -/
def restD (m z K : ℝ) (k : ℂ) : ℂ :=
  (-K+2*k^2)/(gap m z K+2*z*k)-
    (-3*m*K-K*z+3*K*k+2*z*k^2)*(-2*z+2*k)/(gap m z K+2*z*k)^2

theorem axis_ne (ha : 0 < gap m z K) (t : ℝ) :
    (gap m z K:ℂ)+2*z*(Complex.I*((√K*Real.cos t:ℝ):ℂ)) ≠ 0 := by
  intro hh
  have := congrArg Complex.re hh
  simp at this
  exact ha.ne' this

theorem rest_deriv {k : ℂ} (h : (gap m z K:ℂ)+2*z*k ≠ 0) :
    HasDerivAt (fun z => rest m z K k) (restD m z K k) z := by
  have hz : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt (fun z : ℝ => (gap m z K:ℂ)+2*z*k) (-2*z+2*k) z := by
    have := ((gap_deriv m z K).ofReal_comp).add ((hz.const_mul 2).mul_const k)
    refine this.congr_deriv ?_
    push_cast
    ring
  have hn : HasDerivAt (fun z : ℝ => -3*(m:ℂ)*K-K*z+3*K*k+2*z*k^2) (-K+2*k^2) z := by
    have := (((hasDerivAt_const z (-3*(m:ℂ)*K)).sub (hz.const_mul (K:ℂ))).add_const (3*K*k)).add
      ((hz.const_mul 2).mul_const (k^2))
    refine this.congr_deriv ?_
    ring
  refine (hn.div hg h).congr_deriv ?_
  rw [restD]
  field_simp

theorem rest_self {x : Fin 4 → ℝ} (hK : K = ∑ i, x i^2) :
    selfRest q m w (Complex.I*x 0) (Fin.tail x) = q K*rest m (-w) K (Complex.I*x 0) := by
  have hv : virt (Complex.I*x 0) (Fin.tail x) = K := by
    rw [hK,Fin.sum_univ_succ,virt]
    push_cast
    rw [mul_pow,Complex.I_sq]
    simp [Fin.tail]
  rw [selfRest,eden,hv,topAt,rest,gap,div_eq_mul_inv]
  push_cast
  congr 2
  · ring
  · congr 1
    ring

theorem rest_vert {x : Fin 4 → ℝ} (hK : K = ∑ i, x i^2) :
    vertRest q m w (Complex.I*x 0) (Fin.tail x) = -(q K*restD m (-w) K (Complex.I*x 0)) := by
  have hv : virt (Complex.I*x 0) (Fin.tail x) = K := by
    rw [hK,Fin.sum_univ_succ,virt]
    push_cast
    rw [mul_pow,Complex.I_sq]
    simp [Fin.tail]
  have hd : (K:ℂ)+m^2-w^2-2*w*(Complex.I*x 0) =
      (gap m (-w) K:ℂ)+2*((-w:ℝ):ℂ)*(Complex.I*x 0) := by
    rw [gap]
    push_cast
    ring
  rw [vertRest,eden,hv,topAt,restD,hd]
  generalize (gap m (-w) K:ℂ)+2*((-w:ℝ):ℂ)*(Complex.I*x 0) = d
  push_cast
  ring

/-! ### Angular average of the derivative -/

theorem angular_deriv (hm : 0 < m) (h1 : -m < z) (h2 : z < -(m/2)) (hK : 0 < K) :
    ∫ t in (0:ℝ)..Real.pi, (Real.sin t^2) • restD m z K (Complex.I*((√K*Real.cos t:ℝ):ℂ)) =
      ((Real.pi*kappaD m z K:ℝ):ℂ) := by
  have hn (y : ℝ) (hy : y ∈ Icc (-m) (-(m/2))) : Near m y := ⟨hm,hy.1,hy.2⟩
  have hg (y : ℝ) (hy : y ∈ Icc (-m) (-(m/2))) : 0 < gap m y K := hK.trans_le ((hn y hy).wide K)
  let F := fun (y t : ℝ) => (Real.sin t^2) • rest m y K (Complex.I*((√K*Real.cos t:ℝ):ℂ))
  let F' := fun (y t : ℝ) => (Real.sin t^2) • restD m y K (Complex.I*((√K*Real.cos t:ℝ):ℂ))
  have hc : ContinuousOn (Function.uncurry F') (Icc (-m) (-(m/2)) ×ˢ univ) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hne := axis_ne (m:=m) (hg p.1 hp.1) p.2
    have hd : Continuous fun p : ℝ × ℝ =>
        (gap m p.1 K:ℂ)+2*p.1*(Complex.I*((√K*Real.cos p.2:ℝ):ℂ)) := by
      unfold gap
      fun_prop
    have hs : Continuous fun p : ℝ × ℝ => (Real.sin p.2)^2 := by fun_prop
    refine hs.continuousAt.smul (ContinuousAt.sub (ContinuousAt.div ?_ hd.continuousAt hne)
      (ContinuousAt.div ?_ (hd.pow 2).continuousAt (pow_ne_zero 2 hne)))
    · exact Continuous.continuousAt (by fun_prop)
    · exact Continuous.continuousAt (by fun_prop)
  have hF (y : ℝ) (hy : y ∈ Icc (-m) (-(m/2))) : Continuous (F y) := by
    have hs : Continuous fun t : ℝ => (Real.sin t)^2 := by fun_prop
    refine hs.smul (Continuous.div (by fun_prop) (by fun_prop) fun t => axis_ne (hg y hy) t)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=Real.pi)))
    |>.exists_bound_of_continuousOn (hc.mono (prod_mono_right (subset_univ _)))
  have hz : z ∈ Icc (-m) (-(m/2)) := ⟨h1.le,h2.le⟩
  have hsub : uIoc (0:ℝ) Real.pi ⊆ Icc 0 Real.pi := by
    rw [uIoc_of_le Real.pi_pos.le]
    exact Ioc_subset_Icc_self
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=F) (F':=F') (x₀:=z) (a:=0) (b:=Real.pi) (bound:=fun _ => C) (Icc_mem_nhds h1 h2)
    (by filter_upwards [Icc_mem_nhds h1 h2] with y hy using (hF y hy).aestronglyMeasurable)
    ((hF z hz).intervalIntegrable _ _)
    (by
      have : Continuous (F' z) := by
        have := hc.comp_continuous (f:=fun t : ℝ => (z,t)) (by fun_prop) fun t => ⟨hz,mem_univ _⟩
        exact this
      exact this.aestronglyMeasurable)
    (.of_forall fun t ht y hy => hC (y,t) ⟨hy,hsub ht⟩) (by simp)
    (.of_forall fun t _ y hy =>
      (rest_deriv (axis_ne (hg y hy) t)).const_smul (Real.sin t^2))).2
  have he : (fun y => ∫ t in (0:ℝ)..Real.pi, F y t) =ᶠ[𝓝 z]
      fun y => ((Real.pi*kappa m y K:ℝ):ℂ) := by
    filter_upwards [Icc_mem_nhds h1 h2] with y hy
    exact angular (hg y hy) (hn y hy).ne hK
  exact hd.unique (((((kappa_deriv (hn z hz).ne hK).const_mul
    Real.pi).ofReal_comp)).congr_of_eventuallyEq he)

/-! ### The radial integral -/

theorem radial_square (f : ℝ → ℂ) :
    ∫ r in Ioi (0:ℝ), r^3 • f (r^2) = (1/2:ℝ) • ∫ K in Ioi (0:ℝ), K • f K := by
  have h := integral_comp_rpow_Ioi_of_pos (g:=fun K => K • f K) (p:=2) (by norm_num)
  rw [← h,← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  simp only [smul_smul]
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,show r^(2:ℝ) = r^2 by
    exact_mod_cast Real.rpow_natCast r 2]
  congr 1
  ring

theorem tail_split (x : Fin 4 → ℝ) : ∑ i, x i^2 = x 0^2+spaceSq x := Fin.sum_univ_succ _

/-- The four-dimensional integral of a function with a known angular average. -/
theorem average_four {G : ℝ → ℂ → ℂ} {κ : ℝ → ℂ} (hG : Measurable (Function.uncurry G))
    (hi : Integrable fun x : Fin 4 → ℝ => G (∑ i, x i^2) (Complex.I*x 0))
    (ha : ∀ K > 0, ∫ t in (0:ℝ)..Real.pi, (Real.sin t^2) • G K (Complex.I*((√K*Real.cos t:ℝ):ℂ)) =
      (Real.pi:ℂ)*κ K) :
    ∫ x : Fin 4 → ℝ, G (∑ i, x i^2) (Complex.I*x 0) =
      ((2*Real.pi^2:ℝ):ℂ) * ∫ K in Ioi (0:ℝ), (K:ℂ)*κ K := by
  have h := polar_four (g:=fun a s => G (a^2+s) (Complex.I*a)) (by
      refine hG.comp (f:=fun p : ℝ × ℝ => (p.1^2+p.2,Complex.I*p.1)) ?_
      fun_prop) (by simpa only [tail_split] using hi)
  simp only [← tail_split] at h
  rw [h]
  have e : ∫ r in Ioi (0:ℝ), r^3 • ∫ t in (0:ℝ)..Real.pi, (Real.sin t^2) •
      G ((r*Real.cos t)^2+r^2*Real.sin t^2) (Complex.I*((r*Real.cos t:ℝ):ℂ)) =
      ∫ r in Ioi (0:ℝ), r^3 • ((Real.pi:ℂ)*κ (r^2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    have hx := ha (r^2) (by positivity)
    rw [Real.sqrt_sq hr'.le] at hx
    rw [← hx]
    refine congrArg (r^3 • ·) (intervalIntegral.integral_congr fun t _ => ?_)
    rw [show (r*Real.cos t)^2+r^2*Real.sin t^2 = r^2 by
      linear_combination r^2*Real.sin_sq_add_cos_sq t]
  rw [e,radial_square fun K => (Real.pi:ℂ)*κ K]
  simp only [Complex.real_smul]
  rw [show (∫ K in Ioi (0:ℝ), (K:ℂ)*((Real.pi:ℂ)*κ K)) = Real.pi*∫ K in Ioi (0:ℝ), (K:ℂ)*κ K by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun K => mul_left_comm _ _ _)]
  push_cast
  ring

theorem real_cone (hK : 0 ≤ K) : (K:ℂ) ∈ cone := by
  change 0 ≤ QFT.Fold.Extension.height _
  simpa [QFT.Fold.Extension.height] using hK

theorem cut_cont (hq : Tame q) : Continuous fun K : ℝ => q ((max K 0:ℝ):ℂ) :=
  hq.analytic.continuousOn.comp_continuous (by fun_prop) fun _ => real_cone (le_max_right _ _)

section Values
variable (hq : Tame q) (hm : 0 < m) (h1 : -m < z) (h2 : z < -(m/2))
  (hR : ∀ K : ℝ, 0 < K → (K:ℂ)*q K = ((c*R K:ℝ):ℂ))
include hq hm h1 h2 hR

/-- **The self-energy integral at rest.** -/
theorem self_value : ∫ x : Fin 4 → ℝ, selfRest q m (-z) (Complex.I*x 0) (Fin.tail x) =
    (((2*Real.pi^2*c*radial R m z):ℝ):ℂ) := by
  have hn : Near m z := ⟨hm,h1.le,h2.le⟩
  have hw : |(-z)| < m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h1,by linarith⟩
  have hi := (self_rotates hq hw).euclid.1
  have he (x : Fin 4 → ℝ) : selfRest q m (-z) (Complex.I*x 0) (Fin.tail x) =
      (q ((max (∑ i, x i^2) 0:ℝ):ℂ)*rest m z (∑ i, x i^2) (Complex.I*x 0)) := by
    rw [rest_self (K:=∑ i, x i^2) rfl,neg_neg,max_eq_left (by positivity)]
  simp only [he] at hi ⊢
  have hc := (cut_cont hq).measurable
  have h := average_four (G:=fun K k => (q ((max K 0:ℝ):ℂ)*rest m z K k))
    (κ:=fun K => (q K*((kappa m z K:ℝ):ℂ))) (by
      refine Measurable.mul (hc.comp measurable_fst) ?_
      unfold rest gap
      fun_prop) hi (fun K hK => ?_)
  · rw [h]
    have e : ∫ K in Ioi (0:ℝ), (K:ℂ)*((q K*((kappa m z K:ℝ):ℂ))) =
        ∫ K in Ioi (0:ℝ), (((c*(R K*kappa m z K)):ℝ):ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
      have := hR K hK
      push_cast at this ⊢
      linear_combination (((kappa m z K:ℝ):ℂ))*this
    rw [e,integral_complex_ofReal,integral_const_mul]
    change _ * (((c*radial R m z):ℝ):ℂ) = _
    push_cast
    ring
  · have hx := angular (hK.trans_le (hn.wide K)) hn.ne hK
    rw [max_eq_left hK.le]
    have e (t : ℝ) : (Real.sin t^2) • ((q K*rest m z K (Complex.I*((√K*Real.cos t:ℝ):ℂ)))) =
        (q K)*((Real.sin t^2) • rest m z K (Complex.I*((√K*Real.cos t:ℝ):ℂ))) := by
      simp only [Complex.real_smul]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul,hx]
    push_cast
    ring

/-- **The vertex integral at rest and zero transfer.** -/
theorem vert_value : ∫ x : Fin 4 → ℝ, vertRest q m (-z) (Complex.I*x 0) (Fin.tail x) =
    ((-(2*Real.pi^2*c*radialD R m z):ℝ):ℂ) := by
  have hn : Near m z := ⟨hm,h1.le,h2.le⟩
  have hw : |(-z)| < m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h1,by linarith⟩
  have hi := (vert_rotates hq hw).euclid.1
  have he (x : Fin 4 → ℝ) : vertRest q m (-z) (Complex.I*x 0) (Fin.tail x) =
      -(q ((max (∑ i, x i^2) 0:ℝ):ℂ)*restD m z (∑ i, x i^2) (Complex.I*x 0)) := by
    rw [rest_vert (K:=∑ i, x i^2) rfl,neg_neg,max_eq_left (by positivity)]
  simp only [he] at hi ⊢
  have hc := (cut_cont hq).measurable
  have h := average_four (G:=fun K k => -(q ((max K 0:ℝ):ℂ)*restD m z K k))
    (κ:=fun K => -(q K*((kappaD m z K:ℝ):ℂ))) (by
      refine Measurable.neg (Measurable.mul (hc.comp measurable_fst) ?_)
      unfold restD gap
      fun_prop) hi (fun K hK => ?_)
  · rw [h]
    have e : ∫ K in Ioi (0:ℝ), (K:ℂ)*(-(q K*((kappaD m z K:ℝ):ℂ))) =
        ∫ K in Ioi (0:ℝ), ((-(c*(R K*kappaD m z K)):ℝ):ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
      have := hR K hK
      push_cast at this ⊢
      linear_combination (-((kappaD m z K:ℝ):ℂ))*this
    rw [e,integral_complex_ofReal,integral_neg,integral_const_mul]
    change _ * ((-(c*radialD R m z):ℝ):ℂ) = _
    push_cast
    ring
  · have hx := angular_deriv hm h1 h2 hK
    rw [max_eq_left hK.le]
    have e (t : ℝ) : (Real.sin t^2) • (-(q K*restD m z K (Complex.I*((√K*Real.cos t:ℝ):ℂ)))) =
        (-q K)*((Real.sin t^2) • restD m z K (Complex.I*((√K*Real.cos t:ℝ):ℂ))) := by
      simp only [Complex.real_smul]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul,hx]
    push_cast
    ring

end Values

end
end QED.FourLoop.Shares
end
