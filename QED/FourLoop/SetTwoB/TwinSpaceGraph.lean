/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From the parameter integral of one graph to the two photon squares
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.Integration.Feynman (simplexPoint simplexSet)
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t a x b y : ℝ} {n : ℕ}

/-- Integrals of finite sums over a list. -/
theorem list_integral {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (L : List ι)
    (f : ι → α → ℂ) (h : ∀ i ∈ L, Integrable (f i) μ) :
    Integrable (fun z => (L.map fun i => f i z).sum) μ ∧
      ∫ z, (L.map fun i => f i z).sum ∂μ = (L.map fun i => ∫ z, f i z ∂μ).sum := by
  induction L with
  | nil => simp
  | cons i L hL =>
    have hi := h i List.mem_cons_self
    have hr := hL fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add hr.1, by rw [integral_add hi hr.1, hr.2]⟩

/-- The nested sums over terms and rows. -/
theorem terms_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (G : List Term)
    (f : Term → ℚ × List (Fin 5) → α → ℂ) (h : ∀ T ∈ G, ∀ r ∈ T.rows, Integrable (f T r) μ) :
    Integrable (fun z => (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * f T r z).sum).sum) μ ∧
      ∫ z, (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * f T r z).sum).sum ∂μ =
        (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * ∫ z, f T r z ∂μ).sum).sum := by
  have hr (T : Term) (hT : T ∈ G) := list_integral T.rows (fun r z => (r.1 : ℂ) * f T r z)
    fun r hr => (h T hT r hr).const_mul _
  have hg := list_integral G _ fun T hT => (hr T hT).1
  refine ⟨hg.1, hg.2.trans (congrArg List.sum (List.map_congr_left fun T hT => ?_))⟩
  rw [(hr T hT).2]
  simp only [integral_const_mul]

theorem sum_mul_right (G : List Term) (f : Term → ℚ × List (Fin 5) → ℂ) (c : ℂ) :
    (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * f T r).sum).sum * c =
      (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * (f T r * c)).sum).sum := by
  simp only [← List.sum_map_mul_right, mul_assoc]

/-- The photon factor on letters. -/
def screen (a x b y : ℝ) (v : Letters) : ℂ := ((gap a x (v 0).re * gap b y (v 1).re : ℝ) : ℂ)

/-- A parameter integral which is given monomial by monomial by momentum integrals. -/
structure Transfers {m : ℕ} (e : (Fin m → ℝ) → Fin 5 → ℝ) (G : List Term) (a x b y : ℝ) :
    Prop where
  param : ∀ T ∈ G, ∀ r ∈ T.rows, IntegrableOn (fun p =>
    (load T (e p) : ℂ) * gaussian r.2 (e p) * pairDrop a x b y (e p)) (orthant m)
  momentum : ∀ T ∈ G, ∀ r ∈ T.rows, Integrable fun k : Vec4 × Vec4 =>
    mono r.2 (letters k) / T.den (letters k) * (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ)
  exchange : ∀ T ∈ G, ∀ r ∈ T.rows, ∫ p in orthant m,
    (load T (e p) : ℂ) * gaussian r.2 (e p) * pairDrop a x b y (e p) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ k : Vec4 × Vec4, mono r.2 (letters k) / T.den (letters k) *
        (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ)

theorem lift_mul (G : List Term) (p : Fin 5 → ℝ) (c : ℂ) : lift G p * c =
    (G.map fun T => (T.rows.map fun r =>
      (r.1 : ℂ) * ((load T p : ℂ) * gaussian r.2 p * c)).sum).sum :=
  sum_mul_right G (fun T r => (load T p : ℂ) * gaussian r.2 p) c

theorem amp_mul (G : List Term) (v : Letters) (c : ℂ) : amp G v * c =
    (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * (mono r.2 v / T.den v * c)).sum).sum :=
  sum_mul_right G (fun T r => mono r.2 v / T.den v) c

theorem lift_int {m : ℕ} {e : (Fin m → ℝ) → Fin 5 → ℝ} {G : List Term}
    (h : Transfers e G a x b y) :
    IntegrableOn (fun p => lift G (e p) * pairDrop a x b y (e p)) (orthant m) := by
  simp only [lift_mul]
  exact (terms_integral G _ h.param).1

/-- The parameter integral of a graph over the two photon squares. -/
theorem lift_quadrant {m : ℕ} {e : (Fin m → ℝ) → Fin 5 → ℝ} {G : List Term} (hp : Polar)
    (h : Transfers e G a x b y) :
    IntegrableOn (fun z : ℝ × ℝ => ((z.1 * z.2 * (gap a x z.1 * gap b y z.2) : ℝ) : ℂ) *
      mean (amp G) z.1 z.2) quadrant ∧
    ∫ p in orthant m, lift G (e p) * pairDrop a x b y (e p) =
      ∫ z in quadrant, ((z.1 * z.2 * (gap a x z.1 * gap b y z.2) : ℝ) : ℂ) *
        mean (amp G) z.1 z.2 := by
  let F : Letters → ℂ := fun v => amp G v * screen a x b y v
  have hF (k : Vec4 × Vec4) : F (letters k) =
      amp G (letters k) * (gap a x (‖k.1‖ ^ 2) * gap b y (‖k.2‖ ^ 2) : ℝ) := rfl
  have hi := terms_integral G _ h.momentum
  have hk : Integrable fun k : Vec4 × Vec4 => F (letters k) := by
    simp only [hF, amp_mul]
    exact hi.1
  have hm (s t : ℝ) : ((s * t : ℝ) : ℂ) * mean F s t =
      ((s * t * (gap a x s * gap b y t) : ℝ) : ℂ) * mean (amp G) s t := by
    have hc : mean F s t = mean (fun v => ((gap a x s * gap b y t : ℝ) : ℂ) * amp G v) s t :=
      mean_congr fun w => mul_comm _ _
    rw [hc, mean_mul]
    push_cast
    ring
  obtain ⟨h₁, h₂⟩ := hp F hk
  simp only [hm] at h₁ h₂
  refine ⟨h₁, ?_⟩
  have hs : ∫ p in orthant m, lift G (e p) * pairDrop a x b y (e p) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ k : Vec4 × Vec4, F (letters k) := by
    simp only [lift_mul, hF, amp_mul]
    rw [(terms_integral G _ h.param).2, hi.2, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun T hT => ?_)
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [h.exchange T hT r hr]
    ring
  rw [hs, h₂, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

theorem cast_list {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (((L.map f).sum : ℝ) : ℂ) = (L.map fun i => (f i : ℂ)).sum := by
  induction L with
  | nil => simp
  | cons i L h => simp [h]

/-- The parametric form in terms of its polynomial part. -/
theorem lift_symbol (hg : GaussMoment) (G : List Term)
    (hG : ∀ T ∈ G, ∀ r ∈ T.rows, r.2.length ≤ 3) {p : Fin 5 → ℝ} (h₀ : 0 ≤ p 0) (h₁ : 0 ≤ p 1)
    (h₂ : 0 ≤ p 2) (h₃ : 0 < p 3) (h₄ : 0 < p 4) :
    lift G p = ((symbol G p * exp (-energy p) : ℝ) : ℂ) := by
  have hr (c : ℝ) (G : List Term) : ((((G.map fun T => (T.rows.map fun r =>
      (r.1 : ℝ) * (load T p * moment r.2 (coefficient p))).sum).sum * c : ℝ)) : ℂ) =
      (G.map fun T => (T.rows.map fun r =>
        (r.1 : ℂ) * ((load T p * moment r.2 (coefficient p) * c : ℝ) : ℂ)).sum).sum := by
    simp only [← List.sum_map_mul_right, cast_list]
    refine congrArg List.sum (List.map_congr_left fun T _ => ?_)
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    push_cast
    ring
  rw [symbol, div_mul_eq_mul_div, mul_div_assoc, hr]
  refine congrArg List.sum (List.map_congr_left fun T hT => ?_)
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [hg p h₀ h₁ h₂ h₃ h₄ r.2 (hG T hT r hr), ← Complex.ofReal_mul]
  congr 2
  ring

theorem orthant_measurable (n : ℕ) : MeasurableSet (orthant n) := by
  have h : orthant n = ⋂ i, {p : Fin n → ℝ | 0 < p i} := by
    ext p
    simp [orthant]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- Exchange of the two photon squares in an integral over the quadrant. -/
theorem quadrant_swap (f : ℝ × ℝ → ℝ) :
    ∫ z in quadrant, f z = ∫ z in quadrant, f z.swap := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding f quadrant
  rw [show (Prod.swap ⁻¹' quadrant : Set (ℝ × ℝ)) = quadrant by simp [quadrant]] at h
  exact h.symm

theorem quadrant_swap_int {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f quadrant) :
    IntegrableOn (fun z => f z.swap) quadrant := by
  have h := ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).integrableOn_comp_preimage
      MeasurableEquiv.prodComm.measurableEmbedding (f := f) (s := quadrant)).mpr hf
  rwa [show (Prod.swap ⁻¹' quadrant : Set (ℝ × ℝ)) = quadrant by simp [quadrant]] at h

/-- The spectral integrand of a graph. -/
def layer (G : List Term) (a x b y : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * z.2 * (gap a x z.1 * gap b y z.2) * level G z.1 z.2

/-- **One graph.** A simplex integral whose radial form is a Gaussian moment is a spectral
integral over the two photon squares. -/
theorem graph {e : (Fin (n + 1) → ℝ) → Fin 5 → ℝ} {G G' : List Term}
    {H f : (Fin (n + 1) → ℝ) → ℝ} (hg : GaussMoment) (hr : Radial) (hp : Polar)
    (hG : ∀ T ∈ G', ∀ r ∈ T.rows, r.2.length ≤ 3)
    (he : ∀ p, (∀ i, 0 < p i) → 0 < e p 0 ∧ 0 < e p 1 ∧ 0 ≤ e p 2 ∧ 0 < e p 3 ∧ 0 < e p 4)
    (hf : ∀ p, (∀ i, 0 < p i) →
      4 * f p = symbol G' (e p) * exp (-energy (e p)) * pairDrop a x b y (e p))
    (hH : ∀ z, (∀ i, 0 < z i) → H z = ∫ r in Ioi (0 : ℝ), r ^ n * f (r • z))
    (hi : IntegrableOn (fun p => lift G' (e p) * pairDrop a x b y (e p)) (orthant (n + 1)))
    (hs : ∫ p in orthant (n + 1), lift G' (e p) * pairDrop a x b y (e p) =
      ∫ p in orthant (n + 1), lift G (e p) * pairDrop a x b y (e p))
    (ht : Transfers e G a x b y) (hn : 0 < n) :
    IntegrableOn (layer G a x b y) quadrant ∧
      ∫ u in simplexSet n, H (simplexPoint u) = (∫ z in quadrant, layer G a x b y z) / 4 := by
  obtain ⟨h₁, h₂⟩ := lift_quadrant hp ht
  have hl (z : ℝ × ℝ) : (((z.1 * z.2 * (gap a x z.1 * gap b y z.2) : ℝ) : ℂ) *
      mean (amp G) z.1 z.2).re = layer G a x b y z := by
    rw [Complex.re_ofReal_mul]
    rfl
  have hq : IntegrableOn (layer G a x b y) quadrant := by
    refine (Integrable.re h₁).congr (.of_forall fun z => ?_)
    exact hl z
  refine ⟨hq, ?_⟩
  have hc : ∀ p ∈ orthant (n + 1), lift G' (e p) * pairDrop a x b y (e p) = 4 * (f p : ℂ) := by
    intro p h
    obtain ⟨k₀, k₁, k₂, k₃, k₄⟩ := he p h
    rw [lift_symbol hg G' hG k₀.le k₁.le k₂ k₃ k₄]
    have := hf p h
    rw [← Complex.ofReal_mul, ← this]
    push_cast
    ring
  have hfi : IntegrableOn (fun p => (f p : ℂ)) (orthant (n + 1)) := by
    refine ((hi.congr_fun hc (orthant_measurable _)).const_mul (1 / 4 : ℂ)).congr
      (.of_forall fun p => ?_)
    ring
  have hv : 4 * ∫ p in orthant (n + 1), (f p : ℂ) =
      ∫ z in quadrant, ((z.1 * z.2 * (gap a x z.1 * gap b y z.2) : ℝ) : ℂ) *
        mean (amp G) z.1 z.2 := by
    rw [← h₂, ← hs, setIntegral_congr_fun (orthant_measurable _) hc, integral_const_mul]
  have hw : ∫ p in orthant (n + 1), (f p : ℂ) =
      ((∫ u in simplexSet n, H (simplexPoint u) : ℝ) : ℂ) := by
    rw [hr n _ hfi, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos hn] with u hu
    rw [hH _ hu, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun r => ?_)
    push_cast
    rfl
  rw [hw] at hv
  have hv' := congrArg Complex.re hv
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re] at hv'
  have hre : (∫ z in quadrant, ((z.1 * z.2 * (gap a x z.1 * gap b y z.2) : ℝ) : ℂ) *
      mean (amp G) z.1 z.2).re = ∫ z in quadrant, layer G a x b y z := by
    refine (integral_re h₁).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
    exact hl z
  rw [hre] at hv'
  linarith
end
end QED.ChainPilot.Twin.Space
end
