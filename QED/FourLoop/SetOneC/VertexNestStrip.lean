/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestEdge
public import QED.FourLoop.SetOneC.VertexNestMeet
public import QED.DimReg.LPLiftAnalytic

/-!
# An inner integrand at an external energy in the strip

The inner loop energies run along `(1 + s i) t`, and the external energy lies in the strip about the
same line. A product of line factors is then holomorphic in all momenta, and it has an integrable
bound that is locally uniform in the external energy. So its integral over the inner loops is
holomorphic in the external energy.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.PowerCounting QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop QED.TwoLoop
open QED.ChainProof.SetALinkV QED.GradedProof.X0

variable {L : ℕ} {s : ℝ}

/-! ### The strip -/

theorem mem_strip (hs : 0 < s) (x : ℂ) : x ∈ tiltStrip s ↔ |x.re - x.im / s| < 1 := by
  constructor
  · rintro ⟨t, b, hb, rfl⟩
    have : t + b - s * t / s = b := by field_simp; ring
    simpa [this] using hb
  · intro h
    refine ⟨x.im / s, x.re - x.im / s, h, ?_⟩
    apply Complex.ext
    · simp
    · simp; field_simp

theorem open_strip (hs : 0 < s) : IsOpen (tiltStrip s) := by
  have e : tiltStrip s = {x : ℂ | |x.re - x.im / s| < 1} := Set.ext (mem_strip hs)
  rw [e]
  exact isOpen_lt (continuous_re.sub (continuous_im.div_const s)).abs continuous_const

/-! ### One line -/

/-- A line factor with a bounded real shift of its energy and a bounded shift along the contour. -/
theorem factor_strip {Nc : (Fin 4 → ℂ) → ℂ} {C : ℝ} {d : ℕ} (hC0 : 0 ≤ C)
    (hN : ∀ w, ‖Nc w‖ ≤ C * (1 + ‖w‖) ^ d) (ms : List ℝ) (hd : d ≤ 2 * ms.length)
    {A ε : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hA0 : 0 ≤ A) (hA : s * A ^ 2 ≤ ε / 4)
    {R : ℝ} (hR : 0 ≤ R) (qs : Fin 3 → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (a u t : ℝ) (yh : Fin 3 → ℝ), |a| ≤ A → |u| ≤ R →
      ‖Nc (mk ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) (yh + qs)) *
        dProdC ε ms (mk ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) (yh + qs))‖ ≤
      K * (nu (Fin.cons t yh : Fin 4 → ℝ) ^ (2 * ms.length - d))⁻¹ := by
  set Q := 1 + R + ‖qs‖
  set Kd : ℝ → ℝ := fun _ => 3 * kRot s A ε
  have hKd : ∀ M, 0 ≤ Kd M := fun M => by
    have := kRot_pos (a := A) hs hε; simp only [Kd]; positivity
  have hP := prod_map_nonneg ms hKd
  have hQ : 1 ≤ Q := by simp only [Q]; linarith [norm_nonneg qs]
  refine ⟨C * (2 + A) ^ d * (ms.map Kd).prod * Q ^ (2 * ms.length - d), by positivity,
    fun a u t yh ha hu => ?_⟩
  have ha2 : a ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have has : s * a ^ 2 ≤ ε / 4 := (mul_le_mul_of_nonneg_left ha2 hs.le).trans hA
  set y := yh + qs
  set S := 1 + |t + u| + ‖y‖
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hS : 0 < S := by positivity
  have hm : 1 + ‖mk ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) y‖ ≤ (2 + A) * S := by
    have h1 := QED.ChainProof.SetALinkV.norm_mk_le ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) y
    have h2 : ‖(1 + s * I) * ((t + u : ℝ) : ℂ) + a‖ ≤ 2 * |t + u| + A := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (t + u), norm_rot_le hs.le hs1]
    simp only [S]
    nlinarith [abs_nonneg (t + u)]
  have hden : ∀ M, ‖(denC M ε (mk ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) y))⁻¹‖ ≤
      Kd M * (S ^ 2)⁻¹ := by
    intro M
    refine (norm_inv_denC_rot hs hε has M y (t + u) rfl).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [Kd, kRot]
    gcongr
  have hD := norm_dProdC_le ε ms (mk ((1 + s * I) * ((t + u : ℝ) : ℂ) + a) y) Kd (by positivity)
    hKd hden
  have hν : nu (Fin.cons t yh : Fin 4 → ℝ) ≤ Q * S := by
    have h1 := norm_cons_le t yh
    have h2 : ‖yh‖ ≤ ‖y‖ + ‖qs‖ := by
      have := norm_sub_le y qs
      simpa [y] using this
    have h3 : |t| ≤ |t + u| + |u| := by
      have := abs_sub (t + u) u
      simpa using this
    simp only [Q, S, nu]
    nlinarith [abs_nonneg (t + u), norm_nonneg qs, mul_nonneg hR (abs_nonneg (t + u)),
      mul_nonneg hR hy, mul_nonneg (norm_nonneg qs) (abs_nonneg (t + u)),
      mul_nonneg (norm_nonneg qs) hy]
  have hn : 0 < nu (Fin.cons t yh : Fin 4 → ℝ) := nu_pos _
  have hA2 : 0 ≤ 2 + A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  rw [norm_mul]
  calc _ ≤ (C * ((2 + A) * S) ^ d) * ((ms.map Kd).prod * (S ^ 2)⁻¹ ^ ms.length) :=
        mul_le_mul ((hN _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hm _) hC0)) hD (norm_nonneg _) (by positivity)
    _ = C * (2 + A) ^ d * (ms.map Kd).prod * (S ^ d * (S ^ (2 * ms.length))⁻¹) := by
        rw [mul_pow, inv_pow, ← pow_mul]
        ring
    _ = C * (2 + A) ^ d * (ms.map Kd).prod * (S ^ (2 * ms.length - d))⁻¹ := by
        rw [inv_pow_sub_mul hS hd]
    _ ≤ C * (2 + A) ^ d * (ms.map Kd).prod *
          (Q ^ (2 * ms.length - d) * (nu (Fin.cons t yh : Fin 4 → ℝ) ^
            (2 * ms.length - d))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hn.le hν _
    _ = _ := by ring

/-! ### Extensions of an inner integrand -/

/-- `G` extends the integrand `f` of the inner loops, at external momentum `k`, to complex momenta:
it is holomorphic where the external energy is a small real shift of the tilted line, and it has a
locally uniform integrable bound on the tilted inner loops. -/
structure Continued (s : ℝ) (f : Vec → Loops L → ℂ) (G : (Fin 4 → ℂ) → CLoops L → ℂ) : Prop where
  intro ::
  real : ∀ k q, G (cv k) (fun i => cv (q i)) = f k q
  smooth : ∀ z ∈ rotRect s, ∀ t b : ℝ, |b| < 1 → ∀ y τ v,
    DifferentiableAt ℂ (fun u : (Fin 4 → ℂ) × CLoops L => G u.1 u.2)
      (mk (z * t + b) y, tilt z τ v)
  bound : ∀ y, ∀ x₀ : ℂ, ∃ g : Loops L → ℝ, Integrable g ∧
    ∀ x ∈ tiltStrip s, ‖x - x₀‖ < 1 → ∀ q, ‖G (mk x y) (tilted s q)‖ ≤ g q

namespace Continued

variable {f f' : Vec → Loops L → ℂ} {G G' : (Fin 4 → ℂ) → CLoops L → ℂ}

theorem congr (h : Continued s f G) (e : ∀ k q, f' k q = f k q) : Continued s f' G :=
  ⟨fun k q => (h.real k q).trans (e k q).symm, h.smooth, h.bound⟩

theorem zero : Continued (L := L) s (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => differentiableAt_const _,
    fun _ _ => ⟨fun _ => 0, integrable_zero _ _ _, fun _ _ _ _ => by simp⟩⟩

theorem add (h : Continued s f G) (h' : Continued s f' G') :
    Continued s (fun k q => f k q + f' k q) (fun w W => G w W + G' w W) := by
  refine ⟨fun k q => by rw [h.real, h'.real], fun z hz t b hb y τ v =>
    (h.smooth z hz t b hb y τ v).add (h'.smooth z hz t b hb y τ v), fun y x₀ => ?_⟩
  obtain ⟨g, hg, hb⟩ := h.bound y x₀
  obtain ⟨g', hg', hb'⟩ := h'.bound y x₀
  exact ⟨fun q => g q + g' q, hg.add hg', fun x hx hd q =>
    (norm_add_le _ _).trans (add_le_add (hb x hx hd q) (hb' x hx hd q))⟩

theorem sum {ι : Type*} (S : Finset ι) {f : ι → Vec → Loops L → ℂ}
    {G : ι → (Fin 4 → ℂ) → CLoops L → ℂ} (h : ∀ i ∈ S, Continued s (f i) (G i)) :
    Continued s (fun k q => ∑ i ∈ S, f i k q) (fun w W => ∑ i ∈ S, G i w W) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (L := L) (s := s)
  | @insert a S ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert ha] using h.1.add (ih h.2)

/-- Multiplication by a polynomial in the external momentum. -/
theorem poly (h : Continued s f G) {d : ℕ} {N : Vec → ℂ} (hN : AffPoly d N) :
    ∃ Nc : (Fin 4 → ℂ) → ℂ, Continued s (fun k q => N k * f k q) (fun w W => Nc w * G w W) := by
  obtain ⟨Nc, hr, hd, C, hC, hb⟩ := QED.ChainProof.SetALinkV.AffPoly.exists_cx hN
  refine ⟨Nc, fun k q => by rw [hr, h.real], fun z hz t b hb' y τ v =>
    ((hd _).comp _ differentiableAt_fst).mul (h.smooth z hz t b hb' y τ v), fun y x₀ => ?_⟩
  obtain ⟨g, hg, hbd⟩ := h.bound y x₀
  refine ⟨fun q => (C * (2 + ‖x₀‖ + ‖y‖) ^ d) * g q, hg.const_mul _, fun x hx hdx q => ?_⟩
  rw [norm_mul]
  refine mul_le_mul ((hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    hC)) (hbd x hx hdx q) (norm_nonneg _) (by positivity)
  have h1 := QED.ChainProof.SetALinkV.norm_mk_le x y
  have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
  linarith

theorem slice_continuous (h : Continued s f G) (hs : 0 < s) (y : Fin 3 → ℝ) {x : ℂ}
    (hx : x ∈ tiltStrip s) : Continuous fun q => G (mk x y) (tilted s q) := by
  obtain ⟨t, b, hb, rfl⟩ := hx
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h1 := (h.smooth _ (one_add_mem_rotRect hs.le le_rfl) t b hb y (fun i => q i 0)
    (fun i => Fin.tail (q i))).continuousAt
  exact ContinuousAt.comp (g := fun u : (Fin 4 → ℂ) × CLoops L => G u.1 u.2)
    (f := fun q : Loops L => (mk ((1 + (s : ℂ) * I) * t + b) y, tilted s q)) h1
    (continuousAt_const.prodMk (continuous_tilt _).continuousAt)

theorem slice (h : Continued s f G) (hs : 0 < s) (y : Fin 3 → ℝ) {x : ℂ} (hx : x ∈ tiltStrip s) :
    Integrable fun q => G (mk x y) (tilted s q) := by
  obtain ⟨g, hg, hb⟩ := h.bound y x
  exact hg.mono' (h.slice_continuous hs y hx).aestronglyMeasurable
    (.of_forall fun q => hb x hx (by simp) q)

theorem differentiable_mk (y : Fin 3 → ℝ) : Differentiable ℂ fun x : ℂ => mk x y := by
  intro x
  exact differentiableAt_cons differentiableAt_id (differentiableAt_const _)

/-- **The inner integral is holomorphic in the external energy.** -/
theorem holomorphic (h : Continued s f G) (hs : 0 < s) (y : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun x => ∫ q, G (mk x y) (tilted s q)) (tiltStrip s) := by
  have ho := open_strip hs
  refine (QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated ho
    (fun x hx => (h.slice_continuous hs y hx).aestronglyMeasurable)
    (.of_forall fun q => DifferentiableOn.analyticOnNhd (fun x hx => ?_) ho)
    fun x₀ hx₀ => ?_).differentiableOn
  · obtain ⟨t, b, hb, e⟩ := hx
    have h1 := h.smooth _ (one_add_mem_rotRect hs.le le_rfl) t b hb y (fun i => q i 0)
      (fun i => Fin.tail (q i))
    rw [← e] at h1
    exact (DifferentiableAt.comp (g := fun u : (Fin 4 → ℂ) × CLoops L => G u.1 u.2)
      (f := fun x => (mk x y, tilted s q)) x h1
      ((differentiable_mk y x).prodMk (differentiableAt_const _))).differentiableWithinAt
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho x₀ hx₀
    obtain ⟨g, hg, hb⟩ := h.bound y x₀
    refine ⟨min r 1, lt_min hr one_pos, g, hg, fun x hx => .of_forall fun q => ?_⟩
    rw [Metric.mem_ball, lt_min_iff] at hx
    exact hb x (hsub hx.1) (by simpa [dist_eq_norm] using hx.2) q

/-- **The value at a small real energy** is the energy-first integral. -/
theorem value (h : Continued s f G) (hs : 0 < s) (x : ℝ) (hx : |x| < 1) (y : Fin 3 → ℝ)
    (hr : Rotates s (f (Fin.cons x y))) :
    jointEnergyFirstIntegral L (f (Fin.cons x y)) =
      (1 + (s : ℂ) * I) ^ L * ∫ q, G (mk x y) (tilted s q) := by
  have e : cv (Fin.cons x y) = mk (x : ℂ) y := cv_cons x y
  refine (eval hr hs (G := G (mk x y)) (fun q => by rw [← e, h.real]) fun v τ z hz => ?_).2
  have h1 := h.smooth z hz 0 x hx y τ v
  simp only [ofReal_zero, mul_zero, zero_add] at h1
  exact DifferentiableAt.comp (g := fun u : (Fin 4 → ℂ) × CLoops L => G u.1 u.2)
    (f := fun W => (mk (x : ℂ) y, W)) _ h1
    ((differentiableAt_const _).prodMk differentiableAt_fun_id)

end Continued

/-! ### Products of line factors -/

/-- The momentum of a line that carries `c` times the external momentum. -/
def lineC (c : ℤ) (r : Fin L → ℤ) (w : Fin 4 → ℂ) (W : CLoops L) : Fin 4 → ℂ :=
  (c : ℂ) • w + lc r 0 W

theorem lineC_cv (c : ℤ) (r : Fin L → ℤ) (k : Vec) (q : Loops L) :
    lineC c r (cv k) (fun i => cv (q i)) = cv (momentum r ((c : ℝ) • k) q) := by
  rw [lineC, PowerCounting.lc_cv]
  funext μ
  simp [momentum, cv]
  ring

theorem lineC_tilt (c : ℤ) (r : Fin L → ℤ) (z : ℂ) (t b : ℝ) (y : Fin 3 → ℝ) (τ : Fin L → ℝ)
    (v : Fin L → Fin 3 → ℝ) : lineC c r (mk (z * t + b) y) (tilt z τ v) =
      mk (z * ((∑ i, (r i : ℝ) * τ i + c * t : ℝ) : ℂ) + ((c * b : ℝ) : ℂ))
        (∑ i, (r i : ℝ) • v i + (c : ℝ) • y) := by
  rw [lineC, lc_tilt]
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [Pi.add_apply, Pi.smul_apply, mk_zero, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  · simp [QED.ChainProof.RepsIntBB.mk, Fin.tail]
    ring

theorem differentiable_lineC (c : ℤ) (r : Fin L → ℤ) :
    Differentiable ℂ fun u : (Fin 4 → ℂ) × CLoops L => lineC c r u.1 u.2 :=
  (differentiable_fst.const_smul (c : ℂ)).add
    ((PowerCounting.differentiable_lc r 0).comp differentiable_snd)

variable {ι : Type*} [Fintype ι]

/-- **A product of line factors extends to the strip**, if the inner power counting holds. -/
theorem extends_lines (c : ι → ℤ) (r : ι → Fin L → ℤ) (ms : ι → List ℝ) (d : ι → ℕ)
    (N : ι → Vec → ℂ) (hN : ∀ i, AffPoly (d i) (N i)) (hd : ∀ i, d i ≤ 2 * (ms i).length)
    (hi : Integrable (factorBound (E := Fin 4 → ℝ) r fun i => 2 * (ms i).length - d i))
    {ε : ℝ} (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) (hc : ∀ i, s * (c i : ℝ) ^ 2 ≤ ε / 4) :
    ∃ G, Continued s (fun k q => ∏ i, (N i (momentum (r i) ((c i : ℝ) • k) q) *
      dProd ε (ms i) (momentum (r i) ((c i : ℝ) • k) q))) G := by
  classical
  choose Nc hr hdN C hC0 hCb using fun i => QED.ChainProof.SetALinkV.AffPoly.exists_cx (hN i)
  refine ⟨fun w W => ∏ i, (Nc i (lineC (c i) (r i) w W) * dProdC ε (ms i) (lineC (c i) (r i) w W)),
    fun k q => by simp only [lineC_cv, hr, dProdC_cv], fun z hz t b hb y τ v => ?_,
    fun y x₀ => ?_⟩
  · have hi : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℂ
        (fun u : (Fin 4 → ℂ) × CLoops L => Nc i (lineC (c i) (r i) u.1 u.2) *
          dProdC ε (ms i) (lineC (c i) (r i) u.1 u.2)) (mk (z * t + b) y, tilt z τ v) := by
      intro i _
      refine ((hdN i _).comp _ (differentiable_lineC _ _ _)).mul
        (DifferentiableAt.comp (g := dProdC ε (ms i)) _ (differentiableAt_dProdC ε (ms i)
          fun M => ?_) (differentiable_lineC _ _ _))
      show denC M ε (lineC (c i) (r i) (mk (z * t + b) y) (tilt z τ v)) ≠ 0
      rw [lineC_tilt]
      refine nz_rect hz hε (a := c i * b) ?_ _ _ rfl M
      refine le_trans ?_ (hc i)
      have h1 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) h1) hs.le
    exact (HasFDerivAt.finsetProd fun i hu => (hi i hu).hasFDerivAt).differentiableAt
  · choose K hK0 hK using fun i => factor_strip (hC0 i) (hCb i) (ms i) (hd i) hs hs1 hε
      (abs_nonneg (c i : ℝ)) (by rw [sq_abs]; exact hc i)
      (R := |(c i : ℝ)| * ((‖x₀‖ + 1) / s)) (by positivity) ((c i : ℝ) • y)
    refine ⟨fun q => (∏ i, K i) * factorBound r (fun i => 2 * (ms i).length - d i) q,
      hi.const_mul _, ?_⟩
    rintro x ⟨t, b, hb, rfl⟩ hx q
    unfold factorBound
    beta_reduce
    rw [norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    have ht : |t| ≤ (‖x₀‖ + 1) / s := by
      rw [le_div_iff₀ hs]
      have h1 := Complex.abs_im_le_norm ((1 + (s : ℂ) * I) * t + b)
      have h2 : ((1 + (s : ℂ) * I) * t + b).im = s * t := by simp
      have h3 := norm_add_le ((1 + (s : ℂ) * I) * t + b - x₀) x₀
      rw [sub_add_cancel] at h3
      rw [h2, abs_mul, abs_of_pos hs] at h1
      linarith
    rw [tilted, lineC_tilt, reading_cons]
    refine hK i _ _ _ _ ?_ ?_
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hb.le
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end

end QED.FourLoop.DressedLoop.Nest

end
