/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Rotate
public import QED.FourLoop.SetTwo.OneMarkSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Growth on the sector between the two contours

On the sector the photon virtuality `K` stays in the analyticity region of the insertion and is
comparable to `|x|²`, and the electron denominator of an electron at rest with energy `|w| < m` is
comparable to `1 + |x|²`.
-/

@[expose] public section
open MeasureTheory Set Complex Filter Topology
open QED.Integration.ThreeLoop QED.PowerCounting QED.WickModel QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single (zone)
open QFT.Fold.Extension (height)
namespace QED.FourLoop.Shares
noncomputable section

/-- Growth of order `j` on the sector. -/
def Size (j : ℤ) (f : ℂ → (Fin 4 → ℝ) → ℂ) : Prop :=
  ∃ C ≥ 0, ∀ z ∈ sector, ∀ x : Fin 4 → ℝ, ‖f z x‖ ≤ C * (1+‖x‖)^j

variable {f g : ℂ → (Fin 4 → ℝ) → ℂ} {i j : ℤ}

theorem one_le_size (x : Fin 4 → ℝ) : 1 ≤ 1+‖x‖ := by linarith [norm_nonneg x]
theorem size_pos (x : Fin 4 → ℝ) : 0 < 1+‖x‖ := by positivity

namespace Size

theorem mono (h : Size i f) (hij : i ≤ j) : Size j f := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun z hz x => (h z hz x).trans
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_size x) hij) hc)⟩

theorem add (h : Size j f) (k : Size j g) : Size j fun z x => f z x+g z x := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨E,he,k⟩ := k
  refine ⟨C+E,add_nonneg hc he,fun z hz x => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h z hz x) (k z hz x)

theorem mul (h : Size i f) (k : Size j g) : Size (i+j) fun z x => f z x*g z x := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨E,he,k⟩ := k
  refine ⟨C*E,mul_nonneg hc he,fun z hz x => ?_⟩
  rw [norm_mul,zpow_add₀ (size_pos x).ne']
  calc _ ≤ (C*(1+‖x‖)^i)*(E*(1+‖x‖)^j) := mul_le_mul (h z hz x) (k z hz x) (norm_nonneg _)
        (mul_nonneg hc (zpow_nonneg (size_pos x).le _))
    _ = _ := by ring

theorem const (c : ℂ) : Size 0 fun _ _ => c :=
  ⟨‖c‖,norm_nonneg _,fun _ _ _ => by simp⟩

theorem scale (c : ℂ) (h : Size j f) : Size j fun z x => c*f z x := by
  simpa using (const c).mul h

theorem sub (h : Size j f) (k : Size j g) : Size j fun z x => f z x-g z x := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

end Size

/-- The photon energy at a point of the sector. -/
def energyAt (z : ℂ) (x : Fin 4 → ℝ) : ℂ := zeta*z*x 0
/-- The photon virtuality. -/
def virt (k : ℂ) (y : Fin 3 → ℝ) : ℂ := -k^2+((∑ i, y i^2 : ℝ):ℂ)
abbrev virtAt (z : ℂ) (x : Fin 4 → ℝ) : ℂ := virt (energyAt z x) (Fin.tail x)

theorem energy_parts (z : ℂ) (x : Fin 4 → ℝ) :
    (energyAt z x).re = (z.re-z.im/2)*x 0 ∧ (energyAt z x).im = (z.re/2+z.im)*x 0 := by
  constructor <;> simp only [energyAt,zeta,mul_re,mul_im,add_re,add_im,one_re,one_im,ofReal_re,
    ofReal_im,I_re,I_im] <;> ring

theorem time_le (x : Fin 4 → ℝ) : x 0^2 ≤ ‖x‖^2 := by
  have h := norm_le_pi_norm x 0
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem space_le (x : Fin 4 → ℝ) : (∑ i, Fin.tail x i^2) ≤ 3*‖x‖^2 := by
  have h (i : Fin 3) : Fin.tail x i^2 ≤ ‖x‖^2 := by
    have h := norm_le_pi_norm x i.succ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc _ ≤ ∑ _i : Fin 3, ‖x‖^2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem size_le (x : Fin 4 → ℝ) : ‖x‖^2 ≤ x 0^2+∑ i, Fin.tail x i^2 := by
  have hs : 0 ≤ x 0^2+∑ i, Fin.tail x i^2 := by positivity
  have h : ‖x‖ ≤ √(x 0^2+∑ i, Fin.tail x i^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.abs_le_sqrt ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · have : 0 ≤ ∑ i, Fin.tail x i^2 := by positivity
      linarith
    · have := Finset.single_le_sum (f:=fun i => Fin.tail x i^2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
      change x i.succ^2 ≤ _
      have h0 := sq_nonneg (x 0)
      change Fin.tail x i^2 ≤ _
      linarith
  calc _ ≤ √(x 0^2+∑ i, Fin.tail x i^2)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt hs

theorem energy_size : Size 1 energyAt := by
  refine ⟨6,by norm_num,fun z hz x => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hz
  obtain ⟨a,b⟩ := energy_parts z x
  have h0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [a,b,abs_mul,abs_mul,zpow_one]
  have ha : |z.re-z.im/2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : |z.re/2+z.im| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [abs_nonneg (x 0),mul_le_mul ha h0 (abs_nonneg _) zero_le_two,
    mul_le_mul hb h0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)]

theorem virt_size : Size 2 virtAt := by
  have h := (energy_size.mul energy_size).scale (-1)
  have hs : Size 2 fun _ x => ((∑ i, Fin.tail x i^2 : ℝ):ℂ) := by
    refine ⟨3,by norm_num,fun z _ x => ?_⟩
    rw [norm_real,Real.norm_of_nonneg (by positivity)]
    refine (space_le x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  refine (show Size 2 fun z x => _ from h.add hs) |> fun h => ?_
  convert h using 3
  unfold virtAt virt
  ring

theorem virt_height {z : ℂ} (hz : z ∈ sector) (x : Fin 4 → ℝ) :
    (x 0^2+∑ i, Fin.tail x i^2)/20 ≤ height (virtAt z x) := by
  obtain ⟨h1,h2,h3,h4⟩ := hz
  obtain ⟨a,b⟩ := energy_parts z x
  have hh : height (virtAt z x) =
      5/4*(z.re^2+4*z.re*z.im-z.im^2)*x 0^2+∑ i, Fin.tail x i^2 := by
    simp only [virtAt,virt,height,add_re,add_im,neg_re,neg_im,pow_two (energyAt z x),mul_re,mul_im,
      ofReal_re,ofReal_im,a,b]
    ring
  rw [hh]
  have hc : 1/25 ≤ z.re^2+4*z.re*z.im-z.im^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) h3,mul_nonneg (sub_nonneg.mpr h1) h3,
      sq_nonneg (z.re-1/2)]
  have hs : 0 ≤ ∑ i, Fin.tail x i^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (x 0))]

variable {P : Params}

/-- The closed cone swept by the photon virtuality. -/
def cone : Set ℂ := {K | 0 ≤ height K}

theorem virt_cone {z : ℂ} (hz : z ∈ sector) (x : Fin 4 → ℝ) : virtAt z x ∈ cone :=
  le_trans (by positivity) (virt_height hz x)

theorem cone_zone (hp : Regulated P) : cone ⊆ zone P := fun _ h =>
  (neg_lt_zero.mpr (pow_pos (QED.ChainPilot.Marked.Coil.Tube.Second.threshold_pos hp) 2)).trans_le h

theorem virt_low {z : ℂ} (hz : z ∈ sector) (x : Fin 4 → ℝ) :
    (1+‖x‖)^2/120 ≤ 1+‖virtAt z x‖ := by
  have h := virt_height hz x
  have hn : height (virtAt z x) ≤ 3*‖virtAt z x‖ := by
    unfold QFT.Fold.Extension.height
    linarith [Complex.re_le_norm (virtAt z x),neg_le_abs (virtAt z x).im,
      abs_im_le_norm (virtAt z x)]
  nlinarith [size_le x,sq_nonneg (‖x‖-1)]

/-- An insertion: analytic on the cone, with decay `|K|⁻³`. -/
structure Tame (q : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ q cone
  bound : ∃ B ≥ 0, ∀ K ∈ cone, ‖q K‖*(1+‖K‖)^3 ≤ B

variable {q : ℂ → ℂ}

theorem Tame.size (h : Tame q) : Size (-6) fun z x => q (virtAt z x) := by
  obtain ⟨B,hb,h⟩ := h.bound
  refine ⟨B*120^3,by positivity,fun z hz x => ?_⟩
  have h1 := h _ (virt_cone hz x)
  have h2 := pow_le_pow_left₀ (by positivity) (virt_low hz x) 3
  have h3 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg (q (virtAt z x)))).trans h1
  rw [zpow_neg,← div_eq_mul_inv,le_div_iff₀ (zpow_pos (size_pos x) _)]
  have e : (1+‖x‖)^(6:ℤ) = ((1+‖x‖)^2/120)^3*120^3 := by
    rw [show (6:ℤ) = ((6:ℕ):ℤ) by norm_num,zpow_natCast]
    ring
  rw [e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-! ### The electron denominator -/

def eden (m w : ℝ) (k : ℂ) (y : Fin 3 → ℝ) : ℂ := virt k y+m^2-w^2-2*w*k
abbrev edenAt (m w : ℝ) (z : ℂ) (x : Fin 4 → ℝ) : ℂ := eden m w (energyAt z x) (Fin.tail x)

theorem off_axis {z : ℂ} (hz : z ∈ sector) (x : Fin 4 → ℝ) (A : ℝ) :
    (A+|x 0|)/13 ≤ ‖(A:ℂ)-energyAt z x‖ ∧ (A+|x 0|)/13 ≤ ‖(A:ℂ)+energyAt z x‖ := by
  obtain ⟨h1,h2,h3,h4⟩ := hz
  obtain ⟨a,b⟩ := energy_parts z x
  have ha : |(energyAt z x).re| ≤ 2*|x 0| := by
    rw [a,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  have hb : |x 0|/4 ≤ |(energyAt z x).im| := by
    rw [b,abs_mul,abs_of_nonneg (by linarith : 0 ≤ z.re/2+z.im)]
    nlinarith [abs_nonneg (x 0)]
  constructor
  · have r := (le_abs_self _).trans (abs_re_le_norm ((A:ℂ)-energyAt z x))
    have i := abs_im_le_norm ((A:ℂ)-energyAt z x)
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,zero_sub,abs_neg] at r i
    linarith [le_abs_self (energyAt z x).re]
  · have r := (le_abs_self _).trans (abs_re_le_norm ((A:ℂ)+energyAt z x))
    have i := abs_im_le_norm ((A:ℂ)+energyAt z x)
    simp only [add_re,add_im,ofReal_re,ofReal_im,zero_add] at r i
    linarith [neg_abs_le (energyAt z x).re]

theorem eden_low {m w : ℝ} (hw : |w| < m) :
    ∃ c > 0, ∀ z ∈ sector, ∀ x, c*(1+‖x‖)^2 ≤ ‖edenAt m w z x‖ := by
  have hm : 0 < m := (abs_nonneg _).trans_lt hw
  set u := 1-|w|/m with hu
  have hu0 : 0 < u := by rw [hu,sub_pos,div_lt_one hm]; exact hw
  have hwm : |w| = (1-u)*m := by rw [hu]; field_simp; ring
  refine ⟨u^2*min (m^2) 1/338,by positivity,fun z hz x => ?_⟩
  set S := ∑ i, Fin.tail x i^2 with hS
  have hs : 0 ≤ S := by positivity
  set E := √(m^2+S) with hE
  have hE2 : E^2 = m^2+S := Real.sq_sqrt (by positivity)
  have hEm : m ≤ E := Real.le_sqrt_of_sq_le (by linarith)
  have hd : edenAt m w z x = (((E-w:ℝ):ℂ)-energyAt z x)*(((E+w:ℝ):ℂ)+energyAt z x) := by
    have h : ((E:ℂ))^2 = m^2+S := by exact_mod_cast hE2
    simp only [edenAt,eden,virt,← hS]
    push_cast
    linear_combination -h
  have hu1 : 0 ≤ 1-u := by rw [hu]; simp; positivity
  have hle : |w| ≤ (1-u)*E := by rw [hwm]; exact mul_le_mul_of_nonneg_left hEm hu1
  have h1 : u*E ≤ E-w := by linarith [le_abs_self w]
  have h2 : u*E ≤ E+w := by linarith [neg_abs_le w]
  have hE0 : 0 < E := hm.trans_le hEm
  have hu2 : u ≤ 1 := by linarith
  have g1 := (off_axis hz x (E-w)).1
  have g2 := (off_axis hz x (E+w)).2
  have t0 := abs_nonneg (x 0)
  have k1 : u*(E+|x 0|)/13 ≤ ‖((E-w:ℝ):ℂ)-energyAt z x‖ := by
    refine le_trans ?_ g1
    have := mul_le_mul_of_nonneg_right hu2 t0
    linarith
  have k2 : u*(E+|x 0|)/13 ≤ ‖((E+w:ℝ):ℂ)+energyAt z x‖ := by
    refine le_trans ?_ g2
    have := mul_le_mul_of_nonneg_right hu2 t0
    linarith
  rw [hd,norm_mul]
  refine le_trans ?_ (mul_le_mul k1 k2 (by positivity) (norm_nonneg _))
  have h3 : min (m^2) 1*(1+‖x‖)^2 ≤ 2*(E+|x 0|)^2 := by
    have h4 : 1+‖x‖^2 ≥ (1+‖x‖)^2/2 := by nlinarith [sq_nonneg (‖x‖-1)]
    have h5 : min (m^2) 1*(1+‖x‖^2) ≤ m^2+‖x‖^2 := by
      have h6 := min_le_left (m^2) 1
      have h7 := mul_le_mul_of_nonneg_right (min_le_right (m^2) 1) (sq_nonneg ‖x‖)
      linarith
    have h8 : m^2+‖x‖^2 ≤ (E+|x 0|)^2 := by
      have := size_le x
      rw [← hS] at this
      nlinarith [sq_abs (x 0),mul_nonneg hE0.le t0]
    have h9 : 0 < min (m^2) 1 := by positivity
    nlinarith
  calc _ = u^2*(min (m^2) 1*(1+‖x‖)^2)/338 := by ring
    _ ≤ u^2*(2*(E+|x 0|)^2)/338 := by gcongr
    _ = _ := by ring

theorem eden_ne {m w : ℝ} (hw : |w| < m) {z : ℂ} (hz : z ∈ sector) (x : Fin 4 → ℝ) :
    edenAt m w z x ≠ 0 := by
  obtain ⟨c,hc,h⟩ := eden_low hw
  exact norm_pos_iff.mp (lt_of_lt_of_le (by have := size_pos x; positivity) (h z hz x))

theorem eden_size {m w : ℝ} (hw : |w| < m) : Size (-2) fun z x => (edenAt m w z x)⁻¹ := by
  obtain ⟨c,hc,h⟩ := eden_low hw
  refine ⟨c⁻¹,by positivity,fun z hz x => ?_⟩
  have hx := size_pos x
  rw [norm_inv,zpow_neg,← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h z hz x)

/-! ### The two integrands -/

/-- Numerator of the rest matrix element. -/
def topAt (m w : ℝ) (k K : ℂ) : ℂ := -3*m*K+K*w+3*K*k-2*w*k^2

/-- The self-energy integrand at rest, with insertion function `q`. -/
def selfRest (q : ℂ → ℂ) (m w : ℝ) (k : ℂ) (y : Fin 3 → ℝ) : ℂ :=
  q (virt k y)*(topAt m w k (virt k y)*(eden m w k y)⁻¹)

/-- The vertex integrand at rest and zero transfer: the derivative of `selfRest` in `w`. -/
def vertRest (q : ℂ → ℂ) (m w : ℝ) (k : ℂ) (y : Fin 3 → ℝ) : ℂ :=
  q (virt k y)*((virt k y-2*k^2)*(eden m w k y)⁻¹+
    topAt m w k (virt k y)*(2*w+2*k)*((eden m w k y)⁻¹*(eden m w k y)⁻¹))

variable {m w : ℝ}

theorem top_size (m w : ℝ) : Size 3 fun z x => topAt m w (energyAt z x) (virtAt z x) := by
  have a := (virt_size.scale (-3*m)).mono (show (2:ℤ) ≤ 3 by norm_num)
  have b := (virt_size.scale (w:ℂ)).mono (show (2:ℤ) ≤ 3 by norm_num)
  have c := ((virt_size.mul energy_size).scale 3)
  have d := ((energy_size.mul energy_size).scale (2*w)).mono (show (1+1:ℤ) ≤ 3 by norm_num)
  convert ((a.add b).add c).sub d using 3
  unfold topAt
  ring

theorem energy_cont (z : ℂ) :
    Continuous (fun x => energyAt z x) := by
  unfold energyAt
  fun_prop

theorem virt_cont (z : ℂ) : Continuous (virtAt z) := by
  unfold virtAt virt energyAt Fin.tail
  fun_prop

theorem eden_cont (m w : ℝ) (z : ℂ) : Continuous (edenAt m w z) := by
  unfold edenAt eden virt energyAt Fin.tail
  fun_prop

theorem point_eq (z : ℂ) (t : ℝ) (y : Fin 3 → ℝ) :
    zeta*z*t = energyAt z (Fin.cons t y) ∧ y = Fin.tail (Fin.cons t y : Fin 4 → ℝ) := by
  simp [energyAt]

theorem q_diff (hq : Tame q) {z : ℂ} (hz : z ∈ sector) (t : ℝ)
    (y : Fin 3 → ℝ) : DifferentiableAt ℂ (fun k => q (virt k y)) (zeta*z*t) := by
  have h := virt_cone hz (Fin.cons t y)
  simp only [virtAt] at h
  rw [← (point_eq z t y).1,← (point_eq z t y).2] at h
  refine DifferentiableAt.comp (g:=q) _ (hq.analytic _ h).differentiableAt ?_
  unfold virt
  fun_prop

theorem eden_diff (hw : |w| < m) {z : ℂ} (hz : z ∈ sector) (t : ℝ) (y : Fin 3 → ℝ) :
    DifferentiableAt ℂ (fun k => (eden m w k y)⁻¹) (zeta*z*t) := by
  have h := eden_ne hw hz (Fin.cons t y)
  simp only [edenAt] at h
  rw [← (point_eq z t y).1,← (point_eq z t y).2] at h
  refine DifferentiableAt.inv ?_ h
  unfold eden virt
  fun_prop

theorem q_cont (hq : Tame q) {z : ℂ} (hz : z ∈ sector) :
    Continuous fun x => q (virtAt z x) :=
  hq.analytic.continuousOn.comp_continuous (virt_cont z) fun x => virt_cone hz x

theorem self_rotates (hq : Tame q) (hw : |w| < m) :
    Rotates (selfRest q m w) := by
  refine ⟨fun z hz t y => ?_,fun z hz => ?_,?_⟩
  · refine (q_diff hq hz t y).mul (DifferentiableAt.mul ?_ (eden_diff hw hz t y))
    unfold topAt virt
    fun_prop
  · refine (q_cont hq hz).mul (Continuous.mul ?_
      ((eden_cont m w z).inv₀ fun x => eden_ne hw hz x))
    unfold topAt virt Fin.tail
    fun_prop
  · obtain ⟨C,_,h⟩ := (hq.size).mul ((top_size m w).mul (eden_size hw))
    exact ⟨C,h⟩

theorem vert_rotates (hq : Tame q) (hw : |w| < m) :
    Rotates (vertRest q m w) := by
  refine ⟨fun z hz t y => ?_,fun z hz => ?_,?_⟩
  · have he := eden_diff hw hz t y
    refine (q_diff hq hz t y).mul ((DifferentiableAt.mul ?_ he).add
      (DifferentiableAt.mul ?_ (he.mul he)))
    · unfold virt
      fun_prop
    · unfold topAt virt
      fun_prop
  · have he := (eden_cont m w z).inv₀ fun x => eden_ne hw hz x
    refine (q_cont hq hz).mul ((Continuous.mul ?_ he).add (Continuous.mul ?_ (he.mul he)))
    · unfold virt Fin.tail
      fun_prop
    · unfold topAt virt Fin.tail
      fun_prop
  · have a := virt_size.sub ((energy_size.mul energy_size).scale 2)
    have b := (Size.const (2*w)).mono (show (0:ℤ) ≤ 1 by norm_num) |>.add (energy_size.scale 2)
    have c := (a.mul (eden_size hw)).add ((((top_size m w).mul b).mul
      ((eden_size hw).mul (eden_size hw))).mono (show (3+1+(-2+-2):ℤ) ≤ 2+-2 by norm_num))
    obtain ⟨C,_,h⟩ := ((hq.size).mul c).mono (show (-6+(2+-2):ℤ) ≤ -5 by norm_num)
    refine ⟨C,fun z hz x => (le_of_eq (congrArg norm ?_)).trans (h z hz x)⟩
    change q _ * ((virt _ _-2*energyAt z x^2)*_+_) = q _ * _
    rw [pow_two (energyAt z x)]
    rfl

end
end QED.FourLoop.Shares
end
