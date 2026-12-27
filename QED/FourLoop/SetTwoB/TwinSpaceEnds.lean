/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceForms
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The boundary values of the forty relations

Every term of a certificate has an expansion at `t = s`, with `1/d²`, `1/d`, `log d` and a constant,
and an expansion at infinity, with `t`, `t log t`, `log² t`, `log t` and a constant. The two limits
in the derivatives of the finite parts are the sums of the constants, if the other sums vanish.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Ends
open Forms Large
variable {s t d : ℝ} {f g : ℝ → ℝ}

theorem small_pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
theorem small_id : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
theorem small_log : Tendsto (fun d : ℝ => d * log d) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero one_pos
  simpa only [rpow_one, mul_comm] using h

/-! ### Three orders at equal squares -/

/-- The expansion `p 0 + p 1 d + p 2 d² log d + p 3 d²` with an error `o(d²)`. -/
def Jet (f : ℝ → ℝ) (p : Fin 4 → ℝ) : Prop :=
  Tendsto (fun d => (f d - (p 0 + p 1 * d + p 2 * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0) (𝓝 (p 3))

/-- The product of two expansions, the second without a logarithm. -/
theorem Jet.mul {p q : Fin 4 → ℝ} (hf : Jet f p) (hg : Jet g q) (hq : q 2 = 0) :
    Jet (fun d => f d * g d) ![p 0 * q 0, p 0 * q 1 + p 1 * q 0, p 2 * q 0,
      p 3 * q 0 + p 1 * q 1 + p 0 * q 3] := by
  have i := small_id
  have l := small_log
  have h := ((((hf.mul_const (q 0)).add ((i.mul hf).mul_const (q 1))).add
    ((((i.const_mul (p 1)).const_add (p 0)).add ((i.mul l).const_mul (p 2))).mul hg)).add
      ((((i.mul i).mul hf).mul hg).add ((l.const_mul (p 2)).mul_const (q 1)))).add_const
        (p 1 * q 1)
  unfold Jet
  simp only [Matrix.cons_val]
  convert h.congr' ?_ using 2
  · ring
  · filter_upwards [small_pos] with d hd
    rw [hq]
    field_simp
    ring

/-- The expansion of a function with two derivatives. -/
theorem jet_smooth {F G : ℝ → ℝ} {G' : ℝ} (hs : 0 < s) (hF : ∀ t, 0 < t → HasDerivAt F (G t) t)
    (hG : HasDerivAt G G' s) : Jet (fun d => F (s + d)) ![F s, G s, 0, G' / 2] := by
  have a : Tendsto (fun d => (G (s + d) - G s) / (2 * d)) (𝓝[>] 0) (𝓝 (G' / 2)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hG).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => hx.ne')
    refine (h.div_const 2).congr' ?_
    filter_upwards [small_pos] with d hd
    simp only [smul_eq_mul]
    field_simp
  have hc : ContinuousAt F s := (hF s hs).continuousAt
  have key := HasDerivAt.lhopital_zero_nhdsGT (f := fun d => F (s + d) - (F s + G s * d))
    (f' := fun d => G (s + d) - G s) (g := fun d => d ^ 2) (g' := fun d => 2 * d) (a := 0)
    (l := 𝓝 (G' / 2)) ?_ ?_ ?_ ?_ ?_ a
  · unfold Jet
    simpa using key
  · filter_upwards [small_pos] with d hd
    exact (((hF (s + d) (by positivity)).comp_const_add s d).fun_sub
      (((hasDerivAt_id' d).const_mul (G s)).const_add (F s))).congr_deriv (by ring)
  · exact .of_forall fun d => ((hasDerivAt_id' d).fun_pow 2).congr_deriv (by simp)
  · filter_upwards [small_pos] with d hd
    positivity
  · have h : ContinuousAt (fun d => F (s + d) - (F s + G s * d)) 0 := by
      refine ContinuousAt.sub (ContinuousAt.comp (g := F) (by simpa using hc) (by fun_prop))
        (by fun_prop)
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · have := (small_id.pow 2)
    simpa using this

/-- The second derivative of `arc`. -/
def arcDD (t : ℝ) : ℝ := (t * (t + 4) - (t + 2) * (2 * t + 4)) / (t * (t + 4)) ^ 2 * Tele.arc t +
  Tele.slope t * arcD t

theorem arcD_deriv (ht : 0 < t) : HasDerivAt arcD (arcDD t) t :=
  ((slope_deriv ht).fun_mul (Tele.arc_deriv ht)).const_add 1

/-- The expansions of the three averages with a pole. -/
def jetOne (s : ℝ) : Fin 4 → ℝ :=
  ![Diag.joined 0 s s, Edge.tiltOne s, Edge.gamma s / (2 * s), Edge.bend s]
@[inherit_doc jetOne]
def jetTwo (s : ℝ) : Fin 4 → ℝ :=
  ![Edge.twoAt s, Edge.tiltTwo s, -Edge.gamma s / (8 * s), Edge.bendTwo s]
@[inherit_doc jetOne]
def jetRight (s : ℝ) : Fin 4 → ℝ :=
  ![Edge.rightAt s, Edge.tiltRight s, Edge.gamma s / 2, Edge.bendRight s]

/-- The expansion of `arc`. -/
def jetArc (s : ℝ) : Fin 4 → ℝ := ![Tele.arc s, arcD s, 0, arcDD s / 2]

/-- The product with the expansion of `arc`. -/
def withArc (s : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * Tele.arc s, p 0 * arcD s + p 1 * Tele.arc s, p 2 * Tele.arc s,
    p 3 * Tele.arc s + p 1 * arcD s + p 0 * (arcDD s / 2)]

/-- The expansions of the functions which occur with a pole. -/
def jet (c : Fin 16) (s : ℝ) : Fin 4 → ℝ :=
  ![![1, 0, 0, 0], 0, 0, jetArc s, jetOne s, jetTwo s, jetRight s, 0, 0, 0, withArc s (jetOne s),
    withArc s (jetTwo s), withArc s (jetRight s), 0, 0, 0] c

/-- The numbers of these functions. -/
def poled (c : Fin 16) : Bool :=
  ![true, false, false, true, true, true, true, false, false, false, true, true, true, false,
    false, false] c

theorem Jet.congr {p : Fin 4 → ℝ} (h : Jet f p) (hg : ∀ d, 0 < d → g d = f d) : Jet g p := by
  refine Tendsto.congr' ?_ h
  filter_upwards [small_pos] with d hd
  rw [hg d hd]

theorem arc_jet (hs : 0 < s) : Jet (fun d => Tele.arc (s + d)) (jetArc s) :=
  jet_smooth hs (fun _ => Tele.arc_deriv) (arcD_deriv hs)

theorem jet_arc (hs : 0 < s) {p : Fin 4 → ℝ} (h : Jet f p) :
    Jet (fun d => f d * Tele.arc (s + d)) (withArc s p) := by
  have h := h.mul (arc_jet hs) (by simp [jetArc])
  convert h using 1
  simp only [withArc, jetArc, Matrix.cons_val]

theorem jet_comp (hs : 0 < s) (c : Fin 16) (hc : poled c = true) :
    Jet (fun d => Tele.comp c s (s + d)) (jet c s) := by
  obtain ⟨h₁, h₂, h₃⟩ := Edge.second_limits hs
  have a := arc_jet hs
  have j₁ : Jet (fun d => average 0 0 1 s (s + d)) (jetOne s) := h₁
  have j₂ : Jet (fun d => average 0 0 2 s (s + d)) (jetTwo s) := h₂
  have j₃ : Jet (fun d => average 0 (-1) 1 s (s + d)) (jetRight s) := h₃
  have hc' : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
    revert c; decide
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have j : Jet (fun _ => 1) ![1, 0, 0, 0] := by simp [Jet]
    have e : jet 0 s = ![1, 0, 0, 0] := rfl
    rw [e]
    exact j.congr fun _ _ => rfl
  · have e : jet 3 s = jetArc s := rfl
    rw [e]
    exact a.congr fun _ _ => rfl
  · have e : jet 4 s = jetOne s := rfl
    rw [e]
    exact j₁.congr fun _ _ => rfl
  · have e : jet 5 s = jetTwo s := rfl
    rw [e]
    exact j₂.congr fun _ _ => rfl
  · have e : jet 6 s = jetRight s := rfl
    rw [e]
    exact j₃.congr fun _ _ => rfl
  · have e : jet 10 s = withArc s (jetOne s) := rfl
    rw [e]
    exact (jet_arc hs j₁).congr fun _ _ => rfl
  · have e : jet 11 s = withArc s (jetTwo s) := rfl
    rw [e]
    exact (jet_arc hs j₂).congr fun _ _ => rfl
  · have e : jet 12 s = withArc s (jetRight s) := rfl
    rw [e]
    exact (jet_arc hs j₃).congr fun _ _ => rfl

/-! ### Expansions at `t = s` with poles -/

/-- The expansion `v 0/d² + v 1/d + v 2 log d + v 3` with an error `o(1)`. -/
def Start (f : ℝ → ℝ) (v : Fin 4 → ℝ) : Prop :=
  Tendsto (fun d => f d - (v 0 / d ^ 2 + v 1 / d + v 2 * log d + v 3)) (𝓝[>] 0) (𝓝 0)

theorem Start.add {v w : Fin 4 → ℝ} (hf : Start f v) (hg : Start g w) :
    Start (fun d => f d + g d) (v + w) := by
  have h := Tendsto.add hf hg
  rw [add_zero] at h
  refine h.congr fun d => ?_
  simp only [Pi.add_apply]; ring

theorem Start.smul {v : Fin 4 → ℝ} (hf : Start f v) (c : ℝ) : Start (fun d => c * f d) (c • v) := by
  have h := Tendsto.const_mul c hf
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Start.limit {v : Fin 4 → ℝ} (hf : Start f v) (h₀ : v 0 = 0) (h₁ : v 1 = 0) (h₂ : v 2 = 0) :
    Tendsto f (𝓝[>] 0) (𝓝 (v 3)) := by
  have h := Tendsto.add_const (v 3) hf
  rw [zero_add] at h
  refine h.congr fun d => ?_
  rw [h₀, h₁, h₂]; ring

theorem Start.congr {v : Fin 4 → ℝ} (hf : Start f v) (h : ∀ d, g d = f d) : Start g v :=
  Tendsto.congr (fun d => by rw [h d]) hf

theorem start_const {x : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 x)) : Start f ![0, 0, 0, x] := by
  have h := h.sub_const x
  rw [sub_self] at h
  refine h.congr fun d => ?_
  simp

theorem start_log (c : ℝ) : Start (fun d => c * log d) ![0, 0, c, 0] := by
  refine tendsto_const_nhds.congr fun d => ?_
  simp

/-- The expansion of one term of a certificate at `t = s`. -/
def startTerm (m : Fin 12) (c : Fin 16) (s : ℝ) : Fin 4 → ℝ :=
  if m = 10 then ![0, jet c s 0, 0, jet c s 1] else if m = 11 then jet c s else
    ![0, 0, 0, Tele.power m s s * whole c s s]

/-- The condition for a term with a pole. -/
def startOk (m : Fin 12) (c : Fin 16) : Bool := decide (m < 10) || poled c

theorem start_term (hs : 0 < s) (m : Fin 12) (c : Fin 16) (h : startOk m c = true) :
    Start (fun d => Tele.power m s (s + d) * Tele.comp c s (s + d)) (startTerm m c s) := by
  have i := small_id
  have l := small_log
  have e (d : ℝ) : s + d - s = d := add_sub_cancel_left s d
  by_cases h₁ : m = 10
  · subst h₁
    have j : Tendsto _ _ _ := jet_comp hs c (by simpa [startOk] using h)
    have k := (i.mul j).add (l.const_mul (jet c s 2))
    rw [zero_mul, mul_zero, add_zero] at k
    refine k.congr' ?_
    filter_upwards [small_pos] with d hd
    simp only [startTerm, ite_true, Matrix.cons_val]
    change _ = 1 / (s + d - s) * _ - _
    rw [e]
    field_simp
    ring
  by_cases h₂ : m = 11
  · subst h₂
    have j : Tendsto _ _ _ := jet_comp hs c (by simpa [startOk] using h)
    have k := j.sub_const (jet c s 3)
    rw [sub_self] at k
    refine k.congr' ?_
    filter_upwards [small_pos] with d hd
    simp only [startTerm, h₁, ite_true, ite_false]
    change _ = 1 / (s + d - s) ^ 2 * _ - _
    rw [e]
    field_simp
    ring
  · rw [startTerm, ite_eq_right h₁, ite_eq_right h₂]
    refine start_const ?_
    have p : ContinuousAt (Tele.power m s) s := by
      have h₃ : s ≠ 0 := hs.ne'
      have h₄ : s + 4 ≠ 0 := by positivity
      have h₅ : s + s + 4 ≠ 0 := by positivity
      have h₆ : m < 10 := by omega
      unfold Tele.power
      fin_cases m <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first
          | fun_prop (disch := positivity)
          | exact absurd rfl h₁
          | exact absurd rfl h₂
    have q := (Pilot.line_limit (whole_glides c).cont).tendsto_at (mem_Ioi.mpr hs)
    have r : Tendsto (fun d => Tele.power m s (s + d)) (𝓝[>] 0) (𝓝 (Tele.power m s s)) := by
      have a : Tendsto (fun d : ℝ => s + d) (𝓝[>] 0) (𝓝 s) := by simpa using i.const_add s
      exact p.tendsto.comp a
    refine (r.mul q).congr' ?_
    filter_upwards [small_pos] with d hd
    rw [whole_eq hs (by linarith)]

/-- The sum of a list of expansions, for the terms of a certificate. -/
def total {n : ℕ} (x : ℝ) (T : Fin 12 → Fin 16 → Fin n → ℝ) :
    List (Fin 16 × Fin 12 × Tele.Coef) → Fin n → ℝ
  | [] => 0
  | r :: l => r.2.2.val x • T r.2.1 r.1 + total x T l

/-- The sum over a row of the matrix. -/
def rowTotal {n : ℕ} (x : ℝ) (h : Fin 40 → Fin n → ℝ) : List (Fin 40 × Tele.Coef) → Fin n → ℝ
  | [] => 0
  | r :: l => r.2.val x • h r.1 + rowTotal x h l

theorem rowTotal_eq {n : ℕ} (x : ℝ) (h : Fin 40 → Fin n → ℝ) (i : Fin n) : ∀ l,
    ∑ j, Tele.entryAt l j x * h j i = rowTotal x h l i
  | [] => by simp [Tele.entryAt, rowTotal]
  | r :: l => by
    have ih := rowTotal_eq x h i l
    simp only [Tele.entryAt, rowTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ih, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    simp

theorem start_tail (hs : 0 < s) : ∀ l : List (Fin 16 × Fin 12 × Tele.Coef),
    (∀ r ∈ l, startOk r.2.1 r.1 = true) → Start (fun d => Tele.tailVal s (s + d) l)
      (total (Tele.root s) (fun m c => startTerm m c s) l)
  | [], _ => by
    refine tendsto_const_nhds.congr fun d => ?_
    simp [Tele.tailVal, total]
  | r :: l, h => ((start_term hs r.2.1 r.1 (h r (by simp))).smul (r.2.2.val (Tele.root s))).add
      (start_tail hs l fun q hq => h q (by simp [hq]))

/-- The expansion of the boundary function at `t = s`. -/
def startSum (k : Fin 40) (s : ℝ) : Fin 4 → ℝ :=
  total (Tele.root s) (fun m c => startTerm m c s) (Tele.certs k) +
    startTerm (Tele.shape k).2 (Tele.shape k).1 s +
      ![0, 0, rowTotal (Tele.root s) (fun j _ => residue j s) (Tele.row k) (0 : Fin 1) -
        residueD k s, 0]

theorem start_sum (hs : 0 < s) (k : Fin 40) : Start (startAt k s) (startSum k s) := by
  have h₁ : ∀ k, ∀ r ∈ Tele.certs k, startOk r.2.1 r.1 = true := by decide +kernel
  have h₂ : ∀ k, startOk (Tele.shape k).2 (Tele.shape k).1 = true := by decide
  refine Start.congr (((start_tail hs _ (h₁ k)).add (start_term hs _ _ (h₂ k))).add
    (start_log (rowTotal (Tele.root s) (fun j _ => residue j s) (Tele.row k) (0 : Fin 1) -
      residueD k s))) fun d => ?_
  rw [startAt, ← rowTotal_eq, sub_mul, Finset.sum_mul]
  simp only [Tele.cert, Tele.tail, Tele.form, Tele.matrix, mul_assoc]
  ring

/-! ### Expansions at infinity -/

/-- The expansion `v 0 t + v 1 t log t + v 2 log² t + v 3 log t + v 4` with an error `o(1)`. -/
def End (f : ℝ → ℝ) (v : Fin 5 → ℝ) : Prop := Tendsto (fun t => f t - (v 0 * t +
  v 1 * (t * log t) + v 2 * log t ^ 2 + v 3 * log t + v 4)) atTop (𝓝 0)

theorem End.add {v w : Fin 5 → ℝ} (hf : End f v) (hg : End g w) :
    End (fun t => f t + g t) (v + w) := by
  have h := Tendsto.add hf hg
  rw [add_zero] at h
  refine h.congr fun t => ?_
  simp only [Pi.add_apply]; ring

theorem End.smul {v : Fin 5 → ℝ} (hf : End f v) (c : ℝ) : End (fun t => c * f t) (c • v) := by
  have h := Tendsto.const_mul c hf
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem End.congr {v w : Fin 5 → ℝ} (hf : End f v) (h : ∀ᶠ t in atTop, g t = f t) (e : w = v) :
    End g w := by
  subst e
  refine Tendsto.congr' ?_ hf
  filter_upwards [h] with t ht
  rw [ht]

theorem End.limit {v : Fin 5 → ℝ} (hf : End f v) (h₀ : v 0 = 0) (h₁ : v 1 = 0) (h₂ : v 2 = 0)
    (h₃ : v 3 = 0) : Tendsto f atTop (𝓝 (v 4)) := by
  have h := Tendsto.add_const (v 4) hf
  rw [zero_add] at h
  refine h.congr fun t => ?_
  rw [h₀, h₁, h₂, h₃]; ring

theorem log_small : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
  have h := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

theorem inv_small : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero

/-- Two orders with an error of the third order. -/
theorem leads_limit {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) (hs : 0 < s) :
    ∃ c, Tendsto (fun t => t ^ 2 * (f s t - (a₀ s + a₁ s / t))) atTop (𝓝 c) := by
  obtain ⟨A, hA, a⟩ := h
  have h := (hA s hs).limit 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    (a s hs).1, (a s hs).2] at h
  exact ⟨_, h⟩

/-- A function with four coefficients, and `t` times this function. -/
theorem grows_end {f : ℝ → ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ → ℝ} (h : Grows f a₀ a₁ b₀ b₁) (hs : 0 < s) :
    End (f s) ![0, 0, 0, b₀ s, a₀ s] ∧
      End (fun t => t * f s t) ![a₀ s, b₀ s, 0, b₁ s, a₁ s] := by
  obtain ⟨X, Y, hX, hY, e⟩ := h
  obtain ⟨c, hc⟩ := leads_limit hX hs
  obtain ⟨c', hc'⟩ := leads_limit hY hs
  have i := inv_small
  have l := log_small
  constructor
  · have k := ((((hc.mul i).mul i).add (i.const_mul (a₁ s))).add ((hc'.mul l).mul i)).add
      (l.const_mul (b₁ s))
    simp only [mul_zero, add_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ : t ≠ 0 := (hs.trans ht).ne'
    simp only [Matrix.cons_val]
    rw [e s t hs ht]
    field_simp
    ring
  · have k := (hc.mul i).add (hc'.mul l)
    simp only [mul_zero, add_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ : t ≠ 0 := (hs.trans ht).ne'
    simp only [Matrix.cons_val]
    rw [e s t hs ht]
    field_simp
    ring

/-- The expansions of the sixteen functions, multiplied by one of the simple poles. -/
def endPole (c : Fin 16) : Fin 5 → ℝ :=
  ![0, ![0, 0, 0, 0, 1], 0, ![0, 0, 0, 1, 0], 0, 0, 0, 0, 0, 0, 0, 0, ![0, 0, 0, 1, 0], 0, 0, 0] c

/-- The expansions of the sixteen functions. -/
def endOne (c : Fin 16) (s : ℝ) : Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 2], ![0, 0, 0, 1, 0], ![0, 1, 0, 2, 2], 0, 0,
    ![0, 0, 0, 0, 1], 0, 0, 0, ![0, 0, 0, 1, 0], 0, ![0, 1, 0, 2, 2], ![0, 0, 0, phi s, 0], 0, 0] c

/-- The expansions of the functions multiplied by `t`. -/
def endTimes (c : Fin 16) (s : ℝ) : Fin 5 → ℝ :=
  ![![1, 0, 0, 0, 0], 0, ![0, 1, 0, 0, 2], 0, ![0, 0, 0, 0, 1], 0, ![1, 0, 0, 0, 0],
    ![0, 0, 0, 0, phi s], 0, 0, ![0, 1, 0, 1, 2], ![0, 0, 0, 1, 0], 0, 0, 0, 0] c

/-- The expansion of one term of a certificate at infinity. -/
def endTerm (m : Fin 12) (c : Fin 16) (s : ℝ) : Fin 5 → ℝ :=
  if m = 0 then endOne c s else if m = 1 then endTimes c s else
    if m = 2 then (if c = 4 then ![1, 0, 0, 0, -1] else ![0, 0, 0, 0, 1]) else
      if m = 5 ∨ m = 11 then 0 else endPole c

/-- The condition for a term with an expansion. -/
def endOk (m : Fin 12) (c : Fin 16) : Bool :=
  decide (m = 0 ∨ m = 1 ∧ (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11) ∨ m = 2 ∧ (c = 4 ∨ c = 5) ∨ m = 4 ∨ m = 5 ∧ c = 3 ∨ m = 7 ∨ m = 8 ∧ (c = 13 ∨ c = 14) ∨
      m = 9 ∨
      m = 10 ∨ m = 11 ∧ (c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12))

theorem leads_pole {m : Fin 12} (hm : m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 10) :
    ∃ a : ℝ → ℝ, Leads (fun s t => t * Tele.power m s t) (fun _ => 1) a ∧
      Leads (Tele.power m) (fun _ => 0) fun _ => 1 := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨_, leads_power 0 0 fun s t _ _ => by simp [Tele.power]⟩
  · exact ⟨_, leads_power 4 0 fun s t _ _ => by simp [Tele.power]⟩
  · refine ⟨_, leads_power 4 1 fun s t _ _ => ?_⟩
    change 1 / (s + t + 4) = _; rw [one_div]; congr 1; ring
  · refine ⟨_, leads_power 0 (-1) fun s t _ _ => ?_⟩
    change 1 / (t - s) = _; rw [one_div]; congr 1; ring

theorem vec {a b c d e a' b' c' d' e' : ℝ} (h₀ : a = a') (h₁ : b = b') (h₂ : c = c') (h₃ : d = d')
    (h₄ : e = e') : (![a, b, c, d, e] : Fin 5 → ℝ) = ![a', b', c', d', e'] := by
  rw [h₀, h₁, h₂, h₃, h₄]

theorem vec_zero : (0 : Fin 5 → ℝ) = ![0, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> rfl

/-- The coefficients of the averages, without the names of the second ones. -/
theorem leads_average (c : Fin 16) (hc : 4 ≤ c ∧ c ≤ 9) :
    ∃ a₁, Leads (Tele.comp c) (fun _ => if c = 6 then 1 else 0) a₁ := by
  have h : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by revert c; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, leads_one⟩
  · exact ⟨_, leads_zero 0 (j := 0) (k := 2) (by norm_num)⟩
  · exact ⟨_, leads_right⟩
  · exact ⟨_, leads_first⟩
  · exact ⟨_, leads_zero 0 (j := 1) (k := 1) (by norm_num)⟩
  · exact ⟨_, leads_zero 1 (j := 1) (k := 1) (by norm_num)⟩

theorem times_arc (c c' : Fin 16) (h : 4 ≤ c ∧ c ≤ 9) (h' : c'.val = c.val + 6) (s t : ℝ) :
    Tele.comp c' s t = Tele.comp c s t * Tele.arc t := by
  have : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by clear h'; revert c; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : c' = 10 := Fin.ext h'
    rfl
  · obtain rfl : c' = 11 := Fin.ext h'
    rfl
  · obtain rfl : c' = 12 := Fin.ext h'
    rfl
  · obtain rfl : c' = 13 := Fin.ext h'
    rfl
  · obtain rfl : c' = 14 := Fin.ext h'
    rfl
  · obtain rfl : c' = 15 := Fin.ext h'
    rfl

theorem later (hs : 0 < s) : ∀ᶠ t in atTop, s < t ∧ 0 < t :=
  (eventually_gt_atTop s).mono fun _ h => ⟨h, hs.trans h⟩

theorem cases_comp (c : Fin 16) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ (4 ≤ c ∧ c ≤ 9) ∨
    ∃ b : Fin 16, (4 ≤ b ∧ b ≤ 9) ∧ c.val = b.val + 6 := by
  revert c; decide

local macro "vec_tac" : tactic =>
  `(tactic| (funext i; fin_cases i <;> simp [endPole, endOne, endTimes]))

/-- One of the simple poles times one of the functions. -/
theorem end_pole (hs : 0 < s) {m : Fin 12} (hm : m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 10) (c : Fin 16) :
    End (fun t => Tele.power m s t * Tele.comp c s t) (endPole c) := by
  obtain ⟨a, r, p⟩ := leads_pole hm
  have l := later hs
  rcases cases_comp c with rfl | rfl | rfl | rfl | hc | ⟨b, hb, hc⟩
  · exact (grows_end (.of_leads p) hs).1.congr (.of_forall fun t => mul_one _) (by vec_tac)
  · exact (grows_end ((Grows.of_leads leads_root).mul r) hs).1.congr
      (l.mono fun t ht => root_value ht.2 _) (by vec_tac)
  · exact (grows_end (grows_angle.mul p) hs).1.congr (.of_forall fun t => mul_comm _ _)
      (by vec_tac)
  · exact (grows_end (grows_arc.mul r) hs).1.congr (l.mono fun t ht => arc_value ht.2 _)
      (by vec_tac)
  · obtain ⟨a₁, h⟩ := leads_average c hc
    refine (grows_end ((Grows.of_leads h).mul p) hs).1.congr (.of_forall fun t => mul_comm _ _) ?_
    have : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by clear h; revert c; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> vec_tac
  · obtain ⟨a₁, h⟩ := leads_average b hb
    refine (grows_end ((grows_arc.mul r).mul h) hs).1.congr (l.mono fun t ht => ?_) ?_
    · rw [times_arc b c hb hc]
      exact arc_values ht.2 _ _
    · have : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by clear hc h; revert b; decide
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl : c = 10 := Fin.ext hc
        vec_tac
      · obtain rfl : c = 11 := Fin.ext hc
        vec_tac
      · obtain rfl : c = 12 := Fin.ext hc
        vec_tac
      · obtain rfl : c = 13 := Fin.ext hc
        vec_tac
      · obtain rfl : c = 14 := Fin.ext hc
        vec_tac
      · obtain rfl : c = 15 := Fin.ext hc
        vec_tac

/-- Two simple poles times one of the functions. -/
theorem end_double (hs : 0 < s) {m : Fin 12} (hm : m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 10) (c : Fin 16) :
    End (fun t => Tele.power m s t * (Tele.power m s t * Tele.comp c s t)) 0 := by
  obtain ⟨a, r, p⟩ := leads_pole hm
  have hp := (grows_end (.of_leads p) hs).2
  have h := end_pole hs hm c
  have i := inv_small
  have l := log_small
  have k₁ : Tendsto (fun t => t * Tele.power m s t) atTop (𝓝 1) := by
    simpa using hp.limit rfl rfl rfl rfl
  have hv : endPole c 0 = 0 ∧ endPole c 1 = 0 ∧ endPole c 2 = 0 := by
    fin_cases c <;> simp [endPole]
  have k₂ := (h.mul i).add ((l.const_mul (endPole c 3)).add (i.const_mul (endPole c 4)))
  simp only [mul_zero, add_zero] at k₂
  have k := k₁.mul k₂
  rw [mul_zero] at k
  refine k.congr' ?_
  filter_upwards [later hs] with t ht
  have : t ≠ 0 := ht.2.ne'
  rw [hv.1, hv.2.1, hv.2.2]
  simp only [Pi.zero_apply]
  field_simp
  ring

theorem end_one (hs : 0 < s) (c : Fin 16) :
    End (fun t => Tele.power 0 s t * Tele.comp c s t) (endOne c s) := by
  have l := later hs
  have r : ∃ a, Leads (fun s t => t * Tele.comp 7 s t) phi a :=
    ⟨_, .average_shift 1 (j := 0) (k := 1) (by norm_num) fun _ hs => ⟨coef_first hs, rfl⟩⟩
  have z {i j k : ℤ} (h : 2 ≤ j + k) :
      ∃ a, Leads (fun s t => t * average i j k s t) (fun _ => 0) a :=
    ⟨_, .average_shift i (by omega) fun s _ => ⟨congrFun (averageCoef_low i (by omega)) s, rfl⟩⟩
  have small {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) : End (f s) ![0, 0, 0, 0, a₀ s] :=
    (grows_end (.of_leads h) hs).1
  have arcs {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads (fun s t => t * f s t) a₀ a₁) :
      End (fun t => 1 * (f s t * Tele.arc t)) ![0, 0, 0, a₀ s, 0] :=
    (grows_end (grows_arc.mul h) hs).1.congr (l.mono fun t ht => arc_shift ht.2 _)
      (by simp)
  fin_cases c
  · exact (small (.const 1)).congr (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (grows_end (.of_leads leads_root) hs).2.congr
      (l.mono fun t ht => (one_mul _).trans (disc_eq ht.2)) (by vec_tac)
  · exact (grows_end grows_angle hs).1.congr (.of_forall fun t => one_mul _) (by vec_tac)
  · refine (grows_end grows_arc hs).2.congr (l.mono fun t ht => ?_) (by vec_tac)
    have : t ≠ 0 := ht.2.ne'
    change 1 * Tele.arc t = t * (t⁻¹ * Tele.arc t)
    field_simp
  · exact (small leads_one).congr (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (small (leads_zero 0 (j := 0) (k := 2) (by norm_num))).congr
      (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (small leads_right).congr (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (small leads_first).congr (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (small (leads_zero 0 (j := 1) (k := 1) (by norm_num))).congr
      (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (small (leads_zero 1 (j := 1) (k := 1) (by norm_num))).congr
      (.of_forall fun t => one_mul _) (by vec_tac)
  · exact (arcs leads_one_shift).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (arcs (z (i := 0) (j := 0) (k := 2) (by norm_num)).choose_spec).congr
      (.of_forall fun _ => rfl) (by vec_tac)
  · refine (grows_end (grows_arc.mul leads_right) hs).2.congr (l.mono fun t ht => ?_) (by vec_tac)
    have : t ≠ 0 := ht.2.ne'
    change 1 * (average 0 (-1) 1 s t * Tele.arc t) = t * (t⁻¹ * Tele.arc t * average 0 (-1) 1 s t)
    field_simp
  · exact (arcs r.choose_spec).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (arcs (z (i := 0) (j := 1) (k := 1) (by norm_num)).choose_spec).congr
      (.of_forall fun _ => rfl) (by vec_tac)
  · exact (arcs (z (i := 1) (j := 1) (k := 1) (by norm_num)).choose_spec).congr
      (.of_forall fun _ => rfl) (by vec_tac)

/-- The average of `1/C²`, multiplied by `t`. -/
theorem leads_two_shift : Leads (fun s t => t * average 0 0 2 s t) (fun _ => 0) fun _ => 1 :=
  .average_shift 0 (by norm_num) fun s hs => ⟨congrFun (averageCoef_low 0 (by norm_num)) s,
    coef_two hs⟩

theorem end_times (hs : 0 < s) (c : Fin 16) (hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
    c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11) :
    End (fun t => Tele.power 1 s t * Tele.comp c s t) (endTimes c s) := by
  have times {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) :
      End (fun t => t * f s t) ![a₀ s, 0, 0, 0, a₁ s] := (grows_end (.of_leads h) hs).2
  have arcs {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads (fun s t => t * f s t) a₀ a₁) :
      End (fun t => t * (f s t * Tele.arc t)) ![0, a₀ s, 0, a₁ s + 2 * a₀ s, 2 * a₀ s] :=
    (grows_end (grows_arc.mul h) hs).2.congr ((later hs).mono fun t ht => by
      have := ht.2; field_simp) (by simp)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (times (.const 1)).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (grows_end grows_angle hs).2.congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (times leads_one).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (times (leads_zero 0 (j := 0) (k := 2) (by norm_num))).congr (.of_forall fun _ => rfl)
      (by vec_tac)
  · exact (times leads_right).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (times leads_first).congr (.of_forall fun _ => rfl) (by vec_tac)
  · exact (times (leads_zero 0 (j := 1) (k := 1) (by norm_num))).congr (.of_forall fun _ => rfl)
      (by vec_tac)
  · exact (times (leads_zero 1 (j := 1) (k := 1) (by norm_num))).congr (.of_forall fun _ => rfl)
      (by vec_tac)
  · refine (arcs leads_one_shift).congr (.of_forall fun _ => rfl) ?_
    funext i; fin_cases i <;> simp [endTimes]; norm_num
  · exact (arcs leads_two_shift).congr (.of_forall fun _ => rfl) (by vec_tac)

theorem end_term (hs : 0 < s) (m : Fin 12) (c : Fin 16) (h : endOk m c = true) :
    End (fun t => Tele.power m s t * Tele.comp c s t) (endTerm m c s) := by
  have hc : m = 0 ∨ (m = 1 ∧ (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨
      c = 10 ∨ c = 11)) ∨ (m = 2 ∧ (c = 4 ∨ c = 5)) ∨ (m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 10) ∨
        (m = 5 ∧ c = 3) ∨ (m = 8 ∧ (c = 13 ∨ c = 14)) ∨ m = 11 := by
    revert m c; decide
  rcases hc with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | hm | ⟨rfl, rfl⟩ | ⟨rfl, hc⟩ | rfl
  · exact end_one hs c
  · exact end_times hs c hc
  · rcases hc with rfl | rfl
    · exact (grows_end (.of_leads leads_one_shift) hs).2.congr
        (.of_forall fun t => (by
          change t ^ 2 * average 0 0 1 s t = t * (t * average 0 0 1 s t)
          ring))
        (by simp [endTerm])
    · exact (grows_end (.of_leads leads_two_shift) hs).2.congr
        (.of_forall fun t => (by
          change t ^ 2 * average 0 0 2 s t = t * (t * average 0 0 2 s t)
          ring))
        (by simp [endTerm])
  · refine (end_pole hs hm c).congr (.of_forall fun _ => rfl) ?_
    rcases hm with rfl | rfl | rfl | rfl <;> simp [endTerm]
  · refine (end_double hs (m := 4) (.inl rfl) 3).congr (.of_forall fun t => ?_) (by simp [endTerm])
    change 1 / t ^ 2 * _ = 1 / t * (1 / t * _)
    rw [← mul_assoc]; congr 1; field_simp
  · refine (end_double hs (m := 7) (.inr (.inl rfl)) c).congr (.of_forall fun t => ?_) ?_
    · change 1 / (t + 4) ^ 2 * _ = 1 / (t + 4) * (1 / (t + 4) * _)
      rw [← mul_assoc]; congr 1; field_simp
    · rcases hc with rfl | rfl <;> simp [endTerm, endPole]
  · refine (end_double hs (m := 10) (.inr (.inr (.inr rfl))) c).congr (.of_forall fun t => ?_)
      (by simp [endTerm])
    change 1 / (t - s) ^ 2 * _ = 1 / (t - s) * (1 / (t - s) * _)
    rw [← mul_assoc]; congr 1; field_simp

theorem end_tail (hs : 0 < s) : ∀ l : List (Fin 16 × Fin 12 × Tele.Coef),
    (∀ r ∈ l, endOk r.2.1 r.1 = true) → End (fun t => Tele.tailVal s t l)
      (total (Tele.root s) (fun m c => endTerm m c s) l)
  | [], _ => by
    refine tendsto_const_nhds.congr fun d => ?_
    simp [Tele.tailVal, total]
  | r :: l, h => ((end_term hs r.2.1 r.1 (h r (by simp))).smul (r.2.2.val (Tele.root s))).add
      (end_tail hs l fun q hq => h q (by simp [hq]))

/-! ### The counterterms at infinity -/

/-- The derivative of `phi`. -/
def phiD (s : ℝ) : ℝ := ((Tele.slope s * disc s - 1) * (2 * s) - (disc s - s) * 2) / (2 * s) ^ 2

theorem phi_deriv (hs : 0 < s) : HasDerivAt phi (phiD s) s := by
  refine (((Tele.disc_deriv hs).fun_sub (hasDerivAt_id' s)).fun_div ((hasDerivAt_id' s).const_mul 2)
    (by positivity)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [lt_mem_nhds hs] with x hx using Tele.phi_disc hx
  · rw [phiD, mul_one]

/-- The derivatives of the coefficients at infinity. -/
def headD (k : Fin 40) (s : ℝ) : Fin 4 → ℝ :=
  ![0, 0, 0, 0, ![0, -1, 0, 0], 0, 0, 0, 0, ![0, 0, 0, -1], ![0, 0, 0, 1], 0, 0, 0, 0, 0, 0, 0, 0,
      0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 0, 0, phiD s], 0,
    ![0, 0, 0, phiD s], 0, 0, 0, 0] k

theorem head_deriv (hs : 0 < s) (k : Fin 40) (i : Fin 4) :
    HasDerivAt (fun s => head k s i) (headD k s i) s := by
  have h₀ (c : ℝ) : HasDerivAt (fun _ : ℝ => c) 0 s := hasDerivAt_const s c
  have h₁ : HasDerivAt (fun s : ℝ => s + 2) 1 s := (hasDerivAt_id' s).add_const 2
  have h₂ : HasDerivAt (fun s : ℝ => -(s + 2)) (-1) s := h₁.fun_neg
  have h₃ := phi_deriv hs
  fin_cases k <;> fin_cases i <;> first
    | exact h₀ _
    | exact h₁
    | exact h₂
    | exact h₃

/-- The expansion of the counterterm of form `k` at infinity. -/
def countVal (k : Fin 40) (s : ℝ) : Fin 5 → ℝ :=
  ![head k s 0 - head k s 2, head k s 2, head k s 3 / 2, head k s 1, 0]

/-- The expansion of its derivative in `s`. -/
def countDs (k : Fin 40) (s : ℝ) : Fin 5 → ℝ :=
  ![headD k s 0 - headD k s 2, headD k s 2, headD k s 3 / 2, headD k s 1 + head k s 2, head k s 0]

/-- The expansion of the boundary function at infinity. -/
def endSum (k : Fin 40) (s : ℝ) : Fin 5 → ℝ :=
  total (Tele.root s) (fun m c => endTerm m c s) (Tele.certs k) +
    endTerm (Tele.shape k).2 (Tele.shape k).1 s + (-1 : ℝ) • countDs k s +
      rowTotal (Tele.root s) (fun j => countVal j s) (Tele.row k)

theorem count_ds (hs : 0 < s) (k : Fin 40) :
    End (fun t => tailDs (headA k) (headB k) s (t - s)) (countDs k s) := by
  have d (i : Fin 4) := (head_deriv hs k i).deriv
  have h := (inv_small.const_mul (head k s 1)).add (log_small.const_mul (head k s 3))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  have e₀ : headA k 0 = fun s => head k s 0 := rfl
  have e₁ : headA k 1 = fun s => head k s 1 := rfl
  have e₂ : headB k 0 = fun s => head k s 2 := rfl
  have e₃ : headB k 1 = fun s => head k s 3 := rfl
  simp only [tailDs, e₀, e₁, e₂, e₃, d, countDs, Matrix.cons_val, add_sub_cancel]
  ring

theorem count_row (l : List (Fin 40 × Tele.Coef)) :
    End (fun t => ∑ j, Tele.entryAt l j (Tele.root s) * tailVal (headA j) (headB j) s (t - s))
      (rowTotal (Tele.root s) (fun j => countVal j s) l) := by
  refine tendsto_const_nhds.congr fun t => ?_
  have e (j : Fin 40) : tailVal (headA j) (headB j) s (t - s) = countVal j s 0 * t +
      countVal j s 1 * (t * log t) + countVal j s 2 * log t ^ 2 + countVal j s 3 * log t := by
    have e₀ : headA j 0 = fun s => head j s 0 := rfl
    have e₁ : headA j 1 = fun s => head j s 1 := rfl
    have e₂ : headB j 0 = fun s => head j s 2 := rfl
    have e₃ : headB j 1 = fun s => head j s 3 := rfl
    simp only [tailVal, e₀, e₁, e₂, e₃, countVal, Matrix.cons_val, add_sub_cancel]
    ring
  have z : rowTotal (Tele.root s) (fun j => countVal j s) l 4 = 0 := by
    rw [← rowTotal_eq]
    exact Finset.sum_eq_zero fun j _ => mul_zero _
  rw [z]
  simp only [e, ← rowTotal_eq, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  ring

theorem end_sum (hs : 0 < s) (k : Fin 40) :
    End (fun t => endAt k s (t - s)) (endSum k s) := by
  have h₁ : ∀ k, ∀ r ∈ Tele.certs k, endOk r.2.1 r.1 = true := by decide +kernel
  have h₂ : ∀ k, endOk (Tele.shape k).2 (Tele.shape k).1 = true := by decide
  refine ((((end_tail hs _ (h₁ k)).add (end_term hs _ _ (h₂ k))).add
    ((count_ds hs k).smul (-1))).add (count_row (Tele.row k))).congr (.of_forall fun t => ?_) rfl
  simp only [endAt, Tele.cert, Tele.tail, Tele.form, Tele.matrix, add_sub_cancel]
  ring

/-- **The derivatives of the finite parts, with the boundary values.** If the divergent parts of the
two boundary functions vanish, their limits are the constant terms of the expansions. -/
theorem finite_deriv (hs : 0 < s) {F : Fin 40 → ℝ → ℝ} (hF : ∀ j s, 0 < s → Finite j s (F j s))
    (k : Fin 40) {g₀ g₁ : ℝ} (h₀ : startSum k s = ![0, 0, 0, g₀])
    (h₁ : endSum k s = ![0, 0, 0, 0, g₁]) :
    HasDerivAt (F k) (∑ j, Tele.matrix k j s * F j s + g₁ - g₀) s := by
  have a := start_sum hs k
  have b := end_sum hs k
  rw [h₀] at a
  rw [h₁] at b
  refine Forms.finite_deriv hs hF k (a.limit rfl rfl rfl) ?_
  have c := (b.limit rfl rfl rfl rfl).comp (tendsto_atTop_add_const_left atTop s tendsto_id)
  simpa [Function.comp_def] using c

end Ends
end
end QED.ChainPilot.Twin.Space
end
