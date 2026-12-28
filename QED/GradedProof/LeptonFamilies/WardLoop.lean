/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.LoopTrace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Ward identity on a fermion loop, one flavour at a time

Shifting the momentum that runs around the marked loop inserts a photon vertex of zero momentum on
each of its lines; on a kinetic counterterm the shift produces a contact term with the coefficient
`d₂` of the flavour that runs around the loop (`painted_probe`). The contact terms are removed
recursively (`telescope`). All this holds for one fixed assignment of flavours to the loops, so
counterterms that differ from lepton to lepton cause no difficulty. Summing over the flavours
restores integrability, and the sum over the placements of the zero-momentum photon integrates to
zero (`vanishing`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing
open QED.Numerical.Level QED.GradedProof.RPi4
open Matrix QED.Dirac QED.OneLoop
open QED.TwoLoop.Bridge QED.GradedProof
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open scoped Classical
open scoped Matrix.Norms.Operator

namespace QED.LeptonFamilies

noncomputable section

variable {t G d s : ℕ} {Fl : Type} {P : Params} {Φ : Lepton.Flavors Fl} {D : Counterterms Fl}
variable {B : Env t G d s} {rep : Fl → Fl}

/-! ### One line -/

def inverse (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) : Mat :=
  I • companion (Φ.mass f) (rotate v)

theorem inverse_prop {f : Fl} (hm : 0 < Φ.mass f) (v : Vec) :
    inverse Φ f v * prop Φ 0 f (rotate v) = 1 := by
  simp only [inverse, prop, epC, Matrix.smul_mul, Matrix.mul_smul, companion_prod, smul_smul]
  rw [mul_mul_mul_comm, one_div, inv_mul_cancel₀ I_ne_zero, one_mul,
    inv_mul_cancel₀ (rotate_ne hm _), one_smul]

theorem prop_inverse {f : Fl} (hm : 0 < Φ.mass f) (v : Vec) :
    prop Φ 0 f (rotate v) * inverse Φ f v = 1 :=
  mul_eq_one_comm.mp (inverse_prop hm v)

theorem inverse_slide (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) (z : ℝ) :
    inverse Φ f (slide v z) = inverse Φ f v + z • (I • gamma 2) := by
  simp only [inverse, companion, slash_slide, smul_add, add_assoc]
  rw [smul_comm z]

theorem continuous_prop {f : Fl} (hm : 0 < Φ.mass f) :
    Continuous (fun v => prop Φ 0 f (rotate v)) := by
  have hd : Continuous (fun k => denC (Φ.mass f) 0 k) :=
    (differentiable_dotC.continuous.add continuous_const).sub continuous_const
  have hs : Continuous slashC := (show Differentiable ℂ slashC from
    fun _ => differentiableAt_slashC differentiableAt_id).continuous
  unfold prop
  exact (show Continuous (fun _ : Vec => (1 / I : ℂ)) from continuous_const).smul
    (((hd.comp continuity_rotate).inv₀ (fun v => rotate_ne hm v)).smul
      (continuous_const.sub (hs.comp continuity_rotate)))

def wave (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) : Mat := prop Φ 0 f (rotate v)

theorem increment {f : Fl} (hm : 0 < Φ.mass f) (v : Vec) (z : ℝ) :
    wave Φ f (slide v z) - wave Φ f v =
      z • (wave Φ f (slide v z) * Polarization.tangent * wave Φ f v) := by
  have h : inverse Φ f v - inverse Φ f (slide v z) = z • Polarization.tangent := by
    rw [inverse_slide, Polarization.tangent, neg_smul, smul_neg]
    abel
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, wave, wave, inverse_prop hm, prop_inverse hm, Matrix.mul_one, Matrix.one_mul]

theorem wave_derivative {f : Fl} (hm : 0 < Φ.mass f) (v : Vec) (z : ℝ) :
    HasDerivAt (fun a => wave Φ f (slide v a))
      (wave Φ f (slide v z) * Polarization.tangent * wave Φ f (slide v z)) z := by
  apply (hasDerivAt_iff_tendsto_slope_zero (𝕜 := ℝ) (F := Mat)).mpr
  let H (a : ℝ) := wave Φ f (slide (slide v z) a) * Polarization.tangent * wave Φ f (slide v z)
  have hf : Continuous H := by
    have h : Continuous (slide (slide v z)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((continuous_prop hm).comp h).mul continuous_const).mul continuous_const
  have h0 : H 0 = wave Φ f (slide v z) * Polarization.tangent * wave Φ f (slide v z) := by
    simp only [H, slide_zero]
  rw [← h0]
  refine ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn : a ≠ 0 := ha
  rw [slide_add, increment hm, inv_smul_smul₀ hn]

theorem wave_probe (P : Params) {f : Fl} (hm : 0 < Φ.mass f) (v : Vec) (z : ℝ) :
    ProbeDeriv P (fun a => wave Φ f (slide v a))
      (wave Φ f (slide v z) * gaugeV P 2 * wave Φ f (slide v z)) z := by
  refine ⟨_, wave_derivative hm v z, ?_⟩
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Polarization.tangent, smul_smul, neg_mul_neg, mul_comm,
    gaugeV]

/-! ### The kinetic counterterm -/

/-- The coefficient of the contact term: the field counterterm of the flavour `f`. -/
def coupling (P : Params) (D : Counterterms Fl) (f : Fl) : ℂ := ((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ)

theorem kinetic_slide (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl)
    (v : Vec) (z : ℝ) :
    kinetic P Φ D f (rotate (slide v z)) = kinetic P Φ D f (rotate v) +
      z • (coupling P D f • Polarization.tangent) := by
  rw [kinetic, kinetic, slash_slide, coupling, Polarization.tangent]
  simp only [smul_add]
  rw [add_right_comm _ _ ((-I) • _ • (1 : Mat))]
  congr 1
  rw [smul_comm z, smul_comm z, smul_comm (-I)]

theorem insertion_probe (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl)
    (v : Vec) (z : ℝ) (y : Gauge G) (p : Option (Port G)) :
    ProbeDeriv P (fun a => insertion P Φ D f y (rotate (slide v a)) p)
      (if p.isSome then 0 else coupling P D f • gaugeV P 2) z := by
  cases p with
  | some i => exact ProbeDeriv.const P (gaugeV P (y i)) z
  | none =>
    simp only [insertion, kinetic_slide]
    refine ⟨_, ((hasDerivAt_id' z).smul_const
      (coupling P D f • Polarization.tangent)).const_add _, ?_⟩
    rw [one_smul, smul_comm (-(P.e : ℂ)), Polarization.tangent, smul_smul (-(P.e : ℂ)), neg_mul_neg,
      mul_comm (P.e : ℂ), gaugeV]
    rfl

theorem link_probe {u : Paint Fl s} (hm : 0 < Φ.mass (u (.inl ())))
    (r : Loops t) (v : Vec) (y : Lor G) (e : Step t G) (z : ℝ) :
    let M := link P Φ D r (slide v z) u y.1
    ProbeDeriv P (fun a => link P Φ D r (slide v a) u y.1 e)
      (M e * M e.probe +
        if e.port.isSome then 0 else coupling P D (u (.inl ())) • M e.probe) z := by
  let p := v + realize r e.offset
  have hh := (insertion_probe P Φ D (u (.inl ())) p z y.1 e.port).mul (wave_probe P hm p z)
  have he (k) : insertion P Φ D (u (.inl ())) y.1 k (some (.inl 1)) = gaugeV P 2 := by
    rw [insertion, y.2 1]
  dsimp only
  simp only [link, packet, Step.probe, he, slide_shift]
  convert hh using 1
  · rfl
  rw [add_comm (_ * _ : Mat)]
  split <;> simp only [wave, p, zero_mul, Matrix.mul_assoc, Matrix.smul_mul]

theorem matrix_probe {u : Paint Fl s} (hm : 0 < Φ.mass (u (.inl ())))
    (r : Loops t) (v : Vec) (y : Lor G) (z : ℝ) (w : Word t G) :
    let M := link P Φ D r (slide v z) u y.1
    ProbeDeriv P (fun a => primary P Φ D w r (slide v a) u y.1)
      (Polarization.pieces M (cuts w) +
        coupling P D (u (.inl ())) • Polarization.pieces M (contacts w)) z := by
  induction w with
  | nil =>
    simp only [primary, List.map_nil, List.prod_nil, cuts, contacts, Polarization.pieces,
      List.sum_nil,
      smul_zero, add_zero]
    exact ProbeDeriv.const P 1 z
  | cons a w ih =>
    have h := (link_probe (D := D) hm r v y a z).mul ih
    dsimp only
    rw [cuts_step, contacts_step]
    simp only [primary, List.map_cons, List.prod_cons] at h ⊢
    rw [add_add_add_comm, ← Matrix.add_mul, ← Matrix.mul_add]
    exact h

/-! ### The trace around the loop, for a fixed flavour on each loop -/

/-- The sum over a list of words, for one flavour on each loop. -/
def paintedGroup (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (B : Env t G d s)
    (u : Paint Fl s) (U : Words t G) (x : Loops (t + 1)) : ℂ :=
  (U.map fun w => painted P Φ D B w u x).sum

theorem paintedGroup_cons (u : Paint Fl s) (w : Word t G) (U : Words t G) (x : Loops (t + 1)) :
    paintedGroup P Φ D B u (w :: U) x =
      painted P Φ D B w u x + paintedGroup P Φ D B u U x := by
  rw [paintedGroup, List.map_cons, List.sum_cons, paintedGroup]

theorem paintedGroup_append (u : Paint Fl s) (U W : Words t G) (x : Loops (t + 1)) :
    paintedGroup P Φ D B u (U ++ W) x =
      paintedGroup P Φ D B u U x + paintedGroup P Φ D B u W x := by
  simp only [paintedGroup, List.map_append, List.sum_append]

theorem paintedGroup_trace (u : Paint Fl s) (U : Words t G) (x : Loops (t + 1)) :
    paintedGroup P Φ D B u U x = ∑ y : Lor G, fixedPart P Φ D B (Fin.tail x) u y.1 *
      (Polarization.pieces (link P Φ D (Fin.tail x) (x 0) u y.1) U).trace := by
  induction U with
  | nil => simp [Polarization.pieces, paintedGroup]
  | cons a U ih =>
    rw [paintedGroup_cons, ih]
    simp only [painted, primary, Polarization.pieces, List.map_cons, List.sum_cons,
      Matrix.trace_add,
      mul_add, Finset.sum_add_distrib]

/-- **The Ward identity on the marked loop.** -/
theorem painted_probe {u : Paint Fl s} (hm : 0 < Φ.mass (u (.inl ()))) (x : Loops (t + 1))
    (z : ℝ) (w : Word t G) :
    ProbeDeriv P (fun a => painted P Φ D B w u (shift x a))
      (paintedGroup P Φ D B u (cuts w) (shift x z) +
        coupling P D (u (.inl ())) * paintedGroup P Φ D B u (contacts w) (shift x z)) z := by
  rw [paintedGroup_trace, paintedGroup_trace]
  simp only [painted, shift_head, shift_tail, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ProbeDeriv.sum fun y => ?_
  rw [mul_left_comm (coupling P D _), ← mul_add, ← smul_eq_mul (coupling P D _),
    ← Matrix.trace_smul, ← Matrix.trace_add]
  exact ProbeDeriv.scale _ (matrix_probe hm (Fin.tail x) (x 0) y z w).trace

theorem paintedGroup_probe {u : Paint Fl s} (hm : 0 < Φ.mass (u (.inl ()))) (x : Loops (t + 1))
    (z : ℝ) (U : Words t G) :
    ProbeDeriv P (fun a => paintedGroup P Φ D B u U (shift x a))
      (paintedGroup P Φ D B u (U.flatMap cuts) (shift x z) +
        coupling P D (u (.inl ())) *
          paintedGroup P Φ D B u (U.flatMap contacts) (shift x z)) z := by
  induction U with
  | nil =>
    simp only [List.flatMap_nil, paintedGroup, List.map_nil, List.sum_nil, mul_zero, add_zero]
    exact ProbeDeriv.zero P z
  | cons w U ih =>
    simp only [paintedGroup_cons, List.flatMap_cons, paintedGroup_append, mul_add]
    rw [add_add_add_comm]
    exact (painted_probe hm x z w).add ih

/-- The primitive that removes the contact terms layer by layer. -/
def paintedPrimitive (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl)
    (B : Env t G d s) (u : Paint Fl s) : List (Words t G) → Loops (t + 1) → ℂ
  | [], _ => 0
  | U :: L, x => paintedGroup P Φ D B u U x +
      (-coupling P D (u (.inl ()))) * paintedPrimitive P Φ D B u L x

theorem telescope {u : Paint Fl s} (hm : 0 < Φ.mass (u (.inl ()))) (x : Loops (t + 1)) (z : ℝ)
    {A : Words t G} {L : List (Words t G)} (h : Schedule A L) :
    ProbeDeriv P (fun a => paintedPrimitive P Φ D B u L (shift x a))
      (paintedGroup P Φ D B u A (shift x z)) z := by
  induction h with
  | done => exact ProbeDeriv.zero P z
  | step U line _ _ ih =>
    have hh := (paintedGroup_probe (D := D) (B := B) hm x z U).add
      (ih.scale (-coupling P D (u (.inl ()))))
    rw [neg_mul, add_neg_cancel_right, ← line] at hh
    exact hh

/-! ### Decay at infinity -/

theorem scale_wave (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    (z : ℂ) • wave Φ f (slide v z) =
      (1 / I) • ((((z : ℂ)⁻¹) ^ 2 * denC (Φ.mass f) 0 (rotate (slide v z)))⁻¹ •
        ((z : ℂ)⁻¹ • numC (Φ.mass f) (rotate (slide v z)))) := by
  rw [wave, prop, epC, smul_comm (z : ℂ)]
  congr 1
  rw [smul_smul, smul_smul, _root_.mul_inv_rev, inv_pow, inv_inv]
  congr 1
  have hn := ofReal_ne_zero.mpr hz
  field_simp

section Decay

variable {𝓕 : Filter ℝ} (h : Infinity 𝓕)
include h

theorem leading_wave (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) :
    Tendsto (fun z : ℝ => (z : ℂ) • wave Φ f (slide v z)) 𝓕 (𝓝 Polarization.principal) := by
  have b := (((leading_den h (Φ.mass f) v).inv₀ one_ne_zero).smul
    (leading_num h (Φ.mass f) v)).const_smul (1 / I)
  rw [inv_one, one_smul] at b
  exact b.congr' (h.nz.mono fun z hz => (scale_wave Φ f v hz).symm)

theorem wave_limit (Φ : Lepton.Flavors Fl) (f : Fl) (v : Vec) :
    Tendsto (fun z => wave Φ f (slide v z)) 𝓕 (𝓝 0) := by
  have b := h.inv.smul (leading_wave h Φ f v)
  rw [zero_smul] at b
  exact b.congr' (h.nz.mono fun z hz => inv_smul_smul₀ (ofReal_ne_zero.mpr hz) _)

theorem kinetic_limit (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (f : Fl)
    (v : Vec) :
    Tendsto (fun z : ℝ => (z : ℂ)⁻¹ • kinetic P Φ D f (rotate (slide v z))) 𝓕
      (𝓝 (coupling P D f • Polarization.tangent)) := by
  let M := coupling P D f • Polarization.tangent
  have b := (h.inv.smul (tendsto_const_nhds (x := kinetic P Φ D f (rotate v)))).add_const M
  rw [zero_smul, zero_add] at b
  refine b.congr' (h.nz.mono fun z hz => ?_)
  dsimp only
  rw [kinetic_slide, smul_add, show z • M = (z : ℂ) • M from rfl,
    inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]

omit h in
/-- The limit of one step of the word at infinite loop momentum. -/
def asymptote (P : Params) (D : Counterterms Fl) (f : Fl) (e : Step t G) : Mat :=
  if e.port.isSome then 0 else (coupling P D f • Polarization.tangent) * Polarization.principal

theorem link_limit (r : Loops t) (v : Vec) (u : Paint Fl s) (y : Gauge G) (e : Step t G) :
    Tendsto (fun z => link P Φ D r (slide v z) u y e) 𝓕
      (𝓝 (asymptote P D (u (.inl ())) e)) := by
  let f := u (.inl ())
  let p := v + realize r e.offset
  simp only [link, packet, slide_shift, asymptote]
  cases e.port with
  | some j =>
    have hn := (wave_limit h Φ f p).const_mul (gaugeV P (y j))
    rw [mul_zero] at hn
    exact hn
  | none =>
    refine ((kinetic_limit h P Φ D f p).mul (leading_wave h Φ f p)).congr' ?_
    filter_upwards [h.nz] with z hz
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]
    rfl

theorem trace_limit {w : Word t G} (ha : anchored w = true) (r : Loops t) (v : Vec)
    (u : Paint Fl s) (y : Gauge G) :
    Tendsto (fun z => (primary P Φ D w r (slide v z) u y).trace) 𝓕 (𝓝 0) := by
  have hl : ∀ w : Word t G, Tendsto (fun z => primary P Φ D w r (slide v z) u y) 𝓕
      (𝓝 (w.map (asymptote P D (u (.inl ())))).prod) := by
    intro w
    induction w with
    | nil => exact tendsto_const_nhds
    | cons e w ih => exact (link_limit h r v u y e).mul ih
  have hb : (w.map (asymptote P D (u (.inl ())))).prod = 0 := by
    cases w with
    | nil => cases ha
    | cons e w =>
      change e.port.isSome = true at ha
      rw [List.map_cons, List.prod_cons, asymptote, ite_eq_left ha, zero_mul]
  have hw := hl w
  rw [hb] at hw
  have ht := (tr.continuous.tendsto _).comp hw
  rw [map_zero] at ht
  exact ht

theorem painted_limit (u : Paint Fl s) (x : Loops (t + 1)) {w : Word t G}
    (ha : anchored w = true) :
    Tendsto (fun a => painted P Φ D B w u (shift x a)) 𝓕 (𝓝 0) := by
  simp only [painted, shift_head, shift_tail]
  refine sum_zero fun y => ?_
  simpa only [mul_zero] using (trace_limit h ha (Fin.tail x) (x 0) u y.1).const_mul
    (fixedPart P Φ D B (Fin.tail x) u y.1)

theorem paintedGroup_limit (u : Paint Fl s) (x : Loops (t + 1)) {U : Words t G}
    (ha : U.all anchored = true) :
    Tendsto (fun a => paintedGroup P Φ D B u U (shift x a)) 𝓕 (𝓝 0) := by
  induction U with
  | nil => exact tendsto_const_nhds
  | cons w U ih =>
    rw [List.all_cons, Bool.and_eq_true] at ha
    simp only [paintedGroup_cons]
    simpa only [add_zero] using (painted_limit h u x ha.1).add (ih ha.2)

theorem paintedPrimitive_limit (u : Paint Fl s) (x : Loops (t + 1)) {A : Words t G}
    {L : List (Words t G)} (hs : Schedule A L) :
    Tendsto (fun a => paintedPrimitive P Φ D B u L (shift x a)) 𝓕 (𝓝 0) := by
  induction hs with
  | done => exact tendsto_const_nhds
  | step U _ ha _ ih =>
    simp only [paintedPrimitive]
    simpa only [mul_zero, add_zero] using
      (paintedGroup_limit h u x ha).add (ih.const_mul (-coupling P D (u (.inl ()))))

end Decay

/-! ### The sum over the flavours -/

variable [Fintype Fl] [DecidableEq Fl]

/-- The sum over a list of words, after the flavour sum. -/
def groupValue (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (B : Env t G d s)
    (U : Words t G) (x : Loops (t + 1)) : ℂ :=
  (U.map fun w => total P Φ D B w x).sum

omit [DecidableEq Fl] in
theorem groupValue_cons (w : Word t G) (U : Words t G) (x : Loops (t + 1)) :
    groupValue P Φ D B (w :: U) x = total P Φ D B w x + groupValue P Φ D B U x := by
  rw [groupValue, List.map_cons, List.sum_cons, groupValue]

omit [DecidableEq Fl] in
theorem groupValue_painted (U : Words t G) (x : Loops (t + 1)) :
    groupValue P Φ D B U x = ∑ u, coefficient Φ u * paintedGroup P Φ D B u U x := by
  induction U with
  | nil => simp [groupValue, paintedGroup]
  | cons w U ih =>
    rw [groupValue_cons, ih]
    simp only [paintedGroup_cons, total, mul_add, Finset.sum_add_distrib]

/-- The placements of a photon of zero momentum on a loop, with their contact terms, integrate to
zero, whatever counterterms the leptons carry. -/
theorem vanishing (hA : Admissible P Φ rep) {A : Words t G} {L : List (Words t G)}
    (hs : Schedule A L) (hi : Integrable (groupValue P Φ D B A)) :
    (∫ x, groupValue P Φ D B A x) = 0 := by
  let H (x : Loops (t + 1)) (z : ℝ) := -(P.e : ℂ) *
    ∑ u, coefficient Φ u * paintedPrimitive P Φ D B u L (shift x z)
  have hl {𝓕 : Filter ℝ} (h : Infinity 𝓕) (x : Loops (t + 1)) : Tendsto (H x) 𝓕 (𝓝 0) := by
    have hh := sum_zero fun u : Paint Fl s => by
      simpa only [mul_zero] using
        (paintedPrimitive_limit (P := P) (Φ := Φ) (D := D) (B := B) h u x hs).const_mul
          (coefficient Φ u)
    simpa only [H, mul_zero] using hh.const_mul (-(P.e : ℂ))
  refine zero_by_lines (direction t) componentTwo
    ((measurable_pi_apply 2).comp (measurable_pi_apply 0)) read_component hi H ?_
    (hl Infinity.down) (hl Infinity.up)
  intro x z
  rw [← shift_eq, groupValue_painted]
  exact (ProbeDeriv.sum fun u : Paint Fl s =>
    (telescope (D := D) (B := B) (hA.mass_pos _) x z hs).scale (coefficient Φ u)).unpack

end

end QED.LeptonFamilies

end
