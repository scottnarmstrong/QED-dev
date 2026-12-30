/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonContour

@[expose] public section

open Filter Topology Complex Matrix
open QED.WickModel QED.OrderNine
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.Dirac QED.OneLoop QED.TwoLoop.Bridge QED.GradedProof
open QED.ChainProof.RepsIntBB
open QED.FourLoop.DressedLoop.PolarizationValue
open scoped Matrix.Norms.Operator

namespace QED.Textbook

noncomputable section

variable {t G s : ℕ} {P : Params} {D : Ct} {l : Filter ℝ}

private theorem den_slide (m : ℝ) (v : Vec) (z : ℝ) :
    denC m 0 (bend 0 (slide v z)) =
      denC m 0 (bend 0 v) + 2 * (v 2 : ℂ) * z + (z : ℂ)^2 := by
  rw [denC, denC, bend_slide]
  simp [dotC, cv, dir, QED.Minkowski.metric, Fin.sum_univ_four, bend, Plane.point,
    Plane.diag, Matrix.mulVec_diagonal]
  ring

private theorem scale_contour_den (m : ℝ) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    ((z : ℂ)⁻¹)^2 * denC m 0 (bend 0 (slide v z)) =
      ((z : ℂ)⁻¹)^2 * denC m 0 (bend 0 v) + 2 * (v 2 : ℂ) * (z : ℂ)⁻¹ + 1 := by
  rw [den_slide]
  field_simp [ofReal_ne_zero.mpr hz]

private theorem scale_contour_num (m : ℝ) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    (z : ℂ)⁻¹ • numC m (bend 0 (slide v z)) =
      (z : ℂ)⁻¹ • numC m (bend 0 v) - gamma 2 := by
  have hd : z • gamma 2 = (z : ℂ) • gamma 2 := rfl
  rw [numC, slash_bend_slide, hd, ← sub_sub, smul_sub,
    inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]
  rfl

private theorem scale_contour_prop (P : Params) (f : Fields) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    (z : ℂ) • prop P 0 f (bend 0 (slide v z)) =
      (1/I) • ((((z : ℂ)⁻¹)^2 * denC ((flavors P).mass f) 0 (bend 0 (slide v z)))⁻¹ •
        ((z : ℂ)⁻¹ • numC ((flavors P).mass f) (bend 0 (slide v z)))) := by
  rw [prop, epC, smul_comm (z : ℂ)]
  congr 1
  rw [smul_smul, smul_smul, _root_.mul_inv_rev, inv_pow, inv_inv]
  congr 1
  field_simp [ofReal_ne_zero.mpr hz]

private theorem leading_contour_prop (h : Infinity l) (P : Params) (f : Fields) (v : Vec) :
    Tendsto (fun z : ℝ => (z : ℂ) • prop P 0 f (bend 0 (slide v z))) l
      (𝓝 Polarization.principal) := by
  let m := (flavors P).mass f
  have hd : Tendsto (fun z : ℝ => ((z : ℂ)⁻¹)^2 * denC m 0 (bend 0 (slide v z))) l
      (𝓝 1) := by
    have a := (((h.inv.pow 2).mul_const (denC m 0 (bend 0 v))).add
      (h.inv.const_mul (2 * (v 2 : ℂ)))).add_const 1
    have b : Tendsto (fun z : ℝ => ((z : ℂ)⁻¹)^2 * denC m 0 (bend 0 v) +
        2 * (v 2 : ℂ) * (z : ℂ)⁻¹ + 1) l (𝓝 1) := by simpa using a
    exact b.congr' (h.nz.mono fun z hz => (scale_contour_den m v hz).symm)
  have hn : Tendsto (fun z : ℝ => (z : ℂ)⁻¹ • numC m (bend 0 (slide v z))) l
      (𝓝 (-gamma 2)) := by
    have a := (h.inv.smul (tendsto_const_nhds (x := numC m (bend 0 v)))).sub_const (gamma 2)
    have b : Tendsto (fun z : ℝ => (z : ℂ)⁻¹ • numC m (bend 0 v) - gamma 2) l
        (𝓝 (-gamma 2)) := by simpa using a
    exact b.congr' (h.nz.mono fun z hz => (scale_contour_num m v hz).symm)
  have b := ((hd.inv₀ one_ne_zero).smul hn).const_smul (1/I)
  rw [inv_one, one_smul] at b
  exact b.congr' (h.nz.mono fun z hz => (scale_contour_prop P f v hz).symm)

private theorem prop_limit (h : Infinity l) (P : Params) (f : Fields) (v : Vec) :
    Tendsto (fun z => prop P 0 f (bend 0 (slide v z))) l (𝓝 0) := by
  have b := h.inv.smul (leading_contour_prop h P f v)
  rw [zero_smul] at b
  exact b.congr' (h.nz.mono fun z hz => inv_smul_smul₀ (ofReal_ne_zero.mpr hz) _)

private theorem kinetic_limit (h : Infinity l) (P : Params) (D : Ct) (f : Fields) (v : Vec) :
    Tendsto (fun z : ℝ => (z : ℂ)⁻¹ • kinetic P D f (bend 0 (slide v z))) l
      (𝓝 (((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • Polarization.tangent)) := by
  let M := ((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • Polarization.tangent
  have he (z : ℝ) : kinetic P D f (bend 0 (slide v z)) =
      kinetic P D f (bend 0 v) + (z : ℂ) • M := by
    rw [kinetic, kinetic, slash_bend_slide, show z • gamma 2 = (z : ℂ) • gamma 2 from rfl]
    ext i j
    simp only [M, Polarization.tangent, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have b := (h.inv.smul (tendsto_const_nhds (x := kinetic P D f (bend 0 v)))).add_const M
  rw [zero_smul, zero_add] at b
  refine b.congr' (h.nz.mono fun z hz => ?_)
  dsimp only
  rw [he, smul_add, inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]

private def contourAsymptote (P : Params) (D : Ct) (f : Fields) (a : Step t G) : Mat :=
  if a.port.isSome then 0 else
    (((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • Polarization.tangent) * Polarization.principal

private theorem contourLink_limit (h : Infinity l) (r : Loops t) (v : Vec)
    (u : Paint s) (y : Gauge G) (a : Step t G) :
    Tendsto (fun z => contourLink P D r (slide v z) u y a) l
      (𝓝 (contourAsymptote P D (u (.inl ())) a)) := by
  let f := u (.inl ())
  let p := v + realize r a.offset
  simp only [contourLink, slide_shift, contourAsymptote]
  cases a.port with
  | some j =>
    have hn := (prop_limit h P f p).const_mul (gaugeV P (y j))
    simpa [Polarization.insertion] using hn
  | none =>
    refine ((kinetic_limit h P D f p).mul (leading_contour_prop h P f p)).congr' ?_
    filter_upwards [h.nz] with z hz
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]
    rfl

/-- The trace of a word beginning with a photon vertex vanishes at either end of the spatial
loop-momentum axis on the fixed contour. -/
theorem contourTrace_limit (h : Infinity l) {w : Word t G} (ha : anchored w = true)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G) :
    Tendsto (fun z => ((w.map (contourLink P D r (slide v z) u y)).prod).trace) l (𝓝 0) := by
  have hl (w : Word t G) : Tendsto (fun z => (w.map (contourLink P D r (slide v z) u y)).prod)
      l (𝓝 (w.map (contourAsymptote P D (u (.inl ())))).prod) := by
    induction w with
    | nil => exact tendsto_const_nhds
    | cons a w ih => exact (contourLink_limit h r v u y a).mul ih
  have hb : (w.map (contourAsymptote P D (u (.inl ())))).prod = 0 := by
    cases w with
    | nil => cases ha
    | cons a w =>
      change a.port.isSome = true at ha
      rw [List.map_cons, List.prod_cons, contourAsymptote, ite_eq_left ha, zero_mul]
  have hw := hl w
  rw [hb] at hw
  have ht := (tr.continuous.tendsto _).comp hw
  rw [map_zero] at ht
  exact ht

/-- The trace of a word varies continuously along the selected spatial loop-momentum component. -/
theorem contourTrace_continuous (hP : Regulated P) (w : Word t G)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G) :
    Continuous (fun z => ((w.map (contourLink P D r (slide v z) u y)).prod).trace) := by
  let f := u (.inl ())
  let m := (flavors P).mass f
  have hm : 0 < m := hP.hm.trans_le (QED.FourLoop.DressedLoop.Flavour.mass_ge hP f)
  have hlink (a : Step t G) : Continuous (fun z => contourLink P D r (slide v z) u y a) := by
    let p := v + realize r a.offset
    have hd : Continuous (fun z : ℝ => denC m 0 (bend 0 (slide p z))) := by
      simp only [den_slide]
      fun_prop
    have hs : Continuous (fun z : ℝ => slashC (bend 0 (slide p z))) := by
      simp only [slash_bend_slide]
      fun_prop
    have hp : Continuous (fun z : ℝ => prop P 0 f (bend 0 (slide p z))) := by
      have hd' := hd.inv₀ (fun z => bend_den (by simpa using hm) (slide p z))
      have hn : Continuous (fun z : ℝ => numC m (bend 0 (slide p z))) := by
        unfold numC
        exact continuous_const.sub hs
      exact (hd'.smul hn).const_smul (1/I : ℂ)
    have hv : Continuous (fun z : ℝ =>
        Polarization.insertion P D f y (bend 0 (slide p z)) a.port) := by
      cases a.port
      · simp only [Polarization.insertion, kinetic]
        exact ((hs.const_smul ((P.e^2 * D.d₂ f 0 : ℝ) : ℂ)).add
          continuous_const).const_smul (-I)
      · exact continuous_const
    have hh : Continuous (fun z => Polarization.insertion P D f y (bend 0 (slide p z)) a.port *
        prop P 0 f (bend 0 (slide p z))) := hv.mul hp
    simpa only [contourLink, slide_shift] using hh
  have hprod (w : Word t G) :
      Continuous (fun z => (w.map (contourLink P D r (slide v z) u y)).prod) := by
    induction w with
    | nil => exact continuous_const
    | cons a w ih => exact (hlink a).mul ih
  exact tr.continuous.comp (hprod w)

end

end QED.Textbook

end
