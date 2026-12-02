/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlBranches
public import QED.Polylog.LiN
import QED.ThreeLoopD.SetDMastersI2P2UlAbel

/-!
# Symmetric lower-branch weights

Abel's dilogarithm relation simplifies the reflected cap contribution.
The remaining logarithms are those of the two residual simplex lengths
and their sum after the reciprocal substitution.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD

/-- Symmetric lower length weight for the measure (du/u). -/
@[expose] noncomputable def i2P2Ul_lowWeightZero (u p : ℝ) : ℝ :=
  3/2*(log (1-u)+log (1-p))-log (1-u-p)

/-- Symmetric lower angular weight including the shifted-photon logarithm. -/
@[expose] noncomputable def i2P2Ul_lowWeightLog (u p : ℝ) : ℝ :=
  let R := 1-u-p
  let B := log (1-u)
  let C := log (1-p)
  let L := log R
  let S := B+C
  log (u*p)*(2*S-L)+3*S-2*L+3/4*(B^2+C^2)-S*L/2-Li₂ (u*p/(R+u*p))-(S-L)^2/2

private noncomputable def lowLogSq (x : ℝ) : ℝ := x^2/2+2*x

private theorem i2P2Ul_low_weight_raw {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (hR : 0 < 1-u-p) :
    let q := u*p
    let B := log (1-u)
    let C := log (1-p)
    let L := log (1-u-p)
    u*i2P2Ul_W0 q u = 2*B+C-L ∧
    u*i2P2Ul_W1 q u =
      2*(lowLogSq (log u+B)-lowLogSq (log u+L-C)+Li₂ p-Li₂ (p/(1-u))) -
        lowLogSq (log q)+lowLogSq (log q+L-C) := by
  dsimp only
  have hb : 0 < 1-u := by linarith
  have hc : 0 < 1-p := by linarith
  have hq := mul_pos hu hp
  have hh : u*p < u*(1-u) := mul_lt_mul_of_pos_left (by linarith) hu
  have ep : u*p/u = p := by field_simp
  have eqK : u*p/(u*(1-u)) = p/(1-u) := by field_simp
  have er : u*p-u*(u*p*u/(u-u*p)) = u*p*(1-u-p)/(1-p) := by
    rw [show u-u*p = u*(1-p) by ring]
    field_simp [hu.ne',hc.ne']
    ring
  have eT : (u*(1-u)-u*p)/(1-p) = u*(1-u-p)/(1-p) := by ring
  have lK := log_mul hu.ne' hb.ne'
  have lr : log (u*p*(1-u-p)/(1-p)) = log (u*p)+log (1-u-p)-log (1-p) := by
    rw [log_div (mul_pos hq hR).ne' hc.ne', log_mul hq.ne' hR.ne']
  have lT : log (u*(1-u-p)/(1-p)) = log u+log (1-u-p)-log (1-p) := by
    rw [log_div (mul_pos hu hR).ne' hc.ne', log_mul hu.ne' hR.ne']
  simp only [i2P2Ul_W0,i2P2Ul_W1,i2P2Ul_V,ite_eq_left hh,er,eT,ep,eqK,
    lK,lr,lT,i2P2Ul_fullPrim,lowLogSq]
  constructor <;> field_simp [hu.ne'] <;> ring

private theorem i2P2Ul_low_abel {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (hR : 0 < 1-u-p) :
    let R := 1-u-p
    let B := log (1-u)
    let C := log (1-p)
    Li₂ (p/(1-u))+Li₂ (u/(1-p)) =
      Li₂ (u*p/(R+u*p))+Li₂ p+Li₂ u+B*C := by
  have hb : 0 < 1-u := by linarith
  have hc : 0 < 1-p := by linarith
  have hr : 0 < (1-u)*(1-p) := mul_pos hb hc
  let x := p/(1-u)
  let y := u/(1-p)
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hp hb,(div_lt_one hb).2 (by linarith)⟩
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu hc,(div_lt_one hc).2 (by linarith)⟩
  have ed : 1-x*y = (1-u-p)/((1-u)*(1-p)) := by
    dsimp only [x,y]
    field_simp [hb.ne',hc.ne']
    ring
  have ea : (1-x)/(1-x*y) = 1-p := by
    rw [ed]
    dsimp only [x]
    field_simp [hR.ne',hb.ne',hc.ne']
  have eb : (1-y)/(1-x*y) = 1-u := by
    rw [ed]
    dsimp only [y]
    field_simp [hR.ne',hb.ne',hc.ne']
    ring
  have h := i2P2Ul_Li_two_abel hx hy
  dsimp only at h
  rw [ea,eb] at h
  have ep : x*(1-u) = p := by dsimp only [x]; field_simp
  have eu : y*(1-p) = u := by dsimp only [y]; field_simp
  have exy : x*y = u*p/(1-u-p+u*p) := by
    rw [show 1-u-p+u*p = (1-u)*(1-p) by ring]
    dsimp only [x,y]
    rw [div_mul_div_comm, mul_comm p u]
  rw [ep,eu,exy] at h
  simpa only [Li_two,x,y,mul_comm (log (1-p)) (log (1-u))] using h

/-- The arithmetic means of the original weights and their reciprocal reflections. -/
theorem i2P2Ul_low_weight_pair {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (hR : 0 < 1-u-p) :
    let q := u*p
    (u*i2P2Ul_W0 q u+p*i2P2Ul_W0 q p)/2 = i2P2Ul_lowWeightZero u p ∧
    (u*(i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u)+
      p*(i2P2Ul_W1 q p+log q*i2P2Ul_W0 q p))/2 = i2P2Ul_lowWeightLog u p := by
  have hR' : 0 < 1-p-u := by linarith
  obtain ⟨e0,e1⟩ := i2P2Ul_low_weight_raw hu hp hR
  obtain ⟨e0',e1'⟩ := i2P2Ul_low_weight_raw hp hu hR'
  have eA := i2P2Ul_low_abel hu hp hR
  dsimp only at e0 e1 e0' e1' eA ⊢
  simp only [mul_comm p u, show 1-p-u = 1-u-p by ring] at e0' e1'
  constructor
  · rw [e0,e0',i2P2Ul_lowWeightZero]
    ring
  · simp only [mul_add,mul_left_comm u (log (u*p)),mul_left_comm p (log (u*p)),e0,e0',e1,e1',
      i2P2Ul_lowWeightLog,lowLogSq]
    have hq := log_mul hu.ne' hp.ne'
    rw [hq]
    linear_combination -eA

end QED.ThreeLoopD
