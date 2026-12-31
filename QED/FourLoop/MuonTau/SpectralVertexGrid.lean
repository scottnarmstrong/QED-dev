module

public import QED.FourLoop.MuonTau.LogDilogGrid
public import QED.FourLoop.MuonTau.IaDirectGrid
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.KappaFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real interval extensions of the frozen spectral density and vertex formula -/

@[expose] public section

open QED.Numerics QED.Polylog Real Set

namespace QED.FourLoop.MuonTau

/-- The fourth-order spectral density with positive real logarithm arguments. -/
def gridRho (V : GridInterval) : GridInterval :=
  let v2 := V.sq
  let v4 := v2.sq
  let F := 1 / 2 + v2 / 3 - v4 / 6
  let r := (1 - V) / (1 + V)
  (11 / 16 + 11 / 24 * v2 - 7 / 48 * v4 + F * gridLogFull ((1 + V).npow 3 / (8 * v2))) *
      gridLogFull ((1 + V) / (1 - V)) +
    V * (5 / 8 - 3 / 8 * v2 - (1 / 2 - v2 / 6) * gridLogFull (64 * v4 / ((1 - v2).npow 3))) +
    2 * F * (2 * gridDilog r + gridDilogNeg r)

theorem gridRho_mem {V : GridInterval} {v : ℝ} (hv : v ∈ V) (hv0 : v ∈ Ioo 0 1) :
    ThreeLoop.ksRhoFour v ∈ gridRho V := by
  have h2 := Interval.mem_sq hv
  have h4 := Interval.mem_sq h2
  rw [← pow_mul] at h4
  norm_num at h4
  have hv' : 0 < 1 - v := by linarith [hv0.2]
  have hv'' : 0 < 1 - v ^ 2 := by nlinarith [hv0.1, hv0.2]
  have hvpos := hv0.1
  have hr : (1 - v) / (1 + v) ∈ (1 - V) / (1 + V) := by interval_mem
  have hr0 : 0 < (1 - v) / (1 + v) := by positivity
  have hr1 : (1 - v) / (1 + v) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hA : (1 + v) ^ 3 / (8 * v ^ 2) ∈ (1 + V).npow 3 / (8 * V.sq) := by interval_mem
  have hB : (1 + v) / (1 - v) ∈ (1 + V) / (1 - V) := by interval_mem
  have hC : 64 * v ^ 4 / (1 - v ^ 2) ^ 3 ∈ 64 * V.sq.sq / ((1 - V.sq).npow 3) := by interval_mem
  have hlogA := gridLogFull_mem hA (by positivity)
  have hlogB := gridLogFull_mem hB (by positivity)
  have hlogC := gridLogFull_mem hC (by positivity)
  have hLi := gridDilog_mem hr hr0 hr1
  have hLiN := gridDilogNeg_mem hr hr0 hr1
  unfold ThreeLoop.ksRhoFour
  have e1 : (∑' n : ℕ, ((1 - v) / (1 + v)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) =
      Li 2 ((1 - v) / (1 + v)) := rfl
  have e2 : (∑' n : ℕ, (-((1 - v) / (1 + v))) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) =
      Li 2 (-((1 - v) / (1 + v))) := rfl
  rw [e1,e2]
  unfold gridRho
  dsimp only
  interval_mem

/-- The two spectral quadrature weights on the inner logistic grid, before multiplying by `u`. -/
def gridSpectralWeights (V : GridInterval) : GridInterval × GridInterval × GridInterval :=
  let v2 := V.sq
  let mass := 4 / ((1 - V) * (1 + V))
  let fac := 2 * v2 / (7 * (1 + V))
  (mass, fac * V * (3 - v2) / 6, fac * gridRho V)

theorem gridSpectralWeights_mem {V : GridInterval} {v : ℝ} (hv : v ∈ V) (hv0 : v ∈ Ioo 0 1) :
    4 / ((1-v) * (1+v)) ∈ (gridSpectralWeights V).1 ∧
    2 * v ^ 2 / (7 * (1+v)) * v * (3 - v ^ 2) / 6 ∈ (gridSpectralWeights V).2.1 ∧
    2 * v ^ 2 / (7 * (1+v)) * ThreeLoop.ksRhoFour v ∈ (gridSpectralWeights V).2.2 := by
  have h2 := Interval.mem_sq hv
  have hr := gridRho_mem hv hv0
  unfold gridSpectralWeights
  dsimp only
  constructor
  · interval_mem
  · constructor <;> interval_mem

/-- The vertex function written in `u = -w`, where `w = 1-x`. -/
def gridFFour (X W : GridInterval) : GridInterval :=
  let U := -W
  let A := 23 * U.npow 6 - 37 * U.npow 5 + 124 * U.npow 4 - 86 * U.npow 3 - 57 * U.sq + 99 * U + 78
  let B := 12 * U.npow 8 - 11 * U.npow 7 - 78 * U.npow 6 + 21 * U.npow 5 + 4 * U.npow 4 - 15 * U.npow 3 + 13 * U + 6
  let C := -U.npow 3 + 7 * U.sq + 8 * U + 6
  let D := -7 * U.npow 4 - 8 * U.npow 3 + 8 * U + 7
  let E := 3 * U.npow 4 + 5 * U.npow 3 + 7 * U.sq + 5 * U + 3
  let lw := gridLogFull W
  let lx := gridLogFull X
  let lp := gridLogFull (1 + W)
  A / (72 * (U - 1).sq * U * X) + B / (12 * (U - 1).npow 3 * U * X.sq) * lw +
    X * C / (12 * U.sq) * lx + D / (12 * U.sq) * lp -
    E / (6 * U.sq) * (4 * gridDilogNeg W + 2 * gridDilog W + lw * (2 * lp + lx))

theorem gridFFour_mem {X W : GridInterval} {x : ℝ} (hx : x ∈ X) (hw : 1 - x ∈ W)
    (hx0 : x ∈ Ioo 0 1) : ThreeLoop.fFour (x - 1) ∈ gridFFour X W := by
  let w := 1 - x
  let u := -w
  have hp : 0 < x := hx0.1
  have hwp : 0 < w := by dsimp [w]; linarith [hx0.2]
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hu : u ∈ -W := Interval.mem_neg hw
  have h2 := Interval.mem_sq hu
  have hlogW := gridLogFull_mem hw hwp
  have hlogX := gridLogFull_mem hx hp
  have hlogP := gridLogFull_mem (Interval.mem_add Interval.mem_one hw) (show 0 < 1+w by positivity)
  have hLi := gridDilog_mem hw hwp hw1
  have hLiN := gridDilogNeg_mem hw hwp hw1
  have hux : u + 1 = x := by unfold u w; ring
  have hu' : u = x - 1 := by unfold u w; ring
  have hneg : -u = w := by unfold u; ring
  have hsub : 1 - u = 1 + w := by unfold u; ring
  have hlog : log ((1 - u) ^ 2 * (1 + u)) = 2 * log (1 + w) + log x := by
    rw [add_comm 1 u, hux, hsub, log_mul (by positivity) hp.ne', log_pow]
    norm_num
  rw [← hu']
  unfold ThreeLoop.fFour
  change (23*u^6 - 37*u^5 + 124*u^4 - 86*u^3 - 57*u^2 + 99*u + 78) / (72*(u-1)^2*u*(u+1)) +
      (12*u^8 - 11*u^7 - 78*u^6 + 21*u^5 + 4*u^4 - 15*u^3 + 13*u + 6) /
        (12*(u-1)^3*u*(u+1)^2)*log (-u) +
      (u+1)*(-u^3+7*u^2+8*u+6)/(12*u^2)*log (1+u) +
      (-7*u^4-8*u^3+8*u+7)/(12*u^2)*log (1-u) +
      -(3*u^4+5*u^3+7*u^2+5*u+3)/(6*u^2)*(4*Li 2 u+2*Li 2 (-u)+log (-u)*log ((1-u)^2*(1+u))) ∈ gridFFour X W
  rw [hlog, hneg, add_comm 1 u, hux, hsub]
  have hLiU : Li 2 u ∈ gridDilogNeg W := hLiN
  unfold gridFFour
  dsimp only
  have h4 : (3*u^4+5*u^3+7*u^2+5*u+3 : ℝ) ∈
      3 * (-W).npow 4 + 5 * (-W).npow 3 + 7 * (-W).sq + 5 * (-W) + 3 := by interval_mem
  have hA : (23*u^6-37*u^5+124*u^4-86*u^3-57*u^2+99*u+78 : ℝ) ∈
      23 * (-W).npow 6 - 37 * (-W).npow 5 + 124 * (-W).npow 4 - 86 * (-W).npow 3 - 57 * (-W).sq + 99 * (-W) + 78 := by interval_mem
  -- Align subtraction with interval subtraction at the last term.
  rw [show -(3*u^4+5*u^3+7*u^2+5*u+3)/(6*u^2)*(4*Li 2 u+2*Li 2 w+log w*(2*log (1+w)+log x)) =
      -((3*u^4+5*u^3+7*u^2+5*u+3)/(6*u^2)*(4*Li 2 u+2*Li 2 w+log w*(2*log (1+w)+log x))) by ring,
    ← sub_eq_add_neg]
  interval_mem

/-- The signed vertex weight at an outer photon node. -/
def gridVertex (j : ℤ) : GridInterval :=
  let (x,w,_) := gridPhoton j
  (2-x) / (x*(x-1)) * (2*gridFFour x w) - 2*w*gridInsertion 1 j

theorem gridVertex_mem (j : ℤ) : vertexWeight (logistic ((j : ℝ) / 11)) ∈ gridVertex j := by
  obtain ⟨hx,hw,hs⟩ := gridPhoton_mem j
  have hF := gridFFour_mem hx hw (logistic_mem ((j : ℝ) / 11))
  have hp := gridInsertion_mem (y := 1) (by norm_num) j
  norm_num at hp
  unfold gridVertex vertexWeight ThreeLoop.kappaFour
  change _ ∈ _
  have e : ThreeLoop.piHatTwo (logistic ((j : ℝ) / 11) ^ 2 / (1 - logistic ((j : ℝ) / 11))) =
      bubble 1 (logistic ((j : ℝ) / 11)) := by simp [bubble]
  rw [e]
  dsimp only
  interval_mem

end QED.FourLoop.MuonTau
end
