/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralResult
public import QED.FourLoop.SetOne.WordKernels

/-!
# Transverse and metric factors of the three-insertion words

The factor 1/i for each extra photon is absorbed in its insertion.
The two counterterm orientations have the same scalar coefficient.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

abbrev Word := Fin 3 → Fin 3

variable {P : Params} (hp : ChainAdmissible P)

def A (l : Fin 3) : Scalar := if l = 0 then polar hp else fun _ _ => -(P.δ₃:ℂ)/2
def E (l : Fin 3) : Scalar :=
  if l = 0 then fun ε s => (1/I * ε) * remainder hp ε s else fun _ _ => 0

theorem built_A (l : Fin 3) : Built P.m 1 (A hp l) := by
  unfold A
  split
  · exact built_polar hp
  exact Built.const _

theorem built_E (l : Fin 3) : Built P.m 1 (E hp l) := by
  unfold E
  split
  · refine Built.scale (c:=fun ε : ℝ => 1/I * ε) ?_ (built_remainder hp)
    exact (show Continuous (fun ε : ℝ => 1/I * ε) by fun_prop).continuousWithinAt
  exact Built.const _

theorem E_zero (l : Fin 3) (s : ℝ) : E hp l 0 s = 0 := by unfold E; split <;> simp

theorem A_zero (l : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    A hp l 0 s = ((if l = 0 then vacuumPolarizationLoop P s else -P.δ₃ / 2 : ℝ):ℂ) := by
  by_cases he : l = 0 <;> simp [A,he,polar_zero hp hs]

def mergeA (s A B C D : ℂ) : ℂ := A*C*s + A*D + B*C

def longitudinal (w : Word) : Scalar := fun ε s =>
  mergeA (s:ℂ)
    (mergeA s (A hp (w 0) ε s) (E hp (w 0) ε s) (A hp (w 1) ε s) (E hp (w 1) ε s))
    (E hp (w 0) ε s * E hp (w 1) ε s) (A hp (w 2) ε s) (E hp (w 2) ε s)

def metricF (w : Word) : Scalar := fun ε s =>
  (s:ℂ)*longitudinal hp w ε s + E hp (w 0) ε s * E hp (w 1) ε s * E hp (w 2) ε s

theorem long_exp (w : Word) : Expansion P.m 2 (longitudinal hp w) := by
  have a (i : Fin 3) := built_A hp (w i)
  have b (i : Fin 3) := built_E hp (w i)
  have h2 := Expansion.atom (le_refl 2) (((a 0).mul (a 1)).mul (a 2))
  have h1 := Expansion.atom (by decide : 1 ≤ 2)
    (((((a 0).mul (a 1)).mul (b 2)).add (((a 0).mul (b 1)).mul (a 2))).add
      (((b 0).mul (a 1)).mul (a 2)))
  have h0 := Expansion.const (n:=2)
    (((((a 0).mul (b 1)).mul (b 2)).add (((b 0).mul (a 1)).mul (b 2))).add
      (((b 0).mul (b 1)).mul (a 2)))
  convert (h2.add h1).add h0 using 1
  funext ε s
  unfold longitudinal mergeA power
  ring

theorem metric_exp (w : Word) : Expansion P.m 3 (metricF hp w) :=
  (long_exp hp w).shift.add (Expansion.const
    (((built_E hp (w 0)).mul (built_E hp (w 1))).mul (built_E hp (w 2))))

theorem space (w : Word) : Spacelike P (metricF hp w) (Kernels.kernel P w) := by
  intro s hs
  simp only [Kernels.kernel,Fin.prod_univ_three,Kernels.piece_eq hp _ hs.le,
    metricF,longitudinal,mergeA,E_zero,A_zero hp _ hs.le,ofReal_mul]
  ring

theorem effective (w : Word) :
    Results P (integrated P (metricF hp w) (longitudinal hp w)) (Kernels.kernel P w) :=
  results hp (metric_exp hp w) (long_exp hp w) (space hp w)

end
end QED.ChainPilot.Spectral
end
