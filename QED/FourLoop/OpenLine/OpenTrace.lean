/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenParentSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clear all electron denominators before taking the soft Pauli trace
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)

theorem scaled_line (n : ℕ) (V : Fin (n+1) → SeCtDual) (G : Fin n → SeCtDual)
    (w : ℂ) (z : Fin n → ℂ) :
    dualProd n (fun i => w • V i) (fun i => z i • G i) =
      (w^(n+1) * ∏ i, z i) • dualProd n V G := by
  induction n with
  | zero => simp [dualProd]
  | succ n ih =>
    simp only [dualProd,ih]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [Fin.prod_univ_succ]
    congr 1
    ring

def project (f : Fin 3 → Lor → (Fin 4 → Lor) → SeCtDual) :=
  let h := fun b μ => ∑ r : Fin 4 → Lor, (∏ c, sdTraceMetricSign (r c)) • f b μ r
  seCovPauliValue (fun μ => (h 0 μ).fst) (fun b μ => (h b μ).snd)

theorem project_smul (z : ℂ) (f : Fin 3 → Lor → (Fin 4 → Lor) → SeCtDual) :
    project (fun b μ r => z • f b μ r) = z * project f := by
  have he (b μ) : (∑ r : Fin 4 → Lor, (∏ c, sdTraceMetricSign (r c)) • z • f b μ r) =
      z • ∑ r, (∏ c, sdTraceMetricSign (r c)) • f b μ r := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simp only [project,he,TrivSqZeroExt.fst_smul,TrivSqZeroExt.snd_smul,seCovPauliValue_smul]

def clearedProp (c : ℂ) (v : Fin 4 → ℂ) (u : Fin 3) : SeCtDual :=
  let N := sdUnitNumerator v
  ((dotV v v+1) • N, -(c • (N * gamma u.succ * N)))

theorem prop_clear (c : ℂ) (v : Fin 4 → ℂ) (u : Fin 3) (h : dotV v v + 1 ≠ 0) :
    seCtProp c v u = ((dotV v v + 1) ^ 2)⁻¹ • clearedProp c v u := by
  let d := dotV v v + 1
  let A := sdUnitNumerator v
  have hd : d ≠ 0 := h
  apply TrivSqZeroExt.ext
  · change d⁻¹ • A = (d^2)⁻¹ • d • A
    rw [smul_smul, show (d^2)⁻¹*d=d⁻¹ by field_simp]
  · change -(c • ((d⁻¹ • A) * gamma u.succ * (d⁻¹ • A))) =
        (d^2)⁻¹ • -(c • (A * gamma u.succ * A))
    simp only [smul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,← inv_pow]
    rw [show c * (d⁻¹ * d⁻¹) = d⁻¹^2 * c by ring]

namespace Index

def v (a : Index) (ℓ : Fin 4 → Vec) (i : Fin 8) := cx (a.q ℓ i)
def den (a : Index) (ℓ : Fin 4 → Vec) (i : Fin 8) := dotV (a.v ℓ i) (a.v ℓ i) + 1
def regular (a : Index) (ℓ : Fin 4 → Vec) := ∀ i, a.den ℓ i ≠ 0
def denom (a : Index) (ℓ : Fin 4 → Vec) := (∏ i, a.den ℓ i)^2
def ct (a : Index) (i : Fin 8) := (OpenData.coef (a.side i) : ℂ)

def vector (a : Index) (μ : Lor) (r : Fin 4 → Lor) (i : Fin 9) : SeCtDual :=
  TrivSqZeroExt.inl (gamma (a.label μ r i.rev))

def product (a : Index) (ℓ : Fin 4 → Vec) (b : Fin 3) (μ : Lor) (r : Fin 4 → Lor) :=
  dualProd 8 (a.vector μ r) (fun i => clearedProp (a.ct i) (a.v ℓ i) b)

def numerator (a : Index) (ℓ : Fin 4 → Vec) := project (a.product ℓ)

theorem den_nonzero (a : Index) (ℓ : Fin 4 → Vec) (h : a.regular ℓ) : a.denom ℓ ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => h i))

end Index

end
end QED.OpenCatalogue.Routing
end
