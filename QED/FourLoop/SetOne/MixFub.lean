/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixVolume

/-!
# A product formula with the required intermediate absolute integrability
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

noncomputable section

abbrev Legs (d : ℕ) := Vec → (Fin d → Vec) → ℂ

def stitch (O : Vec → ℂ) (F : Legs d) (G : Legs e) (ℓ : Fin (d+e+1) → Vec) :=
  O (ℓ 0) * F (ℓ 0) (qa ℓ) * G (ℓ 0) (qb ℓ)

def pack (τ : Fin d → ℝ) (v : Fin d → Spatial) : Fin d → Vec :=
  fun i => Fin.cons (τ i) (v i)

def fiber (F : Legs d) (w : Spatial) (s : ℝ) (v : Fin d → Spatial) : ℂ :=
  ∫ τ, F (Fin.cons s w) (pack τ v)

abbrev BundleS (d e : ℕ) := ℝ × (Fin d → Spatial) × (Fin e → Spatial)

def dual (O : Vec → ℂ) (F : Legs d) (G : Legs e)
    (w : Spatial) (x : BundleS d e) :=
  O (Fin.cons x.1 w) * fiber F w x.1 x.2.1 * fiber G w x.1 x.2.2

def contracted (O : Vec → ℂ) (F : Legs d) (G : Legs e) (k : Vec) :=
  O k * jointEnergyFirstIntegral d (F k) * jointEnergyFirstIntegral e (G k)

variable {O : Vec → ℂ} {F : Legs d} {G : Legs e}

theorem dual_contract (w : Spatial) (s : ℝ) :
    (∫ v, dual O F G w (s,v)) = contracted O F G (Fin.cons s w) := by
  change (∫ v : (Fin d → Spatial) × (Fin e → Spatial),
    (O (Fin.cons s w) * fiber F w s v.1) * fiber G w s v.2) = _
  refine (integral_prod_mul (μ:=volume) (ν:=volume) (fun y => O (Fin.cons s w) * fiber F w s y)
    (fiber G w s)).trans ?_
  rw [integral_const_mul]
  rfl

theorem dual_time (hj : jointEnergyFirstIntegrable (d+e+1) (stitch O F G))
    (v : Fin (d+e+1) → Spatial) :
    (∫ τ, stitch O F G (pack τ v)) = ∫ s : ℝ, dual O F G (v 0) (s,qa v,qb v) := by
  let H : Bundle ℝ d e → ℂ := fun x =>
    let k : Vec := Fin.cons x.1 (v 0)
    O k * F k (pack x.2.1 (qa v)) * G k (pack x.2.2 (qb v))
  have hi : Integrable H := (sep_iff H).mp (hj.1 v)
  refine (sep_of_int H hi).trans (integral_congr_ae (ae_of_all _ fun s => ?_))
  let k : Vec := Fin.cons s (v 0)
  refine (integral_prod_mul (μ:=volume) (ν:=volume) (fun t => O k * F k (pack t (qa v)))
    (fun t => G k (pack t (qb v)))).trans ?_
  rw [integral_const_mul]
  rfl

theorem reduce_stitch (hj : jointEnergyFirstIntegrable (d+e+1) (stitch O F G))
    (hK : ∀ w, Integrable (dual O F G w)) :
    Reduces (stitch O F G) (contracted O F G) := by
  let L : Bundle Spatial d e → ℂ := fun x => ∫ s : ℝ, dual O F G x.1 (s,x.2)
  have hL : Integrable L := (sep_iff L).mp <|
    hj.2.congr (ae_of_all _ (dual_time hj))
  have hw (w : Spatial) :
      (∫ v, L (w,v)) = ∫ s : ℝ, contracted O F G (Fin.cons s w) := by
    refine (integral_integral_swap (f:=fun v s => dual O F G w (s,v)) (hK w).swap).trans ?_
    exact integral_congr_ae (ae_of_all _ fun s => dual_contract w s)
  refine ⟨hj,⟨fun w => ?_,?_⟩,?_⟩
  · exact (hK w).integral_prod_left.congr (ae_of_all _ (dual_contract w))
  · exact hL.integral_prod_left.congr (ae_of_all _ hw)
  · refine (integral_congr_ae (ae_of_all _ (dual_time hj))).trans ?_
    exact (sep_of_int L hL).trans (integral_congr_ae (ae_of_all _ hw))

end

end QED.ChainPilot.Mixed
end
