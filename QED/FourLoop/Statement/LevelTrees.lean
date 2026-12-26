/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelShift

/-!
# The top-degree variations for all n ≥ 2
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {k : ℕ}
variable (P : Params) (Φ : Lepton.Flavors F) (D E : Counterterms F) (h : Agree D E (k+1))

def fermionTree (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (k : ℕ) (f : F) (p : Fin 4 → ℝ) :=
  ((P.e ^ (2*(k+2)) * D.d₂ f (k+1) : ℝ) : ℂ) • Dirac.slash p +
    ((P.e ^ (2*(k+2)) * D.dm f (k+1) * Φ.mass f : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

include h in
theorem self_plus (f : F) (p : Fin 4 → ℝ) (α β : Fin 4) :
    selfEnergyPart P Φ D f (k+2) p α β + fermionTree P Φ D k f p α β =
    selfEnergyPart P Φ E f (k+2) p α β + fermionTree P Φ E k f p α β := by
  have h₀ := selfEnergyPart_two_add_tree P Φ (shift P.e D k) (shift P.e E k)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl f p α β
  have h₁ : ∀ A, seTree P Φ (shift P.e A k) f p = fermionTree P Φ A k f p := by
    intro A
    simp only [seTree,fermionTree,shift,↓reduceIte,show 2*(k+2) = 4+2*k by omega,pow_add,mul_assoc]
  rw [h₁,h₁] at h₀
  have hs := onePI_shift P {Φ with openLine := f} D E ![p] ![p] ![] ![α] ![β] ![]
    (j:=0) (by decide) h
  have hu := congrArg (fun z => (1 / I) * z) hs
  simp only [selfEnergyPart, Matrix.of_apply] at h₀ ⊢
  simp only [mul_sub,Nat.add_zero] at hu
  linear_combination h₀ + hu

include h in
theorem photon_plus (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationPart P Φ D (k+2) p μ ν +
      ((P.e ^ (2*(k+2)) * D.d₃ (k+1) * vpT p μ ν : ℝ) : ℂ) =
    vacuumPolarizationPart P Φ E (k+2) p μ ν +
      ((P.e ^ (2*(k+2)) * E.d₃ (k+1) * vpT p μ ν : ℝ) : ℂ) := by
  have h₀ := vacuumPolarizationPart_two_add_tree P Φ (shift P.e D k) (shift P.e E k)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl p μ ν
  have h₁ : ∀ A : Counterterms F, P.e ^ 4 * (shift P.e A k).d₃ 1 =
      P.e ^ (2*(k+2)) * A.d₃ (k+1) := by
    intro A
    simp only [shift,↓reduceIte,show 2*(k+2) = 4+2*k by omega,pow_add,mul_assoc]
  rw [h₁,h₁] at h₀
  have hs := onePI_shift P Φ D E ![] ![] ![p,-p] ![] ![] ![μ,ν] (j:=0) (by decide) h
  have hu := congrArg (fun z => (1 / I) * z) hs
  simp only [vacuumPolarizationPart] at h₀ ⊢
  simp only [mul_sub,Nat.add_zero] at hu
  linear_combination h₀ + hu

include h in
theorem vertex_add (f : F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    vertexPart P Φ D f (k+2) p' p μ =
    vertexPart P Φ E f (k+2) p' p μ +
      ((P.e ^ (2*(k+2)+1) * (D.d₁ f (k+1)-E.d₁ f (k+1)) : ℝ) : ℂ) • Dirac.gamma μ := by
  have h₀ := vertexPart_two_sub P Φ (shift P.e D k) (shift P.e E k) f rfl rfl rfl rfl p' p μ
  have h₁ : P.e^4 * ((shift P.e D k).d₁ f 1 - (shift P.e E k).d₁ f 1) * P.e =
      P.e ^ (2*(k+2)+1) * (D.d₁ f (k+1)-E.d₁ f (k+1)) := by
    simp only [shift,↓reduceIte,show 2*(k+2) = 4+2*k by omega,pow_add]
    ring
  rw [h₁] at h₀
  ext i j
  have hv := congrArg (fun M => M i j) h₀
  have hs := onePI_shift (nf:=1) (nA:=1) P {Φ with openLine := f} D E
    (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ)
    (j:=1) (by decide) h
  have hu := congrArg (fun z => (1 / I) * z) hs
  simp only [vertexPart, Matrix.of_apply, Matrix.add_apply] at hv ⊢
  simp only [mul_sub] at hu
  linear_combination hv + hu

end
end QED.Numerical.Level
end
