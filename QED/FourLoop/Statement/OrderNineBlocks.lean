/-
Released under Apache 2.0.
Quantifier order adapted from QED/Frozen/ThreeLoop/VertexOrderSevenPauliLimit.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.Statement.OrderNineRelease
import QED.Algebra.FormFactorProjector
import QED.LeptonProof.HMAssemblyAux
import Mathlib.Tactic.Linarith

/-!
# Assemble separately finite sums, keeping the physical quantifier order

A block can contain several graph selections and counterterm shares.
The sum identity is imposed before the Feynman prescription is removed.
A block theorem alone is conditional on renormalized counterterms.
The release theorem also requires their existence.
-/

@[expose] public section
open Filter Topology
open QED.WickModel (Params IsOnePI)
namespace QED.OrderNine

/-- The last argument is the Feynman prescription parameter. -/
abbrev Amplitude := Params → Ct → Momentum → Momentum → ℝ → Vertex

noncomputable section

/-- Share the ordinary pointwise instance across the nested vertex arguments. -/
scoped instance amplitudeAdd : AddCommGroup Amplitude := by
  letI : AddCommGroup Vertex := inferInstance
  letI : AddCommGroup (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

scoped instance amplitudeComm : AddCommMagma Amplitude := by
  letI : AddCommMagma Vertex := inferInstance
  letI : AddCommMagma (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

end

noncomputable def total : Amplitude := fun P D p' p ε =>
  Graded.familyVertex { P with ε } (flavors P) D (fun C _ => IsOnePI C) 9 p' p

def Cutoffs (P : Params) (G : Params → Prop) : Prop :=
  ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P.m < M₁ → P.m < M₂ → RM < M₁ → RM < M₂ →
    1 + c₁ + c₂ = 0 → P.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
    ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
      G { P with M₁, M₂, c₁, c₂, mγ, Λ }

def Small (P : Params) (G : Params → Ct → Momentum → Momentum → Prop) : Prop :=
  Cutoffs P fun X => ∀ D, through X D → ∃ Q > 0, ∀ p' p, shell X.m Q p' p → G X D p' p

def Approaches (Y : ℝ → Vertex) (V : Vertex) : Prop :=
  ∀ μ i j, Tendsto (fun ε => Y ε μ i j) (𝓝[>] 0) (𝓝 (V μ i j))

def Estimate (Y : Amplitude) (A η : ℝ) (P : Params) (D : Ct) (p' p : Momentum) : Prop :=
  ∃ V F, Approaches (Y P D p' p) V ∧ OneLoop.IsFormFactorPair P.e P.m p' p V F ∧
    ‖observable P F - (A:ℂ)‖ < η

def Block (Y : Amplitude) (A : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η → Small P (Estimate Y A η)

def Available : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → Cutoffs P (fun X => ∃ D, through X D)

def Split (Y : Amplitude) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m →
    Small P fun X D p' p => ∀ᶠ ε in 𝓝[>] (0:ℝ), Y X D p' p ε = total X D p' p ε

variable {P : Params}

theorem Cutoffs.zip {G H K : Params → Prop} (h : Cutoffs P G) (k : Cutoffs P H)
    (f : ∀ X, X.e = P.e → X.m = P.m → G X → H X → K X) : Cutoffs P K := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := k
  refine ⟨max S T,?_⟩
  intro A B a b hA hB hA' hB' ha hb
  rw [max_lt_iff] at hA' hB'
  obtain ⟨u,hu,U,hU⟩ := hs A B a b hA hB hA'.1 hB'.1 ha hb
  obtain ⟨v,hv,V,hV⟩ := ht A B a b hA hB hA'.2 hB'.2 ha hb
  refine ⟨min u v,lt_min hu hv,max U V,?_⟩
  intro m L hm hL hu' hU'
  rw [lt_min_iff] at hu'
  rw [max_lt_iff] at hU'
  exact f _ rfl rfl (hU m L hm hL hu'.1 hU'.1) (hV m L hm hL hu'.2 hU'.2)

theorem Small.zip {G H K : Params → Ct → Momentum → Momentum → Prop}
    (h : Small P G) (k : Small P H)
    (f : ∀ X D p' p, G X D p' p → H X D p' p → K X D p' p) : Small P K := by
  apply Cutoffs.zip h k
  intro X _ _ hG hH D hD
  obtain ⟨A,hA,ha⟩ := hG D hD
  obtain ⟨B,hB,hb⟩ := hH D hD
  refine ⟨min A B,lt_min hA hB,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rw [lt_min_iff] at h₆
  exact f X D p' p (ha _ _ ⟨h₁,h₂,h₃,h₄,h₅,h₆.1⟩) (hb _ _ ⟨h₁,h₂,h₃,h₄,h₅,h₆.2⟩)

theorem Block.add {Y Z : Amplitude} {A B : ℝ} (h : Block Y A) (k : Block Z B) :
    Block (Y + Z) (A+B) := by
  intro X he hm η hη
  apply Small.zip (h X he hm _ (half_pos hη)) (k X he hm _ (half_pos hη))
  rintro X D p' p ⟨V,F,hV,hF,hA⟩ ⟨W,G,hW,hG,hB⟩
  refine ⟨V+W,F+G,fun μ i j => (hV μ i j).add (hW μ i j),
    Lepton.Proof.HM.isFormFactorPair_add hF hG,?_⟩
  rw [show observable X (F+G) - ((A+B:ℝ):ℂ) =
    observable X F - (A:ℂ) + (observable X G - (B:ℂ)) by
      simp only [observable,Prod.snd_add,mul_add,add_div,Complex.ofReal_add]
      abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hA hB).trans_eq (add_halves η))

theorem Block.zero : Block 0 0 := by
  intro X _ _ η hη
  refine ⟨0,fun _ _ _ _ _ _ _ _ _ _ => ⟨1,one_pos,0,fun _ _ _ _ _ _ _ _ =>
    ⟨1,one_pos,fun _ _ _ => ⟨0,0,fun _ _ _ => tendsto_const_nhds,
    Lepton.Proof.HM.isFormFactorPair_zero,?_⟩⟩⟩⟩
  simpa [observable] using hη

theorem Block.sum {ι : Type} (s : Finset ι) (Y : ι → Amplitude) (A : ι → ℝ)
    (h : ∀ i ∈ s, Block (Y i) (A i)) : Block (∑ i ∈ s, Y i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Block.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QED.OrderNine
end
