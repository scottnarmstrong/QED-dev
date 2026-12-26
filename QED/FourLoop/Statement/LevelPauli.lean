/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelSolver
public import QED.FourLoop.Statement.OrderNineResidual
public import QED.GradedProof.X2Bridge

/-!
# Removing the unconstrained order-nine vertex tree

At fixed prescription only F₁ is affected. The estimate statement
consequently depends only on the first three levels, for the total and
also for the exact remainder after removing I(a).
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section

variable {P : Params} {D E : Ct} {Y : Amplitude} {A η : ℝ} {p' p : Momentum}

def delta (P : Params) (D E : Ct) : ℝ :=
  P.e^8 * (D.d₁ (Sum.inl 0) 3 - E.d₁ (Sum.inl 0) 3)

def tree (P : Params) (D E : Ct) : Vertex :=
  fun μ => ((delta P D E * P.e : ℝ):ℂ) • Dirac.gamma μ

theorem total_change (h : Agree D E 3) (p' p : Momentum) (ε : ℝ) :
    total P D p' p ε = total P E p' p ε + tree P D E := by
  funext μ
  have hv := vertex_add (k:=2) {P with ε} (flavors P) D E h (.inl 0) p' p μ
  have he : P.e^(2*(2+2)+1) * (D.d₁ (.inl 0) (2+1) - E.d₁ (.inl 0) (2+1)) =
      delta P D E * P.e := by unfold delta; norm_num; ring
  rw [he] at hv
  exact hv

theorem triple_change (h : Agree D E 3) (p' p : Momentum) (ε : ℝ) :
    triple P D p' p ε = triple P E p' p ε := by
  have hh : hmParams P D = hmParams P E := by
    obtain ⟨h₁,h₂,hm⟩ := h.1 (.inl 0) 0 (by decide)
    simp only [hmParams,h₁,h₂,hm,h.2 0 (by decide)]
  rw [triple_eq,triple_eq,hh]

theorem rest_change (h : Agree D E 3) (p' p : Momentum) (ε : ℝ) :
    rest P D p' p ε = rest P E p' p ε + tree P D E := by
  have ht := total_change (P:=P) h p' p ε
  rw [exact_split] at ht
  change triple P D p' p ε + rest P D p' p ε =
    (triple P E p' p ε + rest P E p' p ε) + tree P D E at ht
  rw [triple_change h,add_assoc] at ht
  exact add_left_cancel ht

theorem Estimate.add_tree (h : Estimate Y A η P E p' p)
    (ht : ∀ ε, Y P D p' p ε = Y P E p' p ε + tree P D E) :
    Estimate Y A η P D p' p := by
  obtain ⟨V,F,hv,hf,hb⟩ := h
  refine ⟨V + tree P D E,(F.1 + delta P D E,F.2),?_,isFormFactorPair_add_gamma hf _,hb⟩
  intro μ i j
  simp only [ht,Pi.add_apply,Matrix.add_apply]
  exact (hv μ i j).add tendsto_const_nhds

theorem estimate_congr (h : Agree D E 3) :
    Estimate total A η P D p' p ↔ Estimate total A η P E p' p :=
  ⟨fun g => g.add_tree (total_change (below_symm h) _ _),
   fun g => g.add_tree (total_change h _ _)⟩

theorem estimate_rest_congr (h : Agree D E 3) :
    Estimate rest A η P D p' p ↔ Estimate rest A η P E p' p :=
  ⟨fun g => g.add_tree (rest_change (below_symm h) _ _),
   fun g => g.add_tree (rest_change h _ _)⟩

end
end QED.OrderNine
end
