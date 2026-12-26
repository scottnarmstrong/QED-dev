/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.ChainCatalogue
public import QED.FourLoop.Statement.OrderNineBlocks
public import QED.ChainProof.HCValueLink

/-!
# One row per word in the signed chain sum

Each row here is a matrix from the original contraction integral. This is
an exact reindexing at fixed prescription and makes no projection claim.
-/

@[expose] public section
open QED.WickModel QED.OrderNine QED.ChainProof
namespace QED.ChainPilot.Words

variable {n : ℕ} (T : Catalogue n)

abbrev Row := (N : Fin (2*n+3+1)) × Fin (T.entries N.val).length

def repAt (r : Row T) := (T.entries r.1.val).get r.2

def key (r : Row T) := (repAt T r).word

theorem key_bij : Function.Bijective (key T) := by
  constructor
  · rintro ⟨N,i⟩ ⟨M,j⟩ he
    have e : N = M := Fin.ext
      (equal_size ((T.entries N).get i).body ((T.entries M).get j).body he)
    subst M
    have hi (k : Fin (T.entries N).length) :
        ((T.entries N).map Entry.word).get (k.cast (List.length_map _).symm) =
        ((T.entries N).get k).word := by simp
    have hk := (List.Nodup.get_inj_iff (T.distinct N)).mp
      ((hi i).trans (he.trans (hi j).symm))
    have hv := congrArg Fin.val hk
    have eij : i = j := Fin.ext hv
    rw [eij]
  · intro w
    obtain ⟨N,h⟩ := T.cover w
    obtain ⟨R,hR,hw⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
    have hn : N ≤ 2*n+3 := calc
      _ = ∑ _ : Fin N, 1 := by simp
      _ ≤ ∑ t, (R.kinds t).order := by
        apply Finset.sum_le_sum
        intro t _
        cases R.kinds t <;> decide
      _ = _ := R.order
    exact ⟨⟨⟨N,Nat.lt_succ_of_le hn⟩,i⟩,(congrArg Entry.word hi).trans hw⟩

noncomputable def wordEquiv : Row T ≃ (Fin n → Fin 3) := Equiv.ofBijective _ (key_bij T)

noncomputable def row (r : Row T) (P : Params) (p' p : Momentum) (ε : ℝ) : Vertex :=
  fun μ => Matrix.of fun α β =>
    (1/Complex.I) * (((fermionSign (repAt T r).rep : ℤ) : ℂ) *
      Lepton.contractionValue₂ { P with ε } (chainFlavors P) (repAt T r).rep
        (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => α) (fun _ => β) (fun _ => μ))

theorem row_sum (P : Params) (p' p : Momentum) (ε : ℝ) :
    VPChain.vertexChain n { P with ε } (chainFlavors P) p' p =
      ∑ r : Row T, row T r P p' p ε := by
  funext μ
  ext α β
  rw [vertex_eq T, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [Row, Fintype.sum_sigma, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rfl

theorem row_limit {P : Params} {p' p : Momentum} {V : Row T → Vertex}
    (h : ∀ r, Approaches (row T r P p' p) (V r)) :
    VPChain.IsVertexChainLimit n P (chainFlavors P) p' p (∑ r, V r) := by
  intro μ i j
  simp only [row_sum T,Finset.sum_apply,Matrix.sum_apply]
  exact tendsto_finsetSum _ fun r _ => h r μ i j

end QED.ChainPilot.Words
end
