/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenFraction

/-!
# Control after finite Wick contraction and an explicit sufficient constant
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
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}

variable (S : ProjLines L (Fin (t+1))) (p : Fin (t+1) → Vec) (R : PSpace L)
variable {x : Point t}

def cost (c B K : ℝ) := K * B * loss S c ^ (t+1) * (16 * (L:ℝ)) ^ (4*L)

theorem estimate (hl : 0 < L) (d : Fin (t+1) → ℕ) {K B c : ℝ}
    (hk : 0 ≤ K) (hm : MomentumBound S R d K)
    (hc : 0 < c) (hf : ∀ ℓ : Euclidean L,
      S.maj d ℓ * nu ℓ ^ (1/2:ℝ) ≤ B * envelope ℓ)
    (hs : ∀ y : Fin L → ℝ, (∀ i, ∑ s, S.α i s * y s = 0) → y = 0)
    (hv : ∀ x ∈ simplexSet t, symanzikU S.α (simplexPoint x) ≠ 0 →
      c ≤ symanzikV S.α p S.M (simplexPoint x))
    (hd : R.totalDegree + 4 * L < 2 * (t+1)) :
    let f := contracted S.α S.M p S.q R
    ContinuousOn f (inside t) ∧ Estimate (reserve t) f (cost S c B K) := by
  have ha := fun x (hx : x ∈ inside t) => posDef_symanzikMatrix S.α (fun i => hx i) hs
  have hu : ∀ x ∈ inside t, symanzikU S.α (simplexPoint x) ≠ 0 := fun x hx => (ha x hx).det_pos.ne'
  have hp := fun x (hx : x ∈ inside t) => hv x (subset hx) (hu x hx)
  have hj := fun x (hx : x ∈ inside t) => inner S p R hx (hu x hx) (hc.trans_le (hp x hx))
  exact pass_envelope (F:=core S p R) hl
    (fun x hx => (contract_one S.α S.M p S.q R x (ha x hx) (hc.trans_le (hp x hx)) hd).symm)
    (fun x hx => (hj x hx).1) (fun x hx => (hj x hx).2)
    (fun x hx => core_bound S p R d hk hm hc hf hx (hu x hx) (hp x hx))

theorem carries (hl : 0 < L) (d : Fin (t+1) → ℕ) {B c : ℝ}
    (hP : Grows S.α S.q d R) (hb : 0 < B)
    (hc : 0 < c) (hf : ∀ ℓ : Euclidean L,
      S.maj d ℓ * nu ℓ ^ (1/2:ℝ) ≤ B * envelope ℓ)
    (hs : ∀ y : Fin L → ℝ, (∀ i, ∑ s, S.α i s * y s = 0) → y = 0)
    (hv : ∀ x ∈ simplexSet t, symanzikU S.α (simplexPoint x) ≠ 0 →
      c ≤ symanzikV S.α p S.M (simplexPoint x))
    (hd : ∑ i, d i + 4 * L < 2 * (t+1)) :
    Controlled (reserve t) (contracted S.α S.M p S.q R) := by
  obtain ⟨K,hk,hm⟩ := moment_bound S R d hP
  obtain ⟨h1,h2⟩ := estimate S p R hl d hk hm hc hf hs hv
    ((Nat.add_le_add_right hP.1 _).trans_lt hd)
  have := loss_pos S hc
  exact ⟨h1, cost S c B K, by unfold cost; positivity,h2⟩
end Shell

end
end QED.OpenCatalogue.Routing
end
