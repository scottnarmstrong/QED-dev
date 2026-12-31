module

public import QED.FourLoop.MuonTau.Statement
public import QED.GradedProof.RPi4Reduce

/-! Fixed charges and masses with independent fermion regulator pairs. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)

variable {n : ℕ}

abbrev Flavour (n : ℕ) := Fin 3 ⊕ Fin n × Fin 3
abbrev Terms (n : ℕ) := Graded.Counterterms (Flavour n)
abbrev Momentum := Fin 4 → ℝ
abbrev Vertex := Fin 4 → Matrix (Fin 4) (Fin 4) ℂ

/-- The two cancellations in one complete fermion block. -/
structure Pair (m a b c d : ℝ) : Prop where
  first : m < a
  second : m < b
  charge : 1 + c + d = 0
  mass : m ^ 2 + c * a ^ 2 + d * b ^ 2 = 0

/-- No condition on the separation or ordering of any two regulator masses. -/
structure Fermions (P : Params) (H : Fin n → HeavyLepton) : Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  heavy : ∀ i, P.m < (H i).m
  electron : Pair P.m P.M₁ P.M₂ P.c₁ P.c₂
  pairs : ∀ i, Pair (H i).m (H i).M₁ (H i).M₂ (H i).c₁ (H i).c₂

/-- The photon range needed at fixed regulators. -/
structure Physical (P : Params) (H : Fin n → HeavyLepton) : Prop extends Fermions P H where
  photon : 0 < P.mγ
  ordered : P.mγ < P.Λ
  small : P.mγ < 2 * P.m

/-- The on-shell subtraction equations of this theory. -/
def Lower (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : Prop :=
  Graded.IsRenormalizedThrough P (leptonFlavors P H) D Graded.leptonRep 2

/-- A fresh solution for each choice of flavours and regulators. -/
theorem Physical.exists_lower {P : Params} {H : Fin n → HeavyLepton} (h : Physical P H) :
    ∃ D, Lower P H D :=
  GradedProof.RPi4.exists_renormalized P H h.he h.hm h.photon (h.photon.trans h.ordered)
    h.electron.first h.electron.second h.heavy (fun i => (h.pairs i).first)
    (fun i => (h.pairs i).second) h.electron.charge h.electron.mass
    (fun i => (h.pairs i).charge) (fun i => (h.pairs i).mass)

end QED.FourLoop.MuonTau

end
