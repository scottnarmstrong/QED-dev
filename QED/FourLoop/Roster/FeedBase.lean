/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradePatch
public import QED.FourLoop.Roster.SourceLimits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keys and values of lower-order source graphs
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


abbrev Row (nf na k : ℕ) := Σ n, Entry nf na k n

def rows (T : Table nf na k) : List (Row nf na k) :=
  (List.range (k+1)).flatMap fun n => (T.inputs n).map (Sigma.mk n)

structure Skeleton (nf na : ℕ) where
  n : ℕ
  kinds : Fin n → Wick.VertexKind
  rep : Contraction nf na kinds
  good : IsOnePI rep

def skeleton (r : Row nf na k) : Skeleton nf na :=
  ⟨r.1,gKinds r.2.kinds,toGK r.2.rep,(irreducible _).mpr r.2.irreducible⟩

def Skeleton.key (z : Skeleton nf na) := signature z.rep 0

structure External (nf na : ℕ) where
  pOut : Fin nf → Momentum
  pIn : Fin nf → Momentum
  kIn : Fin na → Momentum
  α : Fin nf → Fin 4
  β : Fin nf → Fin 4
  μ : Fin na → Fin 4
  balanced : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j

variable (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External nf na)

def value (r : Row nf na k) :=
  Table.value P Φ D X.pOut X.pIn X.kIn X.α X.β X.μ r.2

def amount (z : Skeleton nf na) :=
  (fermionSign z.rep : ℂ) * Graded.contractionValue P Φ D z.rep 0
    X.pOut X.pIn X.kIn X.α X.β X.μ

theorem keyed [Rooted nf na] {w z : Skeleton nf na} (he : w.key = z.key) :
    amount P Φ D X w = amount P Φ D X z := by
  rcases w with ⟨n,κ,C,hc⟩
  rcases z with ⟨m,κ',C',hc'⟩
  change signature C 0 = signature C' 0 at he
  have hn := congrArg List.length he
  rw [signature,signature,List.length_map,List.length_map,full hc,full hc'] at hn
  subst m
  obtain ⟨π,hκ,hh,hg⟩ := (identifies hc hc').mp he
  change (fermionSign C:ℂ) * Graded.contractionValue P Φ D C 0 _ _ _ _ _ _ =
    (fermionSign C':ℂ) * Graded.contractionValue P Φ D C' 0 _ _ _ _ _ _
  conv_rhs => rw [hh,hg,fermionSign_relabelK,contractionValue_relabelK _ _ _ _ _ hc _ X.balanced]

theorem total (T : Table nf na k) :
    (rows T |>.map (value P Φ D X)).sum =
    T.inputSum P Φ D X.pOut X.pIn X.kIn X.α X.β X.μ := by
  rw [rows,Table.inputSum,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  generalize List.range (k+1) = xs
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,List.map_map]
    rfl

theorem two [Rooted nf na] (T : Table nf na k) (hc : T.Complete) (hz : T.Clears 1) :
    (rows T |>.map (value P Φ (cleared D 1) X)).sum =
    Graded.onePIPart P Φ (cleared D 1) nf na k X.pOut X.pIn X.kIn X.α X.β X.μ := by
  rw [total,T.lower P Φ D _ _ _ X.balanced _ _ _ hc hz]

end
end QED.OrderNine.Campaign.Source.Reduction
end
