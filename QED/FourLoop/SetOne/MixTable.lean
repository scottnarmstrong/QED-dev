/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixRows5
public import QED.FourLoop.SetOne.MixRows6
public import QED.FourLoop.SetOne.MixRows7
public import QED.FourLoop.SetOne.MixRows8
public import QED.FourLoop.SetOne.MixRows9
public import QED.FourLoop.SetOne.MixMap

/-!
# The mixed selector as a direct summand of the full order-nine amplitude
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open OrderNine

def rows : ∀ n, List (Entry n)
  | 5 => rows5
  | 6 => rows6
  | 7 => rows7
  | 8 => rows8
  | 9 => rows9
  | _ => []

theorem empty (n : ℕ) (h : n < 5 ∨ 9 < n) : rows n = [] := by
  unfold rows
  split <;> first | rfl | omega

def table : Table where
  rows := rows
  distinct := by
    intro n
    by_cases h : n < 5 ∨ 9 < n
    · rw [empty n h,List.map_nil]
      exact List.nodup_nil
    rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact unique5
    · exact unique6
    · exact unique7
    · exact unique8
    · exact unique9
  bound := fun n hn => empty n (.inr hn)

theorem covered : Covered table := by
  unfold Covered
  decide +kernel

theorem counts : (List.range 10).map (fun n => (table.rows n).length) =
    [0,0,0,0,0,8,12,12,16,6] := by decide +kernel

noncomputable def selected : Amplitude := part table
noncomputable def others : Amplitude := complement table

theorem split : total = triple + (selected + others) := by
  rw [exact_split,decompose table]
  rfl

end QED.ChainPilot.Mixed
end
