/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue

/-!
# Renaming the limit letters of a family

Only the limit letters that occur in the table matter for a family of moving letters.
-/

public section

open Filter Topology Set

namespace QED.Polylog

/-- A family stays a family if limit letters that do not occur in the table are changed. -/
theorem MwordFamily.congr_limit {T : MwordTable} {B s : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ Λ' : ℕ → ℝ}
    (h : MwordFamily T B s c c' K Λ) (hat : T.atoms = []) (h0 : Λ' 0 = 0)
    (he : ∀ i, 0 < i → i < T.lead.length → Λ' (T.leadOf i).2 = Λ (T.leadOf i).2) :
    MwordFamily T B s c c' K Λ' :=
  { h with
    lim_zero := h0
    lim_pos := fun i hi hl => he i hi hl ▸ h.lim_pos i hi hl
    lead := fun i hi hl => he i hi hl ▸ h.lead i hi hl
    atom := by simp [hat] }

end QED.Polylog

end
