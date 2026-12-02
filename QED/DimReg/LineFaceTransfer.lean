/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFaceRelabel

/-!
# Zero-order transfer to a face family

At a nonnegative label the face family has a positive label and the
restrictions in the relabelling theorem coincide.
-/

open Filter MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe Irr)

public section

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N M : ℕ}

/-- (A0-4) Zero-order face transfer: at a nonnegative label the value equals the value of a
face family (any line family whose polynomial is the restriction) at the positive label. -/
theorem LineFamily.val_eq_val_face (F : LineFamily N) (F' : LineFamily M)
    (hLp : F.Lp = F'.Lp) (g : Fin M ↪ Fin N)
    (hG : ∀ x ∈ posOrthant M, F'.S.G.eval x = F.S.G.eval (mellinZeroExtend g x))
    (n : Fin N → ℤ) (hn : ∀ i, 0 ≤ n i) (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ F.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin M → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v i : ℝ) * l.re - 1)) *
        F'.S.G.eval x ^ (-(s + h * l.re))) (posOrthant M))
    {d : ℂ} (hd : Irr d) :
    F.val n d = F'.val (n ∘ g) d := by
  let e := Function.Embedding.refl (Fin M)
  have he (x : Fin M → ℝ) : mellinZeroExtend e x = x :=
    funext fun i => mellinZeroExtend_apply e x i
  have hn' (i : Fin M) : 0 < (n ∘ g) i := (ha (g i)).mp ⟨i, rfl⟩
  have hre (i : Fin M) : i ∈ Set.range e := ⟨i, rfl⟩
  refine F.val_eq_of_face F' hLp n (n ∘ g) none none
    (fun i => (by decide : (-1 : ℤ) ≤ 0).trans (hn i))
    (fun i => by simp; have := hn i; omega)
    (fun i => by have := hn' i; omega)
    (fun i => iff_of_false (ne_of_gt ((by decide : (-1 : ℤ) < 0).trans (hn' i))) (by simp))
    rfl g e ha (fun i => iff_of_true (hre i) (hn' i)) (fun _ => rfl)
    (fun x hx => by rw [he]; exact (hG x hx).symm)
    (by simp) (fun x hx => hG x hx ▸ F'.pos x hx) hlin
    (fun i hi => (hi (hre i)).elim) v h hh (fun c s => ?_) hd
  filter_upwards [hbase c s] with l hl
  apply (integrableOn_congr_fun _ (measurableSet_posOrthant M)).mp hl
  intro x hx
  simp only [hG x hx]

end QED.DimReg.LineCont

end
