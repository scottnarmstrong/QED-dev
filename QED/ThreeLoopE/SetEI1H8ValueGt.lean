/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Value
public import QED.ThreeLoopE.SetEI1InfTwo
public import QED.ThreeLoopE.SetEI1BUGtI1
public import QED.ThreeLoopE.SetEI1BUGtI3
public import QED.ThreeLoopE.SetEI1BUGtI3z
public import QED.ThreeLoopE.SetEI1BUGtI3t
public import QED.ThreeLoopE.SetEI1BUGtI4
public import QED.ThreeLoopE.SetEI1BUGtI4z
public import QED.ThreeLoopE.SetEI1BUGtI4t
public import QED.ThreeLoopE.SetEI1BUGtI5
public import QED.ThreeLoopE.SetEI1BUGtI5z
public import QED.ThreeLoopE.SetEI1BUGtI5t
public import QED.ThreeLoopE.SetEI1BUGtI7
public import QED.ThreeLoopE.SetEI1BUGtI7z

/-!
# `H8.ValueGt` from its parts

`unitsGt`: the units of the `u` step with their prefactors. Both checks of every unit are proved
(`unitsGt_ok`).

`valueGt_of` has the other parts as hypotheses:

* `LinkGt`: the value of the `u` step is the sum over the inputs of the units;
* `ConstGt`: the sum over the results of the units is the table `i1WB2Gt`;
* the families of letters on the box `(0, 1/2) × (0, 1)`, with the kernels in `s` and in `g` of the
  letters of the tables (`KerSGt`, `KerGGt`);
* the sum over the inputs and `i1WB2Gt` are analytic in each variable.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-- Unit `Gt1`. -/
def uGt1 : UData :=
  ⟨i1BUGt1.E, i1BUGt1.m, i1BUGt1.F, i1BUGt1.n0, i1BUGt1.N0, i1BUGt1.N⟩

theorem uGt1_ok : uGt1.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt1.eval_eq, i1BUGt1.chk_const, i1BUGt1.nodes_ok⟩

/-- Unit `Gt3`. -/
def uGt3 : UData :=
  ⟨i1BUGt3.E, i1BUGt3.m, i1BUGt3.F, i1BUGt3.n0, i1BUGt3.N0, i1BUGt3.N⟩

theorem uGt3_ok : uGt3.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt3.eval_eq, i1BUGt3.chk_const, i1BUGt3.nodes_ok⟩

/-- Unit `Gt3z`. -/
def uGt3z : UData :=
  ⟨i1BUGt3z.E, i1BUGt3z.m, i1BUGt3z.F, i1BUGt3z.n0, i1BUGt3z.N0, i1BUGt3z.N⟩

theorem uGt3z_ok : uGt3z.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt3z.eval_eq, i1BUGt3z.chk_const, i1BUGt3z.nodes_ok⟩

/-- Unit `Gt3t`. -/
def uGt3t : UData :=
  ⟨i1BUGt3t.E, i1BUGt3t.m, i1BUGt3t.F, i1BUGt3t.n0, i1BUGt3t.N0, i1BUGt3t.N⟩

theorem uGt3t_ok : uGt3t.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt3t.eval_eq, i1BUGt3t.chk_const, i1BUGt3t.nodes_ok⟩

/-- Unit `Gt4`. -/
def uGt4 : UData :=
  ⟨i1BUGt4.E, i1BUGt4.m, i1BUGt4.F, i1BUGt4.n0, i1BUGt4.N0, i1BUGt4.N⟩

theorem uGt4_ok : uGt4.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt4.eval_eq, i1BUGt4.chk_const, i1BUGt4.nodes_ok⟩

/-- Unit `Gt4z`. -/
def uGt4z : UData :=
  ⟨i1BUGt4z.E, i1BUGt4z.m, i1BUGt4z.F, i1BUGt4z.n0, i1BUGt4z.N0, i1BUGt4z.N⟩

theorem uGt4z_ok : uGt4z.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt4z.eval_eq, i1BUGt4z.chk_const, i1BUGt4z.nodes_ok⟩

/-- Unit `Gt4t`. -/
def uGt4t : UData :=
  ⟨i1BUGt4t.E, i1BUGt4t.m, i1BUGt4t.F, i1BUGt4t.n0, i1BUGt4t.N0, i1BUGt4t.N⟩

theorem uGt4t_ok : uGt4t.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt4t.eval_eq, i1BUGt4t.chk_const, i1BUGt4t.nodes_ok⟩

/-- Unit `Gt5`. -/
def uGt5 : UData :=
  ⟨i1BUGt5.E, i1BUGt5.m, i1BUGt5.F, i1BUGt5.n0, i1BUGt5.N0, i1BUGt5.N⟩

theorem uGt5_ok : uGt5.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt5.eval_eq, i1BUGt5.chk_const, i1BUGt5.nodes_ok⟩

/-- Unit `Gt5z`. -/
def uGt5z : UData :=
  ⟨i1BUGt5z.E, i1BUGt5z.m, i1BUGt5z.F, i1BUGt5z.n0, i1BUGt5z.N0, i1BUGt5z.N⟩

theorem uGt5z_ok : uGt5z.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt5z.eval_eq, i1BUGt5z.chk_const, i1BUGt5z.nodes_ok⟩

/-- Unit `Gt5t`. -/
def uGt5t : UData :=
  ⟨i1BUGt5t.E, i1BUGt5t.m, i1BUGt5t.F, i1BUGt5t.n0, i1BUGt5t.N0, i1BUGt5t.N⟩

theorem uGt5t_ok : uGt5t.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt5t.eval_eq, i1BUGt5t.chk_const, i1BUGt5t.nodes_ok⟩

/-- Unit `Gt7`. -/
def uGt7 : UData :=
  ⟨i1BUGt7.E, i1BUGt7.m, i1BUGt7.F, i1BUGt7.n0, i1BUGt7.N0, i1BUGt7.N⟩

theorem uGt7_ok : uGt7.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt7.eval_eq, i1BUGt7.chk_const, i1BUGt7.nodes_ok⟩

/-- Unit `Gt7z`. -/
def uGt7z : UData :=
  ⟨i1BUGt7z.E, i1BUGt7z.m, i1BUGt7z.F, i1BUGt7z.n0, i1BUGt7z.N0, i1BUGt7z.N⟩

theorem uGt7z_ok : uGt7z.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 :=
  ⟨fun _ _ => i1BUGt7z.eval_eq, i1BUGt7z.chk_const, i1BUGt7z.nodes_ok⟩

/-- The prefactor of identity 1. -/
noncomputable def preGt1 (s g : ℝ) : ℝ :=
  -g ^ 4 / (2 * (g + 1) ^ 2 * (2 * g + 1) * (s + 1) ^ 2)

/-- The prefactor of identity 3. -/
noncomputable def preGt3 (s g : ℝ) : ℝ :=
  -g ^ 4 * (2 * g ^ 2 * s + 4 * g * s + 2 * g + 2 * s + 1) /
    (2 * s * (g + 1) ^ 2 * (2 * g + 1) * (s + 1) * (g ^ 2 * s + 2 * g * s + 2 * g + s + 1))

/-- The prefactor of identity 4. -/
noncomputable def preGt4 (s g : ℝ) : ℝ :=
  g ^ 4 / (2 * (2 * g + 1) ^ 2 * (s + 1) ^ 2)

/-- The prefactor of identity 5. -/
noncomputable def preGt5 (s g : ℝ) : ℝ :=
  g ^ 4 / (2 * s * (g + 1) ^ 2 * (2 * g + 1) * (s + 1))

/-- The prefactor of identity 7. -/
noncomputable def preGt7 (s g : ℝ) : ℝ :=
  -g ^ 2 / (2 * s * (g + 1) ^ 2 * (s + 1))

/-- The units with their prefactors; the numbers are those of `i1WB2Const`. -/
noncomputable def unitsGt : UList :=
  [(preGt1, [(0, uGt1)]),
    (preGt3, [(0, uGt3), (1, uGt3z), (2, uGt3t)]),
    (preGt4, [(0, uGt4), (1, uGt4z), (2, uGt4t)]),
    (preGt5, [(0, uGt5), (1, uGt5z), (2, uGt5t)]),
    (preGt7, [(0, uGt7), (1, uGt7z)])]

/-- **The checks of all units.** -/
theorem unitsGt_ok : ∀ u ∈ unitsGt, ∀ e ∈ u.2, e.2.Ok i1BUSgt.tab i1BUSgt.b1 i1BUGgt.b1 := by
  simp only [unitsGt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨uGt1_ok,
    ⟨uGt3_ok, uGt3z_ok, uGt3t_ok⟩,
    ⟨uGt4_ok, uGt4z_ok, uGt4t_ok⟩,
    ⟨uGt5_ok, uGt5z_ok, uGt5t_ok⟩,
    ⟨uGt7_ok, uGt7z_ok⟩⟩

/-- The numbers of the kernels in `s` of the letters of `WB1`. -/
def kerGt (a : ℕ) : ℕ := [1, 2, 7, 8, 11, 3, 4, 6].getD a 12

/-- The numbers of the kernels in `s` of the letters of `WB2`. -/
def kerSGt (a : ℕ) : ℕ := [1, 2, 3, 6, 7, 8, 4, 11].getD a 12

/-- The numbers of the kernels in `g` of the letters of `WB2`. -/
def kerGGt (a : ℕ) : ℕ := [1, 3].getD a 2

/-- The kernels in `s` belong to the letters of `WB1`. -/
def KerSGt (K : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ g > 0, ∀ a t, K g (kerGt a).pred t = (t + i1BSGt g a)⁻¹

/-- The kernels in `g` belong to the letters of `WB2`. -/
def KerGGt (L : ℕ → ℝ → ℝ) : Prop := ∀ a t, L (kerGGt a).pred t = (t + i1WB2GGt a)⁻¹

/-- **The link**, with the letters `c` of the first step. -/
def LinkGt (c : ℕ → ℝ → ℝ → ℝ) : Prop := ∀ s > 0, ∀ g > 0, ∀ (Λ : ℕ → ℝ) (Y : List ℕ → ℝ),
  (∀ n, Λ n = c n s g) → (∀ w : List ℕ, Y (w.map kerGt) = mword (w.map (i1BSGt g)) s) →
    valGt s g = inVal i1BUSgt.b1 unitsGt Λ Y s g

/-- **The constants.** -/
def ConstGt : Prop := ∀ s > 0, ∀ g > 0, ∀ K L : ℕ → ℝ → ℝ,
  (∀ a t, K (kerSGt a).pred t = (t + i1WB2SGt g a)⁻¹) →
  (∀ a t, L (kerGGt a).pred t = (t + i1WB2GGt a)⁻¹) →
    outVal unitsGt (atomV i1Lam i1BUGgt.atoms) (kWord K s) (kWord L g) s g = i1WB2Gt s g

variable {c : ℕ → ℝ → ℝ → ℝ} {d : ℕ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ} {L : ℕ → ℝ → ℝ}

theorem kerGt_zero {g : ℝ} (hg : 0 < g) (a : ℕ) : (kerGt a).pred = 0 ↔ i1BSGt g a = 0 := by
  match a with
  | 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    refine iff_of_false (by decide) (ne_of_gt ?_)
    simp only [i1BSGt]
    positivity
  | n + 8 =>
    refine iff_of_false (by simp [kerGt]) (ne_of_gt ?_)
    simp only [i1BSGt]
    positivity

/-- The letters of `WB2` in `s` are letters of `WB1` with the same kernels. -/
theorem KerSGt.wb2 (h : KerSGt K) {g : ℝ} (hg : 0 < g) (a : ℕ) (t : ℝ) :
    K g (kerSGt a).pred t = (t + i1WB2SGt g a)⁻¹ := by
  match a with
  | 0 => exact h g hg 0 t
  | 1 => exact h g hg 1 t
  | 2 => exact h g hg 5 t
  | 3 => exact h g hg 7 t
  | 4 => exact h g hg 2 t
  | 5 => exact h g hg 3 t
  | 6 => exact h g hg 6 t
  | 7 => exact h g hg 4 t
  | n + 8 => exact h g hg 8 t

/-- **The value of the `u` step, chart `gt`**, from the link, the constants, the families of letters
and analyticity. -/
theorem valueGt_of (hlink : LinkGt c) (hconst : ConstGt)
    (Φ : Fams i1BUSgt.tab i1BUGgt.tab (1 / 2) 1 i1Lam c d K L) (hK : KerSGt K) (hL : KerGGt L)
    (hR : AnSep fun s g => inVal i1BUSgt.b1 unitsGt (fun n => c n s g) (kWord (K g) s) s g)
    (hB : AnSep i1WB2Gt) : ValueGt := by
  refine value_of (a := 1 / 2) (b := 1) (by norm_num) one_pos (fun s hs g hg => ?_)
    (fun s hs g hg => ?_) hR hB
  · exact hlink s hs g hg _ _ (fun _ => rfl)
      (WB2Conv.words_of_kernels (kerGt_zero hg) (hK g hg) s)
  · rw [inVal_eq unitsGt_ok i1BUSgt.tab_ok i1BUSgt.letters i1BUGgt.tab_ok
      i1BUGgt.good i1BUGgt.rows i1BUGgt.letters Φ hs hg]
    exact hconst s hs.1 g hg.1 _ _ (hK.wb2 hg.1) hL

end QED.ThreeLoopE.H8

end
