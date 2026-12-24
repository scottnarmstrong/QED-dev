/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Value
public import QED.ThreeLoopE.SetEI1InfTwo
public import QED.ThreeLoopE.SetEI1BULtI1
public import QED.ThreeLoopE.SetEI1BULtI1z
public import QED.ThreeLoopE.SetEI1BULtI2
public import QED.ThreeLoopE.SetEI1BULtI2z
public import QED.ThreeLoopE.SetEI1BULtI3
public import QED.ThreeLoopE.SetEI1BULtI3z
public import QED.ThreeLoopE.SetEI1BULtI3t
public import QED.ThreeLoopE.SetEI1BULtI4
public import QED.ThreeLoopE.SetEI1BULtI4z
public import QED.ThreeLoopE.SetEI1BULtI4t
public import QED.ThreeLoopE.SetEI1BULtI5
public import QED.ThreeLoopE.SetEI1BULtI5z
public import QED.ThreeLoopE.SetEI1BULtI5t

/-!
# `H8.ValueLt` from its parts

`unitsLt`: the units of the `u` step with their prefactors. Both checks of every unit are proved
(`unitsLt_ok`).

`valueLt_of` has the other parts as hypotheses:

* `LinkLt`: the value of the `u` step is the sum over the inputs of the units;
* `ConstLt`: the sum over the results of the units is the table `i1WB2Lt`;
* the families of letters on the box `(0, 1) × (0, 1)`, with the kernels in `s` and in `g` of the
  letters of the tables (`KerSLt`, `KerGLt`);
* the sum over the inputs and `i1WB2Lt` are analytic in each variable.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-- Unit `Lt1`. -/
def uLt1 : UData :=
  ⟨i1BULt1.E, i1BULt1.m, i1BULt1.F, i1BULt1.n0, i1BULt1.N0, i1BULt1.N⟩

theorem uLt1_ok : uLt1.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt1.eval_eq, i1BULt1.chk_const, i1BULt1.nodes_ok⟩

/-- Unit `Lt1z`. -/
def uLt1z : UData :=
  ⟨i1BULt1z.E, i1BULt1z.m, i1BULt1z.F, i1BULt1z.n0, i1BULt1z.N0, i1BULt1z.N⟩

theorem uLt1z_ok : uLt1z.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt1z.eval_eq, i1BULt1z.chk_const, i1BULt1z.nodes_ok⟩

/-- Unit `Lt2`. -/
def uLt2 : UData :=
  ⟨i1BULt2.E, i1BULt2.m, i1BULt2.F, i1BULt2.n0, i1BULt2.N0, i1BULt2.N⟩

theorem uLt2_ok : uLt2.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt2.eval_eq, i1BULt2.chk_const, i1BULt2.nodes_ok⟩

/-- Unit `Lt2z`. -/
def uLt2z : UData :=
  ⟨i1BULt2z.E, i1BULt2z.m, i1BULt2z.F, i1BULt2z.n0, i1BULt2z.N0, i1BULt2z.N⟩

theorem uLt2z_ok : uLt2z.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt2z.eval_eq, i1BULt2z.chk_const, i1BULt2z.nodes_ok⟩

/-- Unit `Lt3`. -/
def uLt3 : UData :=
  ⟨i1BULt3.E, i1BULt3.m, i1BULt3.F, i1BULt3.n0, i1BULt3.N0, i1BULt3.N⟩

theorem uLt3_ok : uLt3.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt3.eval_eq, i1BULt3.chk_const, i1BULt3.nodes_ok⟩

/-- Unit `Lt3z`. -/
def uLt3z : UData :=
  ⟨i1BULt3z.E, i1BULt3z.m, i1BULt3z.F, i1BULt3z.n0, i1BULt3z.N0, i1BULt3z.N⟩

theorem uLt3z_ok : uLt3z.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt3z.eval_eq, i1BULt3z.chk_const, i1BULt3z.nodes_ok⟩

/-- Unit `Lt3t`. -/
def uLt3t : UData :=
  ⟨i1BULt3t.E, i1BULt3t.m, i1BULt3t.F, i1BULt3t.n0, i1BULt3t.N0, i1BULt3t.N⟩

theorem uLt3t_ok : uLt3t.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt3t.eval_eq, i1BULt3t.chk_const, i1BULt3t.nodes_ok⟩

/-- Unit `Lt4`. -/
def uLt4 : UData :=
  ⟨i1BULt4.E, i1BULt4.m, i1BULt4.F, i1BULt4.n0, i1BULt4.N0, i1BULt4.N⟩

theorem uLt4_ok : uLt4.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt4.eval_eq, i1BULt4.chk_const, i1BULt4.nodes_ok⟩

/-- Unit `Lt4z`. -/
def uLt4z : UData :=
  ⟨i1BULt4z.E, i1BULt4z.m, i1BULt4z.F, i1BULt4z.n0, i1BULt4z.N0, i1BULt4z.N⟩

theorem uLt4z_ok : uLt4z.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt4z.eval_eq, i1BULt4z.chk_const, i1BULt4z.nodes_ok⟩

/-- Unit `Lt4t`. -/
def uLt4t : UData :=
  ⟨i1BULt4t.E, i1BULt4t.m, i1BULt4t.F, i1BULt4t.n0, i1BULt4t.N0, i1BULt4t.N⟩

theorem uLt4t_ok : uLt4t.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt4t.eval_eq, i1BULt4t.chk_const, i1BULt4t.nodes_ok⟩

/-- Unit `Lt5`. -/
def uLt5 : UData :=
  ⟨i1BULt5.E, i1BULt5.m, i1BULt5.F, i1BULt5.n0, i1BULt5.N0, i1BULt5.N⟩

theorem uLt5_ok : uLt5.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt5.eval_eq, i1BULt5.chk_const, i1BULt5.nodes_ok⟩

/-- Unit `Lt5z`. -/
def uLt5z : UData :=
  ⟨i1BULt5z.E, i1BULt5z.m, i1BULt5z.F, i1BULt5z.n0, i1BULt5z.N0, i1BULt5z.N⟩

theorem uLt5z_ok : uLt5z.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt5z.eval_eq, i1BULt5z.chk_const, i1BULt5z.nodes_ok⟩

/-- Unit `Lt5t`. -/
def uLt5t : UData :=
  ⟨i1BULt5t.E, i1BULt5t.m, i1BULt5t.F, i1BULt5t.n0, i1BULt5t.N0, i1BULt5t.N⟩

theorem uLt5t_ok : uLt5t.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 :=
  ⟨fun _ _ => i1BULt5t.eval_eq, i1BULt5t.chk_const, i1BULt5t.nodes_ok⟩

/-- The prefactor of identity 1. -/
noncomputable def preLt1 (s g : ℝ) : ℝ :=
  -g ^ 2 * (g + 1) ^ 4 / (2 * (2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1) ^ 2)

/-- The prefactor of identity 2. -/
noncomputable def preLt2 (s g : ℝ) : ℝ :=
  g ^ 2 * (g + 1) ^ 2 /
    (2 * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1))

/-- The prefactor of identity 3. -/
noncomputable def preLt3 (s g : ℝ) : ℝ :=
  -g ^ 4 * (g + 1) ^ 4 /
    (2 * (2 * g + 1) ^ 2 * (g ^ 2 * s + g ^ 2 + 2 * g + 1) ^ 2) / 3

/-- The prefactor of identity 4. -/
noncomputable def preLt4 (s g : ℝ) : ℝ :=
  g ^ 2 * (g + 1) ^ 4 /
    (2 * (2 * g + 1) * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1)) / 3

/-- The prefactor of identity 5. -/
noncomputable def preLt5 (s g : ℝ) : ℝ :=
  -(g + 1) ^ 4 * (2 * g ^ 2 * s + 2 * g + 1) /
    (2 * s * (2 * g + 1) * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1))

/-- The units with their prefactors; the numbers are those of `i1WB2Const`. -/
noncomputable def unitsLt : UList :=
  [(preLt1, [(0, uLt1), (1, uLt1z)]),
    (preLt2, [(0, uLt2), (1, uLt2z)]),
    (preLt3, [(0, uLt3), (1, uLt3z), (2, uLt3t)]),
    (preLt4, [(0, uLt4), (1, uLt4z), (2, uLt4t)]),
    (preLt5, [(0, uLt5), (1, uLt5z), (2, uLt5t)])]

/-- **The checks of all units.** -/
theorem unitsLt_ok : ∀ u ∈ unitsLt, ∀ e ∈ u.2, e.2.Ok i1BUSlt.tab i1BUSlt.b1 i1BUGlt.b1 := by
  simp only [unitsLt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨uLt1_ok, uLt1z_ok⟩,
    ⟨uLt2_ok, uLt2z_ok⟩,
    ⟨uLt3_ok, uLt3z_ok, uLt3t_ok⟩,
    ⟨uLt4_ok, uLt4z_ok, uLt4t_ok⟩,
    ⟨uLt5_ok, uLt5z_ok, uLt5t_ok⟩⟩

/-- The numbers of the kernels in `s` of the letters of `WB1`. -/
def kerLt (a : ℕ) : ℕ := [1, 4, 3, 2, 5, 10, 9, 8].getD a 11

/-- The numbers of the kernels in `s` of the letters of `WB2`. -/
def kerSLt (a : ℕ) : ℕ := [1, 3, 2, 4, 5, 8, 9, 10].getD a 11

/-- The numbers of the kernels in `g` of the letters of `WB2`. -/
def kerGLt (a : ℕ) : ℕ := [1, 3].getD a 2

/-- The kernels in `s` belong to the letters of `WB1`. -/
def KerSLt (K : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ g > 0, ∀ a t, K g (kerLt a).pred t = (t + i1BSLt g a)⁻¹

/-- The kernels in `g` belong to the letters of `WB2`. -/
def KerGLt (L : ℕ → ℝ → ℝ) : Prop := ∀ a t, L (kerGLt a).pred t = (t + i1WB2GLt a)⁻¹

/-- **The link**, with the letters `c` of the first step. -/
def LinkLt (c : ℕ → ℝ → ℝ → ℝ) : Prop := ∀ s > 0, ∀ g > 0, ∀ (Λ : ℕ → ℝ) (Y : List ℕ → ℝ),
  (∀ n, Λ n = c n s g) → (∀ w : List ℕ, Y (w.map kerLt) = mword (w.map (i1BSLt g)) s) →
    valLt s g = inVal i1BUSlt.b1 unitsLt Λ Y s g

/-- **The constants.** -/
def ConstLt : Prop := ∀ s > 0, ∀ g > 0, ∀ K L : ℕ → ℝ → ℝ,
  (∀ a t, K (kerSLt a).pred t = (t + i1WB2SLt g a)⁻¹) →
  (∀ a t, L (kerGLt a).pred t = (t + i1WB2GLt a)⁻¹) →
    outVal unitsLt (atomV i1Lam i1BUGlt.atoms) (kWord K s) (kWord L g) s g = i1WB2Lt s g

variable {c : ℕ → ℝ → ℝ → ℝ} {d : ℕ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ} {L : ℕ → ℝ → ℝ}

theorem kerLt_zero {g : ℝ} (hg : 0 < g) (a : ℕ) : (kerLt a).pred = 0 ↔ i1BSLt g a = 0 := by
  match a with
  | 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    refine iff_of_false (by decide) (ne_of_gt ?_)
    simp only [i1BSLt]
    positivity
  | n + 8 =>
    refine iff_of_false (by simp [kerLt]) (ne_of_gt ?_)
    simp only [i1BSLt]
    positivity

/-- The letters of `WB2` in `s` are letters of `WB1` with the same kernels. -/
theorem KerSLt.wb2 (h : KerSLt K) {g : ℝ} (hg : 0 < g) (a : ℕ) (t : ℝ) :
    K g (kerSLt a).pred t = (t + i1WB2SLt g a)⁻¹ := by
  match a with
  | 0 => exact h g hg 0 t
  | 1 => exact h g hg 2 t
  | 2 => exact h g hg 3 t
  | 3 => exact h g hg 1 t
  | 4 => exact h g hg 4 t
  | 5 => exact h g hg 7 t
  | 6 => exact h g hg 6 t
  | 7 => exact h g hg 5 t
  | n + 8 => exact h g hg 8 t

/-- **The value of the `u` step, chart `lt`**, from the link, the constants, the families of letters
and analyticity. -/
theorem valueLt_of (hlink : LinkLt c) (hconst : ConstLt)
    (Φ : Fams i1BUSlt.tab i1BUGlt.tab (1) 1 i1Lam c d K L) (hK : KerSLt K) (hL : KerGLt L)
    (hR : AnSep fun s g => inVal i1BUSlt.b1 unitsLt (fun n => c n s g) (kWord (K g) s) s g)
    (hB : AnSep i1WB2Lt) : ValueLt := by
  refine value_of (a := 1) (b := 1) (by norm_num) one_pos (fun s hs g hg => ?_)
    (fun s hs g hg => ?_) hR hB
  · exact hlink s hs g hg _ _ (fun _ => rfl)
      (WB2Conv.words_of_kernels (kerLt_zero hg) (hK g hg) s)
  · rw [inVal_eq unitsLt_ok i1BUSlt.tab_ok i1BUSlt.letters i1BUGlt.tab_ok
      i1BUGlt.good i1BUGlt.rows i1BUGlt.letters Φ hs hg]
    exact hconst s hs.1 g hg.1 _ _ (hK.wb2 hg.1) hL

end QED.ThreeLoopE.H8

end
