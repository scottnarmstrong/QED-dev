/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLimDiag
public import QED.ChainProof.SetEThreeConst
public import QED.ChainProof.SetECtProjSum
import QED.ChainProof.SetDWardParamPower

/-!
# The contour value of the three-loop diagrams

`contourValue_seDiag`: for each of the fifty diagrams `seDiag f j`, the projection of the
`ε → 0⁺` limit near the rest pair is the contour value of the projected integrand, for all energies
`β` with `ShiftThree`. The photon momenta are the loop momenta, so that there is no change of
variables. The power counting (`powerCount_seDiag`) follows from the allocation of the exponents
that `tendsto_seDiag` uses.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration
open QED.ChainProof.SetALinkV QED.ChainProof.SetDWard QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.ChainProof.SetEEnum QED.ChainProof.SetEFixed
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.TwoLoop.JointIntegralInvariance

namespace QED.ChainProof.SetEThree

/-- The external momenta run along the electron line. -/
theorem route_seDiag (f : Fin 10) (j : Fin 5) :
    Route (openThree f j) (extThree f j) fun i => decide (j.val < i.val) :=
  ⟨ext_openThree f j, fun _ => rfl⟩

/-- An electron slot meets at least one photon, each with the coefficient `-1`. -/
theorem row_electron : ∀ f j i, (∀ s, rowThree f j (.inl ((openThree f j).line i)) s = 0 ∨
    rowThree f j (.inl ((openThree f j).line i)) s = -1) ∧
      ∃ s, rowThree f j (.inl ((openThree f j).line i)) s = -1 := by decide +kernel

theorem limRow_electron (f : Fin 10) (j : Fin 5) (i : Fin 6) :
    limRow f j (limCls (i.castLE (by decide))) = rowThree f j (.inl ((openThree f j).line i)) := by
  have hi := i.isLt
  funext s
  simp [row_openThree, limRow, limCls, hi, show i.val < 9 by omega]

theorem limRow_photon (f : Fin 10) (j : Fin 5) (c : Fin 3) (i : Fin 12)
    (hi : i.val = 6 + c.val ∨ i.val = 9 + c.val) :
    limRow f j (limCls i) = rowThree f j (.inr ((openThree f j).phot c)) := by
  have hc : (limCls i).val = 6 + c.val := by unfold limCls; split_ifs <;> dsimp only <;> omega
  funext s
  simp [row_openThree', limRow, hc, Fin.ext_iff, eq_comm]

/-- The twelve denominators as the lines of `projLines`. -/
def lineEquiv : Fin 6 ⊕ Fin 3 × Bool ≃ Fin 12 where
  toFun := Sum.elim (fun i => i.castLE (by decide)) fun c =>
    if c.2 then ⟨9 + c.1, by omega⟩ else ⟨6 + c.1, by omega⟩
  invFun i := if h : i.val < 6 then .inl ⟨i, h⟩ else if h' : i.val < 9 then
    .inr (⟨i - 6, by omega⟩, false) else .inr (⟨i - 9, by omega⟩, true)
  left_inv := by decide
  right_inv := by decide

/-- **The power counting on the contour**, from the allocation of the exponents. -/
theorem powerCount_seDiag (Q : Params) (f : Fin 10) (j : Fin 5) {k : ℕ} (b : Fin k → Fin 3 → ℤ)
    (cls : Fin 12 → Fin k) (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨
      limRow f j (limCls i) = -b (cls i))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13) :
    (projLines (openThree f j) Q (rowThree f j) fun i => decide (j.val < i.val)).PowerCount
      (projDeg (gauges 7) (openThree f j)) := by
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin 3 → E),
      (projLines (openThree f j) Q (rowThree f j) fun i => decide (j.val < i.val)).maj
        (projDeg (gauges 7) (openThree f j)) ℓ = majF b (mergeE cls fun i => 2 - limDeg i) ℓ := by
    intro E _ _ ℓ
    rw [← majF_merge (fun i => limRow f j (limCls i)) _ b cls hr, majF, ← lineEquiv.prod_comp]
    refine Finset.prod_congr rfl fun x _ => ?_
    rcases x with i | ⟨c, _ | _⟩
    · have h : 0 < 1 + ‖rowv (rowThree f j (.inl ((openThree f j).line i))) ℓ‖ := by positivity
      simp [lineEquiv, limRow_electron, projLines, projDeg, limDeg, nu, linF, rowv, i.isLt] at h ⊢
      field_simp
    · simp [lineEquiv, limRow_photon f j c ⟨6 + c, by omega⟩ (.inl rfl), projLines, projDeg, limDeg,
        nu, linF, rowv]
    · simp [lineEquiv, limRow_photon f j c ⟨9 + c, by omega⟩ (.inr rfl), projLines, projDeg, limDeg,
        nu, linF, rowv, show ¬ 9 + c.val < 6 by omega]
  constructor
  · rw [funext (key ℝ)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_real]
    exact_mod_cast hT
  · rw [funext (key (Fin 4 → ℝ))]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_pi, abs_pow, show |(T.det : ℝ)| = 1 by exact_mod_cast hT, one_pow]

/-- **The contour with energies `m β` meets no pole**, for all fifty diagrams. -/
theorem gap_seDiag {Q : Params} (hm : 0 < Q.m) (hΛ : Q.mγ ≤ Q.Λ) {β : Fin 3 → ℝ}
    (hβ : ShiftThree (Q.mγ / Q.m) β) (f : Fin 10) (j : Fin 5) :
    (projLines (openThree f j) Q (rowThree f j) fun i => decide (j.val < i.val)).Gap
      fun s => Q.m * β s := by
  obtain ⟨h1, h2⟩ := hβ
  rintro (i | ⟨c, d⟩)
  · set g := rowThree f j (.inl ((openThree f j).line i))
    obtain ⟨h3, s₀, h4⟩ := row_electron f j i
    have h5 : ∀ s, 0 ≤ -(g s : ℝ) * β s ∧ -(g s : ℝ) * β s ≤ β s := fun s => by
      have := (h1 s).1.le
      rcases h3 s with h | h <;> simp [g, h, this]
    have h6 : 0 < ∑ s, -(g s : ℝ) * β s := Finset.sum_pos' (fun s _ => (h5 s).1)
      ⟨s₀, Finset.mem_univ _, by simpa [g, h4] using (h1 s₀).1⟩
    have h7 := (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => (h5 s).2).trans_lt h2
    have h8 : (projLines (openThree f j) Q (rowThree f j) fun i => decide (j.val < i.val)).off
        (fun s => Q.m * β s) (.inl i) = Q.m * (1 - ∑ s, -(g s : ℝ) * β s) := by
      simp only [ProjLines.off, projLines, Sum.elim_inl, restMomentum_eq, g, Fin.sum_univ_three]
      simp [restU]
      ring
    rw [h8, mul_pow]
    exact mul_lt_of_lt_one_right (pow_pos hm 2) (by nlinarith)
  · have h3 : Q.m * β c < Q.mγ := by
      have := (lt_div_iff₀ hm).1 (h1 c).2
      linarith
    have h4 := mul_pos hm (h1 c).1
    have h5 : (projLines (openThree f j) Q (rowThree f j) fun i => decide (j.val < i.val)).off
        (fun s => Q.m * β s) (.inr (c, d)) = Q.m * β c := by
      simp [ProjLines.off, projLines, row_openThree']
    rw [h5]
    cases d <;> simp only [projLines, Sum.elim_inr, Bool.false_eq_true, ite_true, ite_false] <;>
      nlinarith

/-- **The contour value of `seDiag f j`**, a summand of `projThree`. -/
theorem contourValue_seDiag (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hm : 0 < Φ.mass Φ.openLine)
    (hΛ : P.mγ ≤ P.Λ) (f : Fin 10) (j : Fin 5) {k : ℕ} (b : Fin k → Fin 3 → ℤ)
    (cls : Fin 12 → Fin k)
    (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨ limRow f j (limCls i) = -b (cls i))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13)
    {β : Fin 3 → ℝ} (hβ : ShiftThree (P.mγ / Φ.mass Φ.openLine) β)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ᶠ x in 𝓝 (restMomentum (Φ.mass Φ.openLine), restMomentum (Φ.mass Φ.openLine)),
      EntryLim (valE P Φ D (seDiag f j) 0) x.1 x.2 (A x.1 x.2)) :
    ContourValue (L := 3) β (fun ℓ => linkProj (Φ.mass Φ.openLine) (linkIntegrand
        { ctParamsLevel P Φ D 0 with ε := 0 } (seDiag f j) (rowThree f j) (extThree f j)
          fun s => Φ.mass Φ.openLine • ℓ s))
      (((Φ.mass Φ.openLine : ℂ) ^ (4 * 3))⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  have h1 : ∀ ℓ : Fin 3 → Fin 4 → ℝ, matrixAct (Fin 4 → ℝ) 1 ℓ = ℓ := fun ℓ => by
    funext s
    simp [matrixAct_apply, Matrix.one_apply]
  refine contourValue_graph (Q := ctParamsLevel P Φ D 0) (N := 1) (route_seDiag f j) hm
    (powerCount_seDiag _ f j b cls hr hCrit) (by simp) (fun s => (hβ.1 s).1.ne') ?_
    (fun ε _ p' p μ s t => value_seDiag { P with ε := ε } Φ D f j 0 p' p μ s t) hA
    fun ℓ _ _ => by simp only [h1]; rfl
  convert gap_seDiag (Q := ctParamsLevel P Φ D 0) hm hΛ hβ f j using 3 with s
  simp [Matrix.one_apply]

end QED.ChainProof.SetEThree

end
