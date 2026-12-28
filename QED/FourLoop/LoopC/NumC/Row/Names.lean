/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.Total
public import QED.FourLoop.LoopC.NumC.Row.Checks
public import QED.FourLoop.LoopC.NumC.Row.Start0
public import QED.FourLoop.LoopC.NumC.Row.Start1

/-!
# The row and its conditions
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-! ### The row: all conditions -/

section

open QED.FourLoop.LoopB.Passage Matrix

/-- The row. -/
def W : RowData (Ord fun _ : Fin N => 0) := stored.row N

/-- The singular points. -/
def bad : Finset ℝ := Stored.badSet badList

theorem W_start : W.p 0 = 1 := Stored.start pts_ok
theorem W_mono : ∀ k < W.K, W.p k < W.p (k + 1) := Stored.mono pts_ok
theorem W_bad : ∀ k ≤ W.K, ∀ x ∈ W.leg k, x ∉ bad :=
  fun k hk x hx => Stored.not_bad pts_ok k hk x hx

theorem eqLead_ne (i : Fin N) (x : ℝ) (h : 0 < x) (hb : x ∉ bad) :
    evp (eqLead stored.sys i) x ≠ 0 :=
  leadTests_sound lead_ok i x h hb

theorem W_reg : ∀ k ≤ W.K, ∀ x ∈ W.leg k, ∀ i : Fin N, evp (eqLead stored.sys i) x ≠ 0 := by
  intro k hk x hx i
  have h0 : (1 : ℝ) ≤ W.p k := by
    change (1 : ℝ) ≤ ((stored.x k : ℚ) : ℝ)
    exact_mod_cast Stored.one_le_x pts_ok k hk
  have h1 : W.p k < x := by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx]
  exact eqLead_ne i x (one_pos.trans_le (h0.trans h1.le)) (W_bad k hk x hx)

theorem incr_sys : incrs stored.sys = true := by
  have h := incr_ok
  rwa [withCols_eq] at h

theorem lead_mat {k : ℕ} (hk : k ≤ W.K) {x : ℝ} (hx : x ∈ W.leg k) :
    leadMat stored.sys (fun _ : Fin N => 0) x * mat (eqE stored.sys) (eqM stored.sys) x =
      coeffMat stored.sys (fun _ => 0) x := by
  exact leadMat_mul_eq incr_sys (W_reg k hk x hx)

theorem W_deriv : ∀ k ≤ W.K, ∀ x ∈ W.leg k, HasDerivAt (W.lam k) (W.lam' k x) x := by
  intro k hk x hx
  match k, hk with
  | 0, _ => exact Stored.deriv (D := stored) (k := 0) (by decide) res0 leg0_ok hx
  | 1, _ => exact Stored.deriv (D := stored) (k := 1) (by decide) res1 leg1_ok hx
  | 2, _ => exact Stored.deriv (D := stored) (k := 2) (by decide) res2 leg2_ok hx
  | 3, _ => exact Stored.deriv (D := stored) (k := 3) (by decide) res3 leg3_ok hx
  | 4, _ => exact Stored.deriv (D := stored) (k := 4) (by decide) res4 leg4_ok hx
  | 5, _ => exact Stored.deriv_far (D := stored) res5 (Stored.one_le_x pts_ok _ le_rfl) hx
  | n + 6, h => exact absurd h (by change ¬ n + 6 ≤ 5; omega)

theorem W_residual : ∀ k < W.K, ∀ x ∈ W.leg k, ∀ i,
    |(W.lam' k x + W.lam k x ᵥ* mat (eqE stored.sys) (eqM stored.sys) x) i| ≤ W.ε k i := by
  intro k hk x hx
  have hX := lead_mat hk.le hx
  match k, hk with
  | 0, _ => exact Stored.residual (D := stored) (k := 0) (by decide) res0 leg0_ok hx hX
  | 1, _ => exact Stored.residual (D := stored) (k := 1) (by decide) res1 leg1_ok hx hX
  | 2, _ => exact Stored.residual (D := stored) (k := 2) (by decide) res2 leg2_ok hx hX
  | 3, _ => exact Stored.residual (D := stored) (k := 3) (by decide) res3 leg3_ok hx hX
  | 4, _ => exact Stored.residual (D := stored) (k := 4) (by decide) res4 leg4_ok hx hX
  | n + 5, h => exact absurd h (by change ¬ n + 5 < 5; omega)

theorem W_far : ∀ x ∈ W.leg W.K, ∀ i, |(W.lam' W.K x + W.lam W.K x ᵥ*
    mat (eqE stored.sys) (eqM stored.sys) x) i| ≤ W.ε W.K i / x ^ W.a i / x ^ 2 := fun _ hx =>
  Stored.residual_far (D := stored) res5 (Stored.one_le_x pts_ok _ le_rfl) far_ok hx
    (lead_mat le_rfl hx)

theorem testEnd : Packed.SingTest End.full N stored.sys (Packed.rows 435 8 rowsOfEnd) := by
  have h := End.test
  rw [show End.sys = stored.sys from congrArg (cols 1) colsEnd] at h
  exact h

/-- **The first point.** -/
theorem W_end {t₀ : Ord (fun _ : Fin N => 0) → ℝ} {Φ : (Ord (fun _ : Fin N => 0) → ℝ) → Prop}
    (ht : ∀ s, t₀ s = tgtQ s.1) (hΦ : ∀ y, Φ y → ∀ r < relList.length,
      (fun s : Ord (fun _ : Fin N => 0) => (relQ r s.1 : ℝ)) ⬝ᵥ y = 0) :
    W.EndOk (eqE stored.sys) (eqM stored.sys) t₀ Φ :=
  Stored.end_sing (D := stored) (R := 3) incr_sys eqLead_ne testEnd rfl sum_ok W_mono (by decide)
    ht hΦ rfl rfl rfl (by decide +kernel) res0 rfl rfl
    (by have h := headEnd; rwa [headCode_eq] at h) rel_ok end_err

theorem testSing02 : Packed.SingTest Sing02.full N stored.sys (Packed.rows 426 5 rowsOfSing02) := by
  have h := Sing02.test
  rw [show Sing02.sys = stored.sys from congrArg (cols 1) colsSing02] at h
  exact h

theorem joint2 : W.JointOk (eqE stored.sys) (eqM stored.sys) 2 :=
  Stored.joint_sing (D := stored) (R := 18) (R' := 15) incr_sys eqLead_ne testSing02 rfl sum_ok
    W_mono (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) res2 res3 rfl rfl
    (by have h := headSing02L; rwa [headCode_eq] at h)
    (by have h := headSing02R; rwa [headCode_eq] at h) sing2_err

theorem joint0 : W.JointOk (eqE stored.sys) (eqM stored.sys) 0 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint0_test joint0_err

theorem joint1 : W.JointOk (eqE stored.sys) (eqM stored.sys) 1 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint1_test joint1_err

theorem joint3 : W.JointOk (eqE stored.sys) (eqM stored.sys) 3 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint3_test joint3_err

theorem joint4 : W.JointOk (eqE stored.sys) (eqM stored.sys) 4 :=
  Stored.joint_far (D := stored) rfl joint4_test joint4_err

/-- **The joints.** -/
theorem W_joint : ∀ k < W.K, W.JointOk (eqE stored.sys) (eqM stored.sys) k := by
  intro k hk
  match k, hk with
  | 0, _ => exact joint0
  | 1, _ => exact joint1
  | 2, _ => exact joint2
  | 3, _ => exact joint3
  | 4, _ => exact joint4
  | n + 5, h => exact absurd h (by change ¬ n + 5 < 5; omega)

/-- **The sum of the errors.** -/
theorem W_total : W.total ≤ (radius : ℚ) :=
  Stored.total_le total_ok

/-- **The number and its rounded value.** -/
theorem decimal_near : radius + |value - decimal| ≤ 1 / 10 ^ 50 :=
  (of_decide_eq_true decimal_ok).trans (by norm_num)

/-- **The last leg at infinity.** -/
theorem lastLeg_ok : StartOk legFar stored.sys (fun _ : Fin N => 0) (Stored.decOf decay) 0 3 :=
  Stored.startOk (D := stored) res5 sum_ok (by
    change ∀ B ∈ legFar, _
    simpa [legFar] using ⟨start0, start1⟩)

theorem lastLeg_eq (x : ℝ) : W.lam W.K x = farRow (legFar.map Prod.fst) stored.sys (fun _ => 0) x :=
  congrFun Stored.lam_far x

theorem value_eq : value = startVal legFar 0 3 * (1 / 16) := of_decide_eq_true value_ok

/-- **The weight of the start function** gives the number. -/
theorem weight_start (E : Type) :
    Filter.Tendsto (fun x => weights E (W.lam W.K) x (.inl ⟨0, by decide⟩) *
    (((1 / 16 : ℚ) : ℝ) / x ^ 3)) Filter.atTop (nhds (value : ℝ)) := by
  rw [value_eq, Rat.cast_mul]
  exact tendsto_weights_start lastLeg_ok (.of_forall lastLeg_eq) rfl _

/-- **The other weights** grow less than the functions decay. -/
theorem weight_growth {E : Type} (θ : E → ℝ) (t : Fin N ⊕ E)
    (ht : t ≠ .inl ⟨0, by decide⟩) :
    Sum.elim (fun i : Fin N => growth (Stored.decOf decay i 0)) (fun k => θ k - 1) t <
        Sum.elim (fun i : Fin N =>
          ((Stored.decOf decay i 0).1 / (Stored.decOf decay i 0).2 : ℝ)) θ t ∧
      ∃ C : ℝ, ∀ᶠ x in Filter.atTop, |weights E (W.lam W.K) x t| ≤
        C * x ^ Sum.elim (fun i : Fin N => growth (Stored.decOf decay i 0)) (fun k => θ k - 1) t :=
  exists_weights_le (E := E) lastLeg_ok (.of_forall lastLeg_eq)
    (by decide +kernel : ∀ i : Fin N, (i : ℕ) ≠ 0 → 0 < (Stored.decOf decay i 0).2)
    (i₀ := ⟨0, by decide⟩) rfl θ t ht

end

/-! ### The row in the names of the assembly -/

section

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage Matrix

/-- The equation of the function `i` is `e i F i' = ∑ j, m i j F j`. -/
def eqLead (i : Fin N) : List ℤ := Leg.eqLead stored.sys i
/-- The coefficients of the equations. -/
def eqCoef (i j : Fin N) : List ℤ := Leg.eqCoef stored.sys i j
/-- The row of the target: numerators. -/
def tgtNum (i : Fin N) : List ℤ := (tgt.getD i ([], [])).1
/-- The row of the target: denominators. -/
def tgtDen (i : Fin N) : List ℤ := (tgt.getD i ([], [])).2
/-- The rows of the relations: numerators. -/
def relNum (j : Fin 0) (i : Fin N) : List ℤ := ((relList.getD j []).getD i ([], [])).1
/-- The rows of the relations: denominators. -/
def relDen (j : Fin 0) (i : Fin N) : List ℤ := ((relList.getD j []).getD i ([], [])).2

theorem lead_ne : ∀ i, ∀ x : ℝ, 0 < x → x ∉ bad → evp (eqLead i) x ≠ 0 := eqLead_ne

theorem tgtDen_ne (i : Fin N) : evp (tgtDen i) 1 ≠ 0 := by
  rw [evp_one]
  exact_mod_cast (by decide +kernel : ∀ i : Fin N, (tgtDen i).sum ≠ 0) i

theorem relDen_ne (j : Fin 0) (i : Fin N) : evp (relDen j i) 1 ≠ 0 := by
  rw [evp_one]
  exact_mod_cast (by decide +kernel : ∀ j : Fin 0, ∀ i : Fin N, (relDen j i).sum ≠ 0) j i

/-- **The first point**, for the target and the relations as they come from the certificates. -/
theorem end_ok {f : ℝ} (hf : f = (tgtFactor : ℝ)) (C : Fin 0 → Cert N) :
    W.EndOk (fun s => evp (eqLead s.1)) (fun s t => evp (eqCoef s.1 t.1))
      (ordRow (fun _ => 0) (fun (l : ℕ) (i : Fin N) => QED.FourLoop.Passage.conv
        (fun l => evp ([tgtNum i].getD l []) 1 / evp (tgtDen i) 1)
        (fun l => if l = 0 then f else 0) l) 0)
      (relCond (fun _ => 0) (List.ofFn fun j =>
        relAt (C j) [] fun i => evp (relNum j i) 1 / evp (relDen j i) 1)) := by
  refine W_end (fun s => ordRow_target hf s) fun y hy r hr => ?_
  have h := relCond_ofFn hy ⟨r, hr⟩
  rw [← h]
  exact congrArg (· ⬝ᵥ y) (funext fun s => cast_quotOne _)

end

end

end QED.FourLoop.LoopC.NumC.Row
