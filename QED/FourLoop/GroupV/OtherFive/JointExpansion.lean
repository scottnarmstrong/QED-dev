/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointSelection
public import QED.FourLoop.Ends.LabelExt
public import QED.FourLoop.Ends.ShellRate
public import QED.FourLoop.Ends.Laplace
import QED.FourLoop.GroupV.EndBounds

/-!
# From numerator expansions to the path and shell limits

An expansion is in the packed conventions of the host. Its right side
can use a sector with a replaced numerator. Division by the factor of
the numerator is done once, on passing to the path function.
-/

open Filter Topology QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.Ends (IsLim theta)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The identity proved by the host expansion of an unscaled numerator. -/
def Expansion (S : QED.Algebra.RowCert.Side) (P : Prob) (K κ : ℕ) : Prop :=
  ∀ d z : ℝ, Irr d → 0 < d → z ≤ 1 → Path.sideVal S d z = P.packVal K d z κ

/-- A single plain label needs no change of sector. -/
theorem expansion_singleton (κ : ℕ) :
    Expansion [(κ, [(0, 0, 1)])] prob 14 κ := by
  intro d z _ _ _
  simp [Path.sideVal, Path.pv, QED.Algebra.RowCert.Poly.eval]

/-- Euler derivatives agree on the open positive axis. -/
theorem theta_congr {F G : ℝ → ℝ} (h : Set.EqOn F G (Set.Ioi 0)) (k : ℕ) :
    Set.EqOn (theta^[k] F) (theta^[k] G) (Set.Ioi 0) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro t ht
    have hm : ∀ᶠ u in 𝓝 t, u ∈ Set.Ioi (0 : ℝ) := Ioi_mem_nhds ht
    have eq : theta^[k] F =ᶠ[𝓝 t] theta^[k] G :=
      hm.mono fun _ hx => ih hx
    simp only [theta, eq.deriv_eq]

namespace Expansion

variable {S : QED.Algebra.RowCert.Side} {P : Prob} {K κ : ℕ} {F : ℝ → ℝ}

/-- A joint limit gives the host expression at a fixed external square. -/
theorem tendsto (x : Expansion S P K κ) {t : ℝ} (ht : 0 ≤ t)
    (hF : IsLim P K κ F t) :
    Tendsto (fun d => Path.sideVal S d (1 - t)) toFour (𝓝 (F t : ℂ)) := by
  refine (Ends.tendsto_of_joint (f := fun d z => P.packVal K d z κ)
    (sub_le_self 1 ht) hF).congr' ?_
  filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d hd hd'
  exact (x d _ hd hd' (sub_le_self 1 ht)).symm

/-- Holomorphic extension follows from the label limits and the sector test. -/
theorem regular (x : Expansion S P K κ) {k : ℕ}
    (below : P.Below k fun z => z < 1) (hK : (P.sec k).K = K) (hk : κ / 16 ^ K = k)
    (digits : ∀ a < K, (P.sec k).N ≤ a → dgt κ a ≤ 6)
    (hF : ∀ t : ℝ, 0 < t → IsLim P K κ F t) : Regular S := by
  intro z₀ hz
  have h := Ends.ext_of_limit below hK hk digits toFour_nhds toFour_irr_real (gt_mem_nhds hz)
  refine (h ?_).congr ?_
  · filter_upwards [gt_mem_nhds hz] with z h1
    have h2 := hF (1 - z) (sub_pos.2 h1)
    rw [IsLim, sub_sub_cancel] at h2
    exact ⟨_, Ends.tendsto_of_joint (f := fun d z => P.packVal K d z κ) h1.le h2⟩
  · filter_upwards [tendsto_fst.eventually
      (toFour_irr_real.and (Relations.TermLimit.eventually_pos toFour_nhds)),
      tendsto_snd.eventually (gt_mem_nhds hz)] with u hu hv
    exact (x _ _ hu.1 hu.2 hv.le).symm

variable {n : ℕ} {D : Family n} {i : Fin n}

/-- On the shell this is precisely the limit required by the joint readout. -/
theorem onShell (x : Expansion (D.side i) P K κ) (hF : IsLim P K κ F 0) :
    D.OnShell i := by
  have h := x.tendsto le_rfl hF
  rw [sub_zero] at h
  exact D.onShell_of_integral (.of_forall fun _ => rfl) h

/-- A raw integral supplies the normalized path value at any point where it converges. -/
theorem value_eq (x : Expansion (D.side i) P K κ) {t : ℝ} (ht : 0 ≤ t)
    (hF : IsLim P K κ F t) : D.value t i = (D.den i : ℝ)⁻¹ * F t := by
  rw [inv_mul_eq_div]
  apply Tendsto.limUnder_eq
  have h := (Complex.continuous_re.tendsto _).comp (x.tendsto ht hF)
  exact h.div_const (D.den i : ℝ)

/-- The same normalization applies to all the Euler derivatives. -/
theorem theta_eq (x : Expansion (D.side i) P K κ)
    (hF : ∀ t : ℝ, 0 < t → IsLim P K κ F t) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    theta^[k] (fun t => D.value t i) t = (D.den i : ℝ)⁻¹ * theta^[k] F t := by
  have h : Set.EqOn (fun t => D.value t i) (fun t => (D.den i : ℝ)⁻¹ * F t) (Set.Ioi 0) :=
    fun t ht => x.value_eq (le_of_lt ht) (hF t ht)
  rw [theta_congr h k ht, theta_const_mul]

end Expansion

end QED.FourLoop.GroupV.OtherFive
