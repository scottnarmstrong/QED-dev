/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Functions
public import QED.FourLoop.LoopA.LabelCheck
import QED.FourLoop.LoopA.Tadpole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The 57 functions converge, and their behaviour at both ends

* `zeroTable`, `infTable`: certificates of convergence for the labels. All integrals converge at
  `T = 0`, if the power of the line with the constant `T` is smaller by an exponent `θ`;
* `tendsto_labVal`: **the labels have limits for `d → 4`**;
* `analyticOnNhd_fn`: **the functions are analytic** for `T > 0`;
* `decays_inf`, `decays_zero`, `decays_zero_deriv`: **the bounds `C T ^ (-θ)`** for large and for
  small `T`, with the exponents `infExp` and `zeroExp`;
* `fn_const`: the functions without the line of the mass do not depend on `T`.
-/

public section

open MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace QED.FourLoop.LoopA

/-! ### The checks for the two families -/

/-- **The check of a certificate for a label.** -/
@[expose] def certOk (κ : ℕ) (e : ConvCert × ℕ) : Bool :=
  Nat.blt (κ / 16 ^ 14) 2 && (linesOk 11 e.1.on && (convOk prob (κ / 16 ^ 14) e.1 &&
    labelOk prob 14 (κ / 16 ^ 14) κ e.1 e.2))

theorem sec_N (k : Fin 2) : (prob.sec k).N = 11 := by
  revert k
  decide

theorem sec_K (k : Fin 2) : (prob.sec k).K = 14 := by
  revert k
  decide

theorem sec_ab (k : Fin 2) (i : Fin (prob.sec k).N) :
    ((prob.sec k).var i).a = 0 ∨ ((prob.sec k).var i).b = 0 := by
  have h : ∀ k : Fin 2, ∀ i < 11, ((prob.sec k).var i).a = 0 ∨ ((prob.sec k).var i).b = 0 := by
    decide +kernel
  exact h k i (sec_N k ▸ i.2)

theorem toFour_le : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

theorem toFour_irr : ∀ᶠ d : ℝ in toFour, Irr d :=
  toFour_dims.mono fun d hd q h => hd.2.2 ⟨q, by exact_mod_cast h.symm⟩

/-- **What a certificate gives**: the label converges, and the limit is an integral over the
parameters of the lines. -/
theorem labVal_eq_of_certOk {κ : ℕ} {e : ConvCert × ℕ} (h : certOk κ e = true) :
    ∃ (k : Fin 2) (hl : linesOk (prob.sec k).N e.1.on = true), κ / 16 ^ 14 = k ∧
      convOk prob k e.1 = true ∧ labelOk prob 14 k κ e.1 e.2 = true ∧ ∀ T : ℝ, 0 < T →
        Tendsto (fun d => (lab d T κ).re) toFour (𝓝 (labVal T κ)) ∧
          labVal T κ = labInt prob k κ (lineEmb hl) T := by
  simp only [certOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, κ / 16 ^ 14 = k := ⟨⟨_, Nat.le_of_ble_eq_true h1⟩, rfl⟩
  rw [hk] at h3 h4
  have hl : linesOk (prob.sec k).N e.1.on = true := by rwa [sec_N]
  refine ⟨k, hl, hk, h3, h4, fun T hT => ?_⟩
  have h5 := tendsto_of_checks (Families.shell k) (sec_ab k) (sec_K k) hl h3 h4 toFour_le
    toFour_irr hT
  have h6 : labVal T κ = labInt prob k κ (lineEmb hl) T := h5.limUnder_eq
  exact ⟨by rw [h6]; exact h5, h6⟩

theorem tendsto_of_certOk {κ : ℕ} {e : ConvCert × ℕ} (h : certOk κ e = true) {T : ℝ}
    (hT : 0 < T) : Tendsto (fun d => (lab d T κ).re) toFour (𝓝 (labVal T κ)) := by
  obtain ⟨k, hl, -, -, -, h1⟩ := labVal_eq_of_certOk h
  exact (h1 T hT).1

/-- **The limit is a Laplace integral** with the exponent of the certificate. -/
theorem hasLaplace_of_certOk {κ : ℕ} {e : ConvCert × ℕ} (h : certOk κ e = true) :
    HasLaplace (fun T => labVal T κ) ((e.2 : ℝ) / e.1.den) := by
  obtain ⟨k, hl, -, h2, h3, h1⟩ := labVal_eq_of_certOk h
  obtain ⟨m, X, w, hX, h0, hw, h4⟩ := hasLaplace_of_checks (Families.shell k) (sec_ab k) hl h2 h3
  exact ⟨m, X, w, hX, h0, hw, fun T hT => ((h1 T hT).2).trans (h4 T hT)⟩

/-! ### The certificates -/

/-- **The certificates** of the first 56 labels, with the numerators of the exponents at
`T = 0`. -/
@[expose] def zeroTable : List (ConvCert × ℕ) := [
  (⟨[0, 1, 2, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 4, 12], [(1, 34576), (1, 34113),
  (1, 34098), (1, 34354), (1, 34660)], [(6, 34592), (1, 34593), (3, 34609), (4, 34625),
  (1, 34610)]⟩, 1),
  (⟨[1, 0, 2, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 4, 12], [(1, 34576), (1, 34593),
  (1, 34354), (1, 34115), (1, 34388)], [(3, 34592), (3, 34608), (4, 34593), (4, 34625),
  (1, 34610)]⟩, 1),
  (⟨[0, 1, 2, 3, 4, 5, 6, 8], 4, [3, 4, 4, 4, 4, 8, 4, 12], [(1, 29984), (1, 30240), (1, 29985),
  (2, 30289), (2, 30019)], [(6, 30240), (1, 30241), (3, 30257), (4, 30273), (1, 30258)]⟩, 1),
  (⟨[0, 1, 2, 3, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (2, 30240), (1, 30001),
  (1, 30017), (1, 30273), (2, 29746), (1, 30291)], [(2, 30240), (1, 30241), (2, 30257)]⟩, 1),
  (⟨[1, 0, 2, 3, 4, 6, 7, 8], 4, [3, 4, 4, 4, 4, 8, 4, 12], [(1, 29968), (1, 30272), (1, 30017),
  (2, 30002), (1, 30290), (1, 30291)], [(3, 30224), (3, 30240), (5, 30241), (4, 30275)]⟩, 1),
  (⟨[0, 1, 2, 3, 4, 5, 8], 4, [3, 4, 4, 4, 4, 12, 12], [(1, 25872), (1, 25920), (2, 25921),
  (3, 25906)], [(3, 25872), (3, 25920), (5, 25889), (3, 25906), (1, 25923)]⟩, 1),
  (⟨[0, 1, 2, 3, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 8, 12], [(2, 30240), (1, 29985), (2, 30273),
  (2, 30291)], [(2, 30240), (1, 30241), (2, 30257)]⟩, 1),
  (⟨[1, 2, 3, 4, 5, 6, 7, 8], 1, [1, 1, 1, 1, 1, 1, 1, 3], [(1, 29968), (1, 30240), (1, 29744),
  (2, 30289), (2, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 0),
  (⟨[0, 1, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(2, 30256), (1, 30288), (1, 29985),
  (1, 30241), (2, 30017), (2, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 1),
  (⟨[0, 1, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 8, 4, 4, 12], [(1, 30256), (1, 30272), (2, 30017),
  (2, 29746), (1, 30274)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 1),
  (⟨[0, 2, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(3, 30224), (1, 30017), (2, 29746),
  (2, 30002), (1, 30292)], [(1, 30224), (2, 30256), (2, 30241), (1, 30289)]⟩, 1),
  (⟨[0, 2, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 8, 4, 4, 12], [(1, 29712), (1, 30224), (1, 30017),
  (2, 29746), (2, 30292)], [(1, 30224), (2, 30256), (2, 30241), (1, 30289)]⟩, 1),
  (⟨[1, 2, 3, 5, 6, 7, 8], 1, [1, 1, 2, 1, 1, 1, 3], [(1, 25872), (1, 25376), (1, 25632),
  (1, 25888), (3, 25633), (2, 25906)], [(1, 25872), (1, 25888), (1, 25889)]⟩, 0),
  (⟨[1, 0, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (1, 30240), (1, 30000),
  (1, 29745), (2, 30289), (2, 29746), (1, 30274)], [(1, 30224), (2, 30240), (2, 30257),
  (1, 30289)]⟩, 1),
  (⟨[1, 0, 3, 4, 5, 6, 7, 8], 4, [7, 4, 4, 4, 4, 4, 4, 12], [(1, 29712), (1, 30240), (1, 30000),
  (1, 30289), (1, 29746)], [(5, 30224), (3, 30240), (2, 30256), (1, 30257)]⟩, 1),
  (⟨[0, 1, 4, 5, 6, 7, 8], 4, [3, 4, 8, 4, 4, 4, 12], [(1, 25872), (2, 25376), (2, 25377),
  (1, 25633), (3, 25922)], [(1, 25872), (1, 25888), (1, 25889)]⟩, 1),
  (⟨[0, 1, 3, 4, 5, 7, 8], 4, [3, 4, 4, 4, 8, 4, 12], [(3, 25920), (2, 25633), (2, 25649),
  (1, 25921), (2, 25650), (1, 25906)], [(1, 25872), (1, 25904), (1, 25889)]⟩, 1),
  (⟨[0, 2, 3, 4, 5, 6, 7, 8], 4, [5, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (2, 30224), (1, 30288),
  (3, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 3),
  (⟨[1, 0, 2, 3, 4, 5, 8], 4, [3, 4, 4, 4, 4, 12, 12], [(1, 25872), (1, 25920), (2, 25921),
  (3, 25906)], [(3, 25872), (3, 25920), (4, 25889), (1, 25921), (4, 25906)]⟩, 1),
  (⟨[1, 2, 3, 4, 5, 6, 8], 4, [3, 4, 4, 4, 8, 4, 12], [(1, 25888), (2, 25648), (1, 25920),
  (1, 25633), (3, 25921), (3, 25650)], [(2, 25872), (1, 25906)]⟩, 1),
  (⟨[1, 0, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 8, 4, 4, 4, 12], [(1, 30000), (1, 30257), (1, 30289),
  (2, 29746)], [(2, 30240), (3, 30257)]⟩, 1),
  (⟨[0, 2, 3, 4, 5, 6, 7, 8], 1, [1, 1, 1, 1, 1, 1, 1, 3], [(2, 29968), (2, 30224), (4, 29746),
  (1, 30290), (1, 30291), (1, 30292)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 0),
  (⟨[0, 1, 3, 4, 5, 6, 7, 8], 4, [5, 4, 4, 4, 4, 4, 4, 12], [(1, 29712), (2, 29968), (1, 30256),
  (2, 30288), (1, 30241), (3, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 3),
  (⟨[1, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 8, 4, 4, 12], [(2, 25360), (1, 25376), (1, 25889),
  (2, 25905), (3, 25650), (2, 25923)], [(1, 25872), (1, 25888)]⟩, 1),
  (⟨[0, 1, 2, 3, 5, 7, 8], 4, [3, 4, 4, 4, 8, 4, 12], [(3, 25920), (2, 25633), (2, 25649),
  (1, 25921), (2, 25650), (1, 25906)], [(2, 25872), (1, 25889), (2, 25906)]⟩, 1),
  (⟨[1, 2, 3, 5, 6, 7, 8], 1, [1, 1, 1, 2, 1, 1, 3], [(2, 25360), (1, 25648), (1, 25633),
  (1, 25649), (3, 25906), (1, 25923)], [(2, 25872), (1, 25888), (1, 25889)]⟩, 0),
  (⟨[0, 1, 4, 5, 6, 8], 4, [3, 4, 8, 8, 4, 12], [(1, 21264), (1, 21280), (1, 21536), (3, 21281),
  (3, 21554)], [(1, 21520), (1, 21536), (1, 21537)]⟩, 1),
  (⟨[0, 1, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 8, 4, 12], [(1, 25360), (1, 25616), (1, 25872),
  (3, 25632), (4, 25633), (7, 25923)], [(1, 25872), (1, 25889)]⟩, 1),
  (⟨[0, 1, 4, 5, 6, 8], 4, [7, 4, 8, 8, 4, 12], [(1, 21264), (1, 21280), (1, 21536), (1, 21281),
  (1, 21554)], [(4, 21520), (4, 21536), (1, 21537)]⟩, 1),
  (⟨[0, 1, 3, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 8, 12], [(3, 25920), (1, 25377), (2, 25889),
  (1, 25905), (1, 25906), (1, 25923)], [(2, 25872), (1, 25922)]⟩, 1),
  (⟨[0, 1, 3, 5, 7, 8], 4, [3, 4, 4, 8, 8, 12], [(3, 21552), (1, 21281), (1, 21537), (2, 21553),
  (2, 21554)], [(1, 21520), (1, 21552), (1, 21537)]⟩, 1),
  (⟨[0, 1, 3, 4, 5, 7, 8], 4, [3, 4, 8, 4, 8, 4, 12], [(1, 25920), (2, 25633), (1, 25650),
  (1, 25906)], [(2, 25904), (3, 25889)]⟩, 1),
  (⟨[0, 1, 4, 5, 7, 8], 4, [7, 4, 4, 8, 4, 12], [(2, 21264), (1, 21280), (1, 21536), (2, 21552),
  (1, 21281)], [(2, 21520), (1, 21536)]⟩, 1),
  (⟨[0, 1, 4, 5, 7, 8], 4, [7, 4, 4, 12, 4, 12], [(1, 21264), (1, 21280), (2, 21552), (1, 21281)],
  [(2, 21520), (1, 21536)]⟩, 1),
  (⟨[0, 3, 4, 5, 7, 8], 4, [3, 8, 8, 8, 4, 12], [(1, 21280), (2, 21281), (1, 21537), (1, 21553)],
  [(2, 21552), (3, 21537)]⟩, 1),
  (⟨[0, 3, 4, 6, 7, 8], 4, [3, 4, 8, 8, 4, 12], [(2, 21280), (1, 21536), (3, 21281), (1, 21553),
  (2, 21554)], [(2, 21536), (1, 21553)]⟩, 1),
  (⟨[0, 4, 5, 6, 7, 8], 4, [3, 12, 4, 8, 4, 12], [(1, 21008), (1, 21264), (2, 21281), (3, 21553)],
  [(1, 21520)]⟩, 1),
  (⟨[1, 2, 3, 4, 5, 6, 8], 1, [1, 1, 1, 1, 2, 1, 3], [(1, 25888), (3, 25648), (1, 25920),
  (2, 25633), (3, 25921), (2, 25650)], [(2, 25872), (1, 25906)]⟩, 0),
  (⟨[0, 1, 2, 3, 5, 6, 7, 8], 4, [5, 4, 4, 4, 4, 4, 4, 12], [(2, 29968), (1, 30240), (1, 30288),
  (1, 29745), (2, 29746)], [(2, 30224), (5, 30240), (1, 30241), (3, 30257)]⟩, 3),
  (⟨[1, 2, 3, 4, 5, 6, 8], 1, [1, 1, 2, 1, 2, 1, 3], [(1, 25888), (1, 25920), (2, 25633),
  (2, 25650)], [(3, 25872), (1, 25888), (1, 25889), (2, 25906)]⟩, 0),
  (⟨[0, 1, 4, 5, 8], 4, [7, 4, 8, 12, 12], [(1, 17168), (3, 17184), (1, 17185)], [(4, 17168),
  (4, 17184), (1, 17185)]⟩, 1),
  (⟨[0, 1, 2, 5, 7, 8], 4, [7, 4, 4, 8, 4, 12], [(2, 21264), (1, 21280), (1, 21536), (2, 21552),
  (1, 21281)], [(4, 21520), (4, 21536), (1, 21537)]⟩, 1),
  (⟨[0, 1, 3, 4, 5, 8], 4, [3, 4, 4, 8, 12, 12], [(2, 21552), (1, 21537), (2, 21553), (2, 21554)],
  [(2, 21520), (1, 21553), (2, 21554)]⟩, 1),
  (⟨[0, 3, 4, 5, 8], 4, [3, 8, 12, 12, 12], [(1, 17184), (2, 17185)], [(2, 17184), (3, 17185)]⟩, 1),
  (⟨[0, 1, 5, 6, 7, 8], 4, [7, 4, 4, 4, 8, 12], [(1, 21008), (1, 21520), (1, 21536), (3, 21552),
  (1, 21537)], [(1, 21520)]⟩, 1),
  (⟨[1, 3, 4, 5, 6, 7, 8], 1, [1, 1, 1, 2, 1, 1, 3], [(3, 25360), (2, 25376), (1, 25889),
  (1, 25905), (2, 25650), (3, 25923)], [(1, 25872), (1, 25888)]⟩, 0),
  (⟨[1, 3, 4, 5, 6, 8], 1, [1, 1, 2, 2, 2, 3], [(1, 21536), (1, 21552), (1, 21281), (1, 21537),
  (2, 21554)], [(1, 21520), (2, 21536), (1, 21537)]⟩, 0),
  (⟨[0, 3, 4, 5, 7, 8], 4, [5, 4, 8, 8, 4, 12], [(5, 21280), (1, 21537), (3, 21553)], [(1, 21536),
  (1, 21552), (1, 21537)]⟩, 3),
  (⟨[1, 4, 5, 6, 8], 1, [1, 3, 2, 2, 3], [(1, 16912), (1, 17168), (3, 17185)], [(1, 17168)]⟩, 0),
  (⟨[0, 4, 6, 7, 8], 4, [7, 8, 8, 4, 12], [(4, 16912), (1, 17168), (1, 17184), (1, 17185)],
  [(1, 17168)]⟩, 9),
  (⟨[0, 4, 6, 7, 8], 4, [3, 8, 8, 8, 12], [(1, 16912), (1, 17168), (1, 17184), (6, 17185)],
  [(1, 17168)]⟩, 1),
  (⟨[0, 1, 5, 7, 8], 4, [7, 4, 8, 8, 12], [(1, 16912), (1, 17168), (4, 17184), (1, 17185)],
  [(1, 17168)]⟩, 1),
  (⟨[0, 4, 6, 7, 8], 4, [7, 8, 8, 4, 12], [(4, 16912), (1, 17168), (1, 17184), (1, 17185)],
  [(1, 17168)]⟩, 1),
  (⟨[0, 4, 6, 7, 8], 4, [7, 8, 8, 4, 12], [(4, 16912), (1, 17168), (1, 17184), (1, 17185)],
  [(1, 17168)]⟩, 5),
  (⟨[1, 4, 5, 6, 8], 1, [1, 2, 2, 2, 3], [(1, 16912), (1, 17168), (1, 17184), (4, 17185)],
  [(1, 17168)]⟩, 0),
  (⟨[0, 4, 5, 6, 8], 4, [7, 12, 8, 4, 12], [(3, 16912), (1, 17168), (1, 17185)], [(1, 17168)]⟩, 1)]

/-- The certificate of a function. -/
@[expose] def zeroCert (i : ℕ) : ConvCert × ℕ := zeroTable.getD i (⟨[], 0, [], [], []⟩, 0)

/-- The certificates of the functions with a larger exponent at infinity. -/
def infTable : List (ℕ × ConvCert × ℕ) := [
  (14, ⟨[1, 0, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (1, 30240), (1, 30000),
  (1, 29745), (2, 30289), (2, 29746), (1, 30274)], [(1, 30224), (2, 30240), (2, 30257),
  (1, 30289)]⟩, 5),
  (17, ⟨[0, 2, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(3, 30224), (1, 30017), (2, 29746),
  (2, 30002), (1, 30292)], [(1, 30224), (2, 30256), (2, 30241), (1, 30289)]⟩, 5),
  (22, ⟨[0, 1, 3, 4, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(2, 30256), (1, 30288), (1, 29985),
  (1, 30241), (2, 30017), (2, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩, 5),
  (28, ⟨[0, 1, 4, 5, 6, 8], 4, [3, 4, 8, 8, 4, 12], [(1, 21264), (1, 21280), (1, 21536), (3, 21281),
  (3, 21554)], [(1, 21520), (1, 21536), (1, 21537)]⟩, 5),
  (38, ⟨[0, 1, 2, 3, 5, 6, 7, 8], 4, [3, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (2, 30240), (1, 30001),
  (1, 30017), (1, 30273), (2, 29746), (1, 30291)], [(2, 30240), (1, 30241), (2, 30257)]⟩, 5)]

theorem zeroTable_ok : ∀ i < 56, certOk (labels.getD i 0) (zeroCert i) = true := by decide +kernel

theorem infTable_ok : ∀ e ∈ infTable, certOk (labels.getD e.1 0) e.2 = true := by decide +kernel

/-! ### Limits and analyticity -/

private theorem lt_56 {i : Fin 57} (h : i ≠ 56) : (i : ℕ) < 56 :=
  lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h' => h (Fin.ext h')

private theorem label_ok {i : Fin 57} (h : i ≠ 56) : certOk (label i) (zeroCert i) = true :=
  zeroTable_ok i (lt_56 h)

/-- **The labels of the functions have limits** for `d → 4`. -/
theorem tendsto_labVal {T : ℝ} (hT : 0 < T) (i : Fin 57) :
    Tendsto (fun d => (lab d T (label i)).re) toFour (𝓝 (labVal T (label i))) := by
  by_cases h : i = 56
  · rw [h, labVal, (tendsto_tadpole hT).limUnder_eq]
    exact tendsto_tadpole hT
  · exact tendsto_of_certOk (label_ok h) hT

/-- The value of the label which is a product of tadpoles. -/
theorem labVal_tadpole {T : ℝ} (hT : 0 < T) : labVal T (label 56) = 1 / 16 * T⁻¹ := by
  rw [labVal, (tendsto_tadpole hT).limUnder_eq]
  field_simp

private theorem exp_nonneg (e : ConvCert × ℕ) : (0 : ℝ) ≤ (e.2 : ℝ) / e.1.den := by positivity

/-- **The functions are analytic** for `T > 0`. -/
theorem analyticOnNhd_fn : AnalyticOnNhd ℝ fn (Set.Ioi 0) := by
  refine fun T hT => AnalyticAt.pi fun i => ?_
  by_cases h : i = 56
  · subst h
    exact analyticAt_const.congr ((lt_mem_nhds hT).mono fun S hS => (fn_tadpole hS).symm)
  · exact (analyticAt_id.pow _).mul
      ((hasLaplace_of_certOk (label_ok h)).analyticOnNhd (exp_nonneg _) T hT)

/-- The functions without the line of the mass. -/
private theorem const_ok : ∀ i : Fin 57, i ∈ [7, 12, 21, 25, 37, 39, 45, 46, 48, 54] →
    i ≠ 56 ∧ pow i = 0 ∧ ∀ k : Fin 2, label i / 16 ^ 14 = k →
      ((prob.sec k).var ((zeroCert i).1.on.getD 0 0)).b ≠ 1 := by decide +kernel

/-- **Ten functions do not depend on `T`.** -/
theorem fn_const (i : Fin 57) (hi : i ∈ [7, 12, 21, 25, 37, 39, 45, 46, 48, 54]) {T T' : ℝ}
    (hT : 0 < T) (hT' : 0 < T') : fn T i = fn T' i := by
  obtain ⟨h1, h2, h3⟩ := const_ok i hi
  obtain ⟨k, hl, hk, -, h4, h5⟩ := labVal_eq_of_certOk (label_ok h1)
  have h6 : ∀ x, massSum prob k (lineEmb hl) x = 0 := by
    obtain ⟨hm, h6 | h6⟩ := massSum_of_labelOk hl h4
    · refine absurd h6.1 ?_
      have h7 : (zeroCert i).1.on.getD 0 0 = lineEmb hl ⟨0, hm⟩ := getD_line ⟨0, hm⟩
      rw [← h7]
      exact h3 k hk
    · exact h6.2
  rw [fn, fn, h2, pow_zero, pow_zero, (h5 T hT).2, (h5 T' hT').2, labInt, labInt]
  simp only [h6, mul_zero]

/-! ### The bounds at both ends -/

/-- What is needed at an end: a bound with a power of `T`. -/
@[expose] def Decays (l : Filter ℝ) (D : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∃ C, ∀ᶠ T in l, |D T| ≤ C * T ^ (-θ)

/-- The exponents at infinity. The ten zeros belong to functions that do not depend on `T`. -/
@[expose] def infExp : List ℚ := [
  1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 4, 5 / 4,
  1 / 4, 1 / 4, 5 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 5 / 4, 1 / 4, 1 / 4, 0, 1 / 4, 1 / 4, 5 / 4, 1 / 4,
  1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 5 / 4, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4,
  0, 0, 1 / 4, 0, 9 / 4, 1 / 4, 1 / 4, 1 / 4, 5 / 4, 0, 1 / 4, 1 / 4]

/-- The exponents at zero. -/
@[expose] def zeroExp : List ℚ := [
  1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4,
  1 / 4, 1 / 4, 1 / 4, 3 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 3 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4,
  1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 3 / 4, 1 / 4, 1 / 4, 1 / 4,
  1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 3 / 4, 1 / 4, 9 / 4, 1 / 4, 1 / 4, 1 / 4, 5 / 4, 1 / 4, 1 / 4,
  5 / 4]

variable {D : ℝ → ℝ} {θ C : ℝ}

/-- A bound for all `T > 0` gives one with a smaller exponent at infinity. -/
theorem Decays.of_forall_atTop (hC : 0 ≤ C) (h : ∀ T : ℝ, 0 < T → |D T| ≤ C * T ^ (-θ)) {ρ : ℝ}
    (hρ : ρ ≤ θ) : Decays atTop D ρ :=
  ⟨C, (eventually_ge_atTop 1).mono fun T hT => (h T (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hρ)) hC)⟩

/-- A bound for all `T > 0` gives one with a larger exponent at zero. -/
theorem Decays.of_forall_zero (hC : 0 ≤ C) (h : ∀ T : ℝ, 0 < T → |D T| ≤ C * T ^ (-θ)) {ρ : ℝ}
    (hρ : θ ≤ ρ) : Decays (𝓝[>] 0) D ρ := by
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with T hT
  exact (h T hT.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2.le (neg_le_neg hρ)) hC)

/-- The comparison of the exponents with those of the certificates. -/
private theorem exp_ok : ∀ i < 56,
    ((zeroCert i).2 : ℚ) / (zeroCert i).1.den ≤ zeroExp.getD i 0 ∧
      (infExp.getD i 0 ≤ ((zeroCert i).2 : ℚ) / (zeroCert i).1.den ∨
        ∃ e ∈ infTable, e.1 = i ∧ infExp.getD i 0 ≤ (e.2.2 : ℚ) / e.2.1.den) := by
  decide +kernel

private theorem div_le_cast {a b : ℕ} {r : ℚ} (h : (a : ℚ) / b ≤ r) : (a : ℝ) / b ≤ r := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h
  rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h1

private theorem le_div_cast {a b : ℕ} {r : ℚ} (h : r ≤ (a : ℚ) / b) : (r : ℝ) ≤ (a : ℝ) / b := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h
  rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h1

private theorem abs_labVal_tadpole {T : ℝ} (hT : 0 < T) :
    |labVal T (label 56)| ≤ 1 / 16 * T ^ (-1 : ℝ) := by
  rw [labVal_tadpole hT, Real.rpow_neg_one, abs_of_pos (by positivity)]

/-- **The bounds at infinity.** -/
theorem decays_inf (i : Fin 57) :
    Decays atTop (fun T => labVal T (label i)) (infExp.getD i 0 : ℚ) := by
  by_cases h : i = 56
  · subst h
    exact .of_forall_atTop (by norm_num) (fun T hT => abs_labVal_tadpole hT)
      (by exact_mod_cast (by decide +kernel : infExp.getD (56 : Fin 57) 0 ≤ 1))
  · obtain ⟨-, h1 | ⟨e, he, h1, h2⟩⟩ := exp_ok i (lt_56 h)
    · obtain ⟨C, hC, h3⟩ := (hasLaplace_of_certOk (label_ok h)).exists_abs_le (exp_nonneg _)
      exact .of_forall_atTop hC h3 (le_div_cast h1)
    · have h4 := infTable_ok e he
      rw [h1] at h4
      obtain ⟨C, hC, h3⟩ := (hasLaplace_of_certOk h4).exists_abs_le (exp_nonneg _)
      exact .of_forall_atTop hC h3 (le_div_cast h2)

/-- **The bounds at zero.** -/
theorem decays_zero (i : Fin 57) :
    Decays (𝓝[>] 0) (fun T => labVal T (label i)) (zeroExp.getD i 0 : ℚ) := by
  by_cases h : i = 56
  · subst h
    exact .of_forall_zero (by norm_num) (fun T hT => abs_labVal_tadpole hT)
      (by exact_mod_cast (by decide +kernel : 1 ≤ zeroExp.getD (56 : Fin 57) 0))
  · obtain ⟨C, hC, h3⟩ := (hasLaplace_of_certOk (label_ok h)).exists_abs_le (exp_nonneg _)
    exact .of_forall_zero hC h3 (div_le_cast (exp_ok i (lt_56 h)).1)

/-- **The bounds of derivatives at zero.** -/
theorem decays_zero_deriv (i : Fin 57)
    (hi : i ∈ [28, 6, 38, 22, 17, 0, 14, 1, 9, 11, 20, 33]) :
    Decays (𝓝[>] 0) (deriv fun T => labVal T (label i)) ((zeroExp.getD i 0 : ℚ) + 1) := by
  have h : i ≠ 56 := by
    rintro rfl
    revert hi
    decide
  obtain ⟨C, hC, h3⟩ := (hasLaplace_of_certOk (label_ok h)).exists_abs_deriv_le (exp_nonneg _)
  exact .of_forall_zero hC h3 (by linarith [div_le_cast (exp_ok i (lt_56 h)).1])

end QED.FourLoop.LoopA

end
