/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberFrame
public import QED.FourLoop.Passage.RowLegLabelStart

/-!
# The derivatives of the functions at `d = 4`

The derivative of a combination of labels is again a combination of labels, `slopeSide`. The
equation of a function says that a linear form in this derivative and the functions tends to zero
for `d → 4`. Here both sides are taken to the limit at a fixed `x > 0`.

* `tendsto_slope`: **the derivative tends to the combination of the functions given by the
  equation.** Only the functions have to converge, not the labels of the derivative.
* `sideLim_slope`: if these labels converge too, the combination of their values at `d = 4`
  equals that combination of the functions;
  `eventually_sideLim_slope`: this holds for all large `x`.
* `Frame.Ok.hasDerivAt_slope`: the combination of the values is the derivative of the value.
* `tendsto_infinity_labels`: **the value of a stored row at infinity**, from the test that uses the
  decay of some derivatives as well as that of the functions.
-/

public section

open Filter Topology Matrix
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (slopeSide)
open QED.FourLoop.SetThree.Num (toFour)
open QED.FourLoop.Passage.Leg (Stored LabData LabStart startVal tendsto_start_far_labels)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ} {S : Fin N → Side} {bad : Finset ℝ} {i : Fin N} {e : List ℤ}
  {m : Fin N → List ℤ} {x : ℝ}

/-- **The derivative of a function tends to the combination given by its equation**, for `d → 4` at
each `x > 0` outside `bad` where the coefficient `e` of the derivative does not vanish. -/
theorem tendsto_slope (conv : ∀ j, ∀ u ∈ S j, Conv u.1)
    (eqn : (rowForm (N + i) e m).Vanishes bad (extVal S N)) (hx : 0 < x) (hb : x ∉ bad)
    (he : evp e x ≠ 0) :
    Tendsto (fun d : ℝ => (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S i))).re) toFour
      (𝓝 (∑ j, evp (m j) x / evp e x * sideLim x (S j))) := by
  have h1 := (eqn x hx hb).comp (tendsto_single (y := x))
  have h2 : Tendsto (fun d => ∑ j, evp (m j) x * fam S (fun _ => 0) d x j) toFour
      (𝓝 (∑ j, evp (m j) x * sideLim x (S j))) :=
    tendsto_finsetSum _ fun j _ => ((tendsto_side (conv j) hx).congr fun d => by
      rw [fam, pow_zero, div_one]).const_mul _
  have h3 := (h1.add h2).const_mul (evp e x)⁻¹
  rw [zero_add, Finset.mul_sum] at h3
  refine (h3.congr fun d => ?_).trans (le_of_eq (congrArg 𝓝
    (Finset.sum_congr rfl fun j _ => by ring)))
  have h4 : (rowForm (N + i) e m).sum (fun l => evp l x) (extVal S N d x) =
      evp e x * (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S i))).re -
        ∑ j, evp (m j) x * fam S (fun _ => 0) d x j := by
    rw [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
      extVal_slope S le_rfl]
    refine (congrArg _ ?_).trans (sub_eq_add_neg _ _).symm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, evp_scaleL, extVal_fun]
    push_cast
    ring
  simp only [Function.comp_apply]
  rw [h4, sub_add_cancel, inv_mul_cancel_left₀ he]

/-- **The derivative at `d = 4`**: if its labels converge, the combination of their values is the
combination of the functions given by the equation. -/
theorem sideLim_slope (conv : ∀ j, ∀ u ∈ S j, Conv u.1)
    (eqn : (rowForm (N + i) e m).Vanishes bad (extVal S N))
    (hs : ∀ u ∈ slopeSide (S i), Conv u.1) (hx : 0 < x) (hb : x ∉ bad) (he : evp e x ≠ 0) :
    sideLim x (slopeSide (S i)) = ∑ j, evp (m j) x / evp e x * sideLim x (S j) :=
  tendsto_nhds_unique (tendsto_side hs hx) (tendsto_slope conv eqn hx hb he)

/-- **The equation holds for all large `x`**, in the form of a sum over the pairs of a function and
the order `0`. -/
theorem eventually_sideLim_slope (conv : ∀ j, ∀ u ∈ S j, Conv u.1)
    (eqn : (rowForm (N + i) e m).Vanishes bad (extVal S N))
    (hs : ∀ u ∈ slopeSide (S i), Conv u.1) (he : ∀ᶠ x in atTop, evp e x ≠ 0) :
    ∀ᶠ x in atTop, sideLim x (slopeSide (S i)) =
      ∑ s : Ord fun _ : Fin N => 0, evp (m s.1) x / evp e x * sideLim x (S s.1) := by
  obtain ⟨c, hc⟩ := bad.finite_toSet.bddAbove
  filter_upwards [he, eventually_gt_atTop c, eventually_gt_atTop 0] with x h1 h2 h3
  rw [sum_ord_zero, sideLim_slope conv eqn hs h3 (fun h => (hc h).not_gt h2) h1]

/-- **The combination of the values is the derivative of the value** at `d = 4`. -/
theorem Frame.Ok.hasDerivAt_slope {D : Frame N} {T : ℝ → ℝ} {tar : ℝ → Fin N → ℝ} (h : D.Ok T tar)
    (hs : ∀ u ∈ slopeSide (D.S i), Conv u.1) (hx : 0 < x) (hb : x ∉ D.bad) :
    HasDerivAt (fun y => sideLim y (D.S i)) (sideLim x (slopeSide (D.S i))) x := by
  refine (h.hasDerivAt hx i (h.lead i x hx hb)).congr_deriv ?_
  rw [sideLim_slope h.conv (h.eqs i) hs hx hb (h.lead i x hx hb), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The value at infinity with derivatives as further labels.** The function `start` is
`c₀ / x ^ n`, and the others decay. The list `ls` has the numbers `k` of the functions whose
derivatives are used, with the fractions of their decay; the labels of these derivatives converge
at `d = 4`. The multipliers of the equations are in `Ts`. -/
theorem tendsto_infinity_labels {D : Stored} {Ts : List LabData} {dec : ℕ → ℕ → ℕ × ℕ} {n : ℕ}
    {ls : List (ℕ × ℕ × ℕ)} {c₀ : ℝ} {start : Fin N}
    (h : LabStart (D.far.zip Ts) N D.sys dec start n ls) (hT : D.far.length = Ts.length)
    (conv : ∀ j, ∀ u ∈ S j, Conv u.1)
    (eqs : ∀ i : Fin N, (rowForm (N + i) (Leg.eqLead D.sys i) fun j : Fin N =>
      Leg.eqCoef D.sys i j).Vanishes bad (extVal S N))
    (lead : ∀ i : Fin N, ∀ x : ℝ, 0 < x → x ∉ bad → evp (Leg.eqLead D.sys i) x ≠ 0)
    (h0 : ∀ x : ℝ, 0 < x → sideLim x (S start) = c₀ / x ^ n)
    (hd : ∀ i, i ≠ start → 0 < (dec i 0).2 ∧ SideDecays (S i) (dec i 0))
    (hs : ∀ e ∈ ls, ∀ hk : e.1 < N, ∀ u ∈ slopeSide (S ⟨e.1, hk⟩), Conv u.1)
    (hl : ∀ e ∈ ls, ∀ hk : e.1 < N, SideDecays (slopeSide (S ⟨e.1, hk⟩)) e.2) :
    Tendsto (fun x => (D.row N).lam (D.row N).K x ⬝ᵥ fun s : Ord fun _ : Fin N => 0 =>
      sideLim x (S s.1)) atTop (𝓝 (startVal D.far start n * c₀)) := by
  have hm (e : Fin ls.length) : ls[e] ∈ ls := List.getElem_mem _
  have hz (s : Ord fun _ : Fin N => 0) (hs : s ≠ ⟨start, 0⟩) : s.1 ≠ start := by
    obtain ⟨i, a, ha⟩ := s
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    rintro rfl
    exact hs rfl
  have he (i : Fin N) : ∀ᶠ x in atTop, evp (Leg.eqLead D.sys i) x ≠ 0 := by
    obtain ⟨c, hc⟩ := bad.finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x h2 h3
    exact lead i x h3 fun h => (hc h).not_gt h2
  have h1 := tendsto_start_far_labels h (s₀ := ⟨start, 0⟩) rfl
    (G := fun x s => sideLim x (S s.1)) (c₀ := c₀)
    (H := fun e x => sideLim x (slopeSide (S ⟨ls[e].1, h.lt _ (hm e)⟩)))
    ((eventually_gt_atTop 0).mono h0)
    (fun s hs => (hd s.1 (hz s hs)).1) (fun s hs => (hd s.1 (hz s hs)).2)
    (fun e h2 => he ⟨e.1, h.lt e h2⟩)
    (fun e => eventually_sideLim_slope conv (eqs ⟨ls[e].1, h.lt _ (hm e)⟩)
      (hs _ (hm e) _) (he ⟨ls[e].1, h.lt _ (hm e)⟩))
    fun e => hl _ (hm e) (h.lt _ (hm e))
  rw [Stored.map_zip hT] at h1
  exact h1.congr fun x => by
    rw [show (D.row N).lam (D.row N).K x = _ from congrFun Stored.lam_far x]

end QED.FourLoop.LoopB.NumberB

end
