/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueInner
public import QED.FourLoop.SetOneC.PolarizationValueTwoLoop

/-!
# The limit of the nine dressed graphs

The nine graphs of the dressed polarization, at external energy below the electron mass, tend to one
integral over the electron momentum and the momentum of the inner photon. The inner bubble has been
integrated first, and together with its contacts it is the renormalized vacuum polarization.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign.Source
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Photon (vp alpha scalar)

variable {P : Params} {D : Ct} {k : Vec} {μ ν : Idx}

/-! ### One row -/

/-- The constant of a graph with `n` loops on the contour. -/
def loopConst (n : ℕ) : ℂ := zeta ^ n * (((2 * Real.pi) ^ (4 * n) : ℝ) : ℂ)⁻¹

theorem row_limit (hp : Regulated P) (hd : lower P D) {N : ℕ} (r : Entry 0 2 6 N)
    {t G d s : ℕ} {B : Env t G d s} {w : Word t G} {X : Layout r.rep G d s w.length}
    (h : Valid B w X r.grad) (hn : r.loops = t+1) (hl : 0 < w.length) {δ : Fin w.length → ℤ}
    (hδ : ∀ i, |δ i| ≤ 1) (hx : Enters X δ) (hk : |k 0| < P.m) :
    Integrable (onContour P (cleared D 2) B w δ k ![μ,ν]) ∧
      Tendsto (fun ε => Shares.lightRow {P with ε} (cleared D 2) k μ ν r) (𝓝[>] 0)
        (𝓝 ((r.sign : ℂ) * (loopConst (t+1) *
          ∫ x, onContour P (cleared D 2) B w δ k ![μ,ν] x))) := by
  have hg := graph_limit (D := cleared D 2) hp (.of_one r.irreducible (by decide))
    (lower_sources hd r.irreducible (r.degree.le.trans (by decide)) _) (r.counted.trans hn) hl h
    hδ hx hk ![μ,ν]
  refine ⟨hg.1, ?_⟩
  rw [loopConst, mul_assoc]
  refine (hg.2.const_mul (r.sign : ℂ)).congr fun ε => ?_
  have h1 : (0 : Fin 0 → Vec) = ![] := Subsingleton.elim _ _
  have h2 : (0 : Fin 0 → Idx) = ![] := Subsingleton.elim _ _
  rw [Shares.lightRow, r.actual, h1, h2]
  rfl

/-! ### The integrands with a general inner tensor -/

/-- The main loop joined by two photon lines to a tensor `K`. -/
def joined (P : Params) (k : Vec) (o : Fin 2 → Idx) (j : Fin 3) (K : Idx → Idx → ℂ)
    (x q : Vec) : ℂ :=
  ∑ α, ∑ β, (∑ α', ∑ β', (bridge P 0 (bend 0 q) α α' * bridge P 0 (bend 0 q) β' β) * K α' β') *
    mainLoop j P k o α β x q

theorem joined_comb (P : Params) (k : Vec) (o : Fin 2 → Idx) (j : Fin 3) (K L M : Idx → Idx → ℂ)
    (c : ℂ) (x q : Vec) :
    joined P k o j (fun α β => K α β + L α β - c * M α β) x q =
      joined P k o j K x q + joined P k o j L x q - c * joined P k o j M x q := by
  simp only [joined, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
  ring

theorem joined_integral (P : Params) (k : Vec) (o : Fin 2 → Idx) (j : Fin 3)
    {K : Idx → Idx → Vec → ℂ} (hK : ∀ α β, Integrable (K α β)) (x q : Vec) :
    ∫ l, joined P k o j (fun α β => K α β l) x q =
      joined P k o j (fun α β => ∫ l, K α β l) x q := by
  have h4 (α β α' β' : Idx) : Integrable fun l =>
      (bridge P 0 (bend 0 q) α α' * bridge P 0 (bend 0 q) β' β) * K α' β' l :=
    (hK α' β').const_mul _
  have h3 (α β α' : Idx) : Integrable fun l => ∑ β',
      (bridge P 0 (bend 0 q) α α' * bridge P 0 (bend 0 q) β' β) * K α' β' l :=
    integrable_finsetSum _ fun β' _ => h4 α β α' β'
  have h2 (α β : Idx) : Integrable fun l => (∑ α', ∑ β',
      (bridge P 0 (bend 0 q) α α' * bridge P 0 (bend 0 q) β' β) * K α' β' l) *
        mainLoop j P k o α β x q :=
    (integrable_finsetSum _ fun α' _ => h3 α β α').mul_const _
  unfold joined
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => h2 α β]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => h2 α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_mul_const, integral_finsetSum _ fun α' _ => h3 α β α']
  refine congrArg (· * _) (Finset.sum_congr rfl fun α' _ => ?_)
  rw [integral_finsetSum _ fun β' _ => h4 α β α' β']
  exact Finset.sum_congr rfl fun β' _ => integral_const_mul _ _

/-! ### The inner momentum is integrated first -/

/-- Fubini for the last of three loop momenta. -/
theorem last_first {F : Vec → Vec → Vec → ℂ}
    (h : Integrable (fun x : Loops 3 => F (x 0) (x 1) (x 2))) :
    Integrable (fun y : Loops 2 => ∫ l, F (y 0) (y 1) l) ∧
      ∫ x : Loops 3, F (x 0) (x 1) (x 2) = ∫ y : Loops 2, ∫ l, F (y 0) (y 1) l := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Vec) (Fin.last 2)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Vec) (Fin.last 2)
  let G : Vec × Loops 2 → ℂ := fun p => F (p.2 0) (p.2 1) p.1
  have hG : G ∘ e = fun x : Loops 3 => F (x 0) (x 1) (x 2) := rfl
  have hi : Integrable G := (he.integrable_comp_emb e.measurableEmbedding).mp (hG ▸ h)
  refine ⟨hi.integral_prod_right, ?_⟩
  calc _ = ∫ x, G (e x) := rfl
    _ = ∫ p, G p := he.integral_comp e.measurableEmbedding G
    _ = _ := integral_prod_symm G hi

/-- The three graphs with the same position of the external photon `1`. -/
theorem group_limit (hp : Physical P) (hd : lower P D) (j : Fin 3) (o : Fin 2 → Idx)
    {f₀ f₁ f₂ : ℝ → ℂ} {C₀ C₁ : Loops 2 → ℂ} {C₂ : Loops 3 → ℂ}
    (e₀ : ∀ x, C₀ x = joined P k o j (fun α β => photonV P D (bend 0 (x 1)) α β) (x 0) (x 1))
    (e₁ : ∀ x, C₁ x = joined P k o j (fun α β => photonV P D (bend 0 (-x 1)) β α) (x 0) (x 1))
    (e₂ : ∀ x, C₂ x = joined P k o j (fun α β => innerLoop P α β (x 1) (x 2)) (x 0) (x 1))
    (h₀ : Integrable C₀ ∧ Tendsto f₀ (𝓝[>] 0) (𝓝 (((-1 : ℤ) : ℂ) * (loopConst 2 * ∫ x, C₀ x))))
    (h₁ : Integrable C₁ ∧ Tendsto f₁ (𝓝[>] 0) (𝓝 (((-1 : ℤ) : ℂ) * (loopConst 2 * ∫ x, C₁ x))))
    (h₂ : Integrable C₂ ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 (((1 : ℤ) : ℂ) * (loopConst 3 * ∫ x, C₂ x)))) :
    Integrable (fun x : Loops 2 =>
        joined P k o j (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1)) ∧
      Tendsto (fun ε => f₀ ε + f₁ ε + f₂ ε) (𝓝[>] 0) (𝓝 (-loopConst 2 *
        ∫ x : Loops 2, joined P k o j (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1))) := by
  let c : ℂ := zeta * (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹
  obtain ⟨i₂, t₂⟩ := h₂
  rw [funext e₂] at i₂ t₂
  obtain ⟨j₂, v₂⟩ := last_first (F := fun x q l =>
    joined P k o j (fun α β => innerLoop P α β q l) x q) i₂
  have hin (y : Loops 2) : ∫ l, joined P k o j (fun α β => innerLoop P α β (y 1) l) (y 0) (y 1) =
      joined P k o j (fun α β => ∫ l, innerLoop P α β (y 1) l) (y 0) (y 1) :=
    joined_integral P k o j (fun α β => innerLoop_int hp.toRegulated α β (y 1)) _ _
  simp only [hin] at j₂ v₂
  have key (x : Loops 2) :
      joined P k o j (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1) =
        C₀ x + C₁ x - c * joined P k o j (fun α β => ∫ l, innerLoop P α β (x 1) l) (x 0) (x 1) := by
    rw [e₀, e₁, ← joined_comb]
    refine congrArg (fun K => joined P k o j K (x 0) (x 1)) (funext fun α => funext fun β => ?_)
    rw [← inner_value hp hd, mul_assoc]
  have h01 := h₀.1.add h₁.1
  have hs := h01.sub (j₂.const_mul c)
  simp only [key]
  refine ⟨hs, ?_⟩
  have hv := (integral_sub h01 (j₂.const_mul c)).trans
    (congrArg₂ (· - ·) (integral_add h₀.1 h₁.1) (integral_const_mul c _))
  refine ((h₀.2.add h₁.2).add t₂).congr' ?_ |>.trans (le_of_eq (congrArg _ ?_))
  · exact Eventually.of_forall fun ε => rfl
  · refine Eq.trans ?_ (congrArg (-loopConst 2 * ·) hv).symm
    rw [v₂]
    have h3 : loopConst 3 = loopConst 2 * c := by
      simp only [loopConst, c]
      push_cast
      ring
    rw [h3]
    push_cast
    ring

/-! ### The nine graphs -/

/-- The integrand of the dressed polarization in the momenta `x 0` of the main electron loop and
`x 1` of the inner photon. -/
def dressedSum (P : Params) (k : Vec) (μ ν : Idx) (x : Loops 2) : ℂ :=
  twoUnit * alpha P * (photonFactor P (x 1) *
    (dotC (bend 0 (x 1)) (bend 0 (x 1)) * loopSum P k μ ν x -
      ∑ j, ∑ α, ∑ β, lowered (bend 0 (x 1)) α * lowered (bend 0 (x 1)) β *
        mainLoop j P k ![μ,ν] α β (x 0) (x 1)))

theorem joined_vp (P : Params) (k : Vec) (o : Fin 2 → Idx) (j : Fin 3) (x q : Vec) :
    joined P k o j (fun α β => vp P (bend 0 q) (α,β)) x q =
      -(I * alpha P * photonFactor P q) *
        (dotC (bend 0 q) (bend 0 q) *
            (∑ α, ∑ β, (Minkowski.metric α β : ℂ) * mainLoop j P k o α β x q) -
          ∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * mainLoop j P k o α β x q) := by
  simp only [joined, photon_contract, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem dressedSum_eq (P : Params) (k : Vec) (μ ν : Idx) (x : Loops 2) :
    dressedSum P k μ ν x = (1/I) * (-loopConst 2) *
      ∑ j, joined P k ![μ,ν] j (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1) := by
  have hu : twoUnit = loopConst 2 := rfl
  have hi : (1/I : ℂ) * I = 1 := one_div_mul_cancel I_ne_zero
  simp only [joined_vp, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [dressedSum, loopSum, hu]
  linear_combination (-(loopConst 2 * alpha P * (photonFactor P (x 1) *
    (dotC (bend 0 (x 1)) (bend 0 (x 1)) *
      (∑ j, ∑ α, ∑ β, (Minkowski.metric α β : ℂ) * mainLoop j P k ![μ,ν] α β (x 0) (x 1)) -
      ∑ j, ∑ α, ∑ β, lowered (bend 0 (x 1)) α * lowered (bend 0 (x 1)) β *
        mainLoop j P k ![μ,ν] α β (x 0) (x 1))))) * hi

theorem cleared_photon (P : Params) (D : Ct) (q : CVec) (α β : Idx) :
    photonV P (cleared D 2) q α β = photonV P D q α β := by
  have h : (cleared D 2).d₃ 0 = D.d₃ 0 := (Numerical.Level.below D 2 0).2 0 (by omega)
  rw [photonV, photonV, h]

theorem group_0 (hp : Physical P) (hd : lower P D) (hk : |k 0| < P.m) (μ ν : Idx) :
    Integrable (fun x : Loops 2 =>
        joined P k ![μ,ν] 0 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1)) ∧
      Tendsto (fun ε => Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP013 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP015 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP043) (𝓝[>] 0)
        (𝓝 (-loopConst 2 * ∫ x : Loops 2,
          joined P k ![μ,ν] 0 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1))) := by
  refine group_limit hp hd 0 ![μ,ν] (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP013 validP013 rfl
      (by decide) shift0_le entersP013 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP015 validP015 rfl
      (by decide) shift0_le entersP015 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP043 validP043 rfl
      (by decide) shift0_le entersP043 hk)
  · refine (contour_contact0_0 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · refine (contour_contact1_0 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · exact contour_double_0 P (cleared D 2) k ![μ,ν] x

theorem group_1 (hp : Physical P) (hd : lower P D) (hk : |k 0| < P.m) (μ ν : Idx) :
    Integrable (fun x : Loops 2 =>
        joined P k ![μ,ν] 1 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1)) ∧
      Tendsto (fun ε => Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP027 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP032 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP054) (𝓝[>] 0)
        (𝓝 (-loopConst 2 * ∫ x : Loops 2,
          joined P k ![μ,ν] 1 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1))) := by
  refine group_limit hp hd 1 ![μ,ν] (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP027 validP027 rfl
      (by decide) shift1_le entersP027 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP032 validP032 rfl
      (by decide) shift1_le entersP032 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP054 validP054 rfl
      (by decide) shift1_le entersP054 hk)
  · refine (contour_contact0_1 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · refine (contour_contact1_1 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · exact contour_double_1 P (cleared D 2) k ![μ,ν] x

theorem group_2 (hp : Physical P) (hd : lower P D) (hk : |k 0| < P.m) (μ ν : Idx) :
    Integrable (fun x : Loops 2 =>
        joined P k ![μ,ν] 2 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1)) ∧
      Tendsto (fun ε => Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP028 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP033 +
        Shares.lightRow {P with ε} (cleared D 2) k μ ν itemP059) (𝓝[>] 0)
        (𝓝 (-loopConst 2 * ∫ x : Loops 2,
          joined P k ![μ,ν] 2 (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1))) := by
  refine group_limit hp hd 2 ![μ,ν] (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP028 validP028 rfl
      (by decide) shift2_le entersP028 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP033 validP033 rfl
      (by decide) shift2_le entersP033 hk)
    (row_limit (μ := μ) (ν := ν) hp.toRegulated hd itemP059 validP059 rfl
      (by decide) shift2_le entersP059 hk)
  · refine (contour_contact0_2 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · refine (contour_contact1_2 P (cleared D 2) k ![μ,ν] x).trans ?_
    simp only [joined, cleared_photon P D, mul_comm (photonV P D _ _ _)]
  · exact contour_double_2 P (cleared D 2) k ![μ,ν] x

/-- **The limit of the dressed polarization, with the inner bubble integrated.** -/
theorem dressed_inner (hp : Physical P) (hd : lower P D) (hk : |k 0| < P.m) (μ ν : Idx) :
    Integrable (dressedSum P k μ ν) ∧
      Tendsto (fun ε => vacuumPolarizationSelPart {P with ε} (flavors P) D Shares.DressedSel 3
        k μ ν) (𝓝[>] 0) (𝓝 (∫ x, dressedSum P k μ ν x)) := by
  obtain ⟨i₀, t₀⟩ := group_0 hp hd hk μ ν
  obtain ⟨i₁, t₁⟩ := group_1 hp hd hk μ ν
  obtain ⟨i₂, t₂⟩ := group_2 hp hd hk μ ν
  have ha : Agree (cleared D 2) D 1 :=
    ⟨fun f j hj => (Numerical.Level.below D 2 0).1 f j (by omega),
      fun j hj => (Numerical.Level.below D 2 0).2 j (by omega)⟩
  have he : dressedSum P k μ ν = fun x => (1/I) * (-loopConst 2) *
      ∑ j, joined P k ![μ,ν] j (fun α β => vp P (bend 0 (x 1)) (α,β)) (x 0) (x 1) :=
    funext fun x => dressedSum_eq P k μ ν x
  simp only [Fin.sum_univ_three] at he
  have hs := (i₀.add i₁).add i₂
  have hv := (integral_add (i₀.add i₁) i₂).trans
    (congrArg (· + _) (integral_add i₀ i₁))
  rw [he]
  refine ⟨hs.const_mul _, ?_⟩
  have ht := ((t₀.add t₁).add t₂).const_mul (1/I)
  refine (ht.congr fun ε => ?_).trans (le_of_eq (congrArg _ ?_))
  · refine Eq.trans ?_ (Shares.dressed_congr ha {P with ε} k μ ν)
    refine congrArg ((1/I) * ·) (Eq.trans ?_ (Shares.dressed_list {P with ε} _ k μ ν).symm)
    simp only [Shares.dressedList, rows_contact0, rows_contact1, rows_double, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
    ring
  · refine Eq.trans ?_ (integral_const_mul _ _).symm
    refine Eq.trans ?_ (congrArg ((1/I) * (-loopConst 2) * ·) hv).symm
    ring

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
