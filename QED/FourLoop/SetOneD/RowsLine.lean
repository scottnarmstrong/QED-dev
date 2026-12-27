/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsTrace

/-!
# The integrands of the graphs with a `fermionCt`

At prescription `0` and at every point of the contour, the integrand of a graph with one `fermionCt`
is a multiple of the integrand of the graph without it, plus a multiple of the integrand with the
unit mass counterterm (`line_*`). The one-loop graphs with two `fermionCt` are treated in the same
way (`line_line_*`).
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.QuenchedLoop.Rows
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.FourLoop.DressedLoop.PolarizationValue
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4

/-- The counterterms of level `0` of all flavours are those of the electron. -/
def Even (D : Ct) : Prop := ∀ f, D.d₂ f 0 = D.d₂ electron 0 ∧ D.dm f 0 = D.dm electron 0

/-- The coefficient of the kinetic part. -/
def lineShift (P : Params) (D : Ct) : ℂ := ((P.e ^ 2 * D.d₂ electron 0 : ℝ) : ℂ)

/-- The coefficient of the mass insertion. -/
def massShift (D : Ct) : ℂ := ((D.dm electron 0 - D.d₂ electron 0 : ℝ) : ℂ)

variable {P : Params} {D : Ct} {k : Vec} {o : Fin 2 → Idx}

theorem line_factor (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    {n : ℤ} (hn : |n| ≤ 1) (f : Fields) (v : Vec) :
    kinetic P D f (bend (n • k) v) * prop P 0 f (bend (n • k) v) =
      -lineShift P D • (1 : Mat) +
        massShift D • (kinetic P unitMass f (bend (n • k) v) * prop P 0 f (bend (n • k) v)) := by
  have hq : |(n • k) 0| < (flavors P).mass f := by
    refine lt_of_le_of_lt ?_ (hk.trans_le (hm f))
    rw [Pi.smul_apply, zsmul_eq_mul, abs_mul]
    have : |(n : ℝ)| ≤ 1 := by exact_mod_cast hn
    exact mul_le_of_le_one_left (abs_nonneg _) this
  rw [kinetic_prop (bend_den hq v), (hD f).1, (hD f).2]
  rfl

theorem line_lift {t G : ℕ} {B : Env t G 0 0} {w u : Word t G} (hw : 0 < w.length)
    (hu : 0 < u.length) {δ : Fin w.length → ℤ} {γ : Fin u.length → ℤ} (x : Loops (t+1)) {a b : ℂ}
    (h : ∀ f y, loopTrace P D B w (fun i => bend (slotShift δ i • k) (atSpin B w x i)) f y =
      a * loopTrace P D B u (fun i => bend (slotShift γ i • k) (atSpin B u x i)) f y +
        b * loopTrace P unitMass B w (fun i => bend (slotShift δ i • k) (atSpin B w x i)) f y) :
    onContour P D B w δ k o x =
      a * onContour P D B u γ k o x + b * onContour P unitMass B w δ k o x := by
  rw [onContour, onContour, onContour, integrand_gather _ _ _ _ hw, integrand_gather _ _ _ _ hu,
    integrand_gather _ _ _ _ hw]
  exact gather_two P B o _ _ _ _ a b h

/-! ### The twelve two-loop graphs -/

theorem line_P014 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin2_0 (before 1) k o x =
      -lineShift P D * onContour P D env_single single_0 (before 1) k o x +
        massShift D * onContour P unitMass env_single mark_kin2_0 (before 1) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _] [_] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P016 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin3_0 (before 1) k o x =
      -lineShift P D * onContour P D env_single single_0 (before 1) k o x +
        massShift D * onContour P unitMass env_single mark_kin3_0 (before 1) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _, _] [] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P018 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin1_0 (before 1) k o x =
      -lineShift P D * onContour P D env_single single_0 (before 1) k o x +
        massShift D * onContour P unitMass env_single mark_kin1_0 (before 1) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_] [_, _] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P020 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin3_2 (before 3) k o x =
      -lineShift P D * onContour P D env_single single_2 (before 3) k o x +
        massShift D * onContour P unitMass env_single mark_kin3_2 (before 3) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _, _] [] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P021 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin3_3 (before 4) k o x =
      -lineShift P D * onContour P D env_single single_2 (before 3) k o x +
        massShift D * onContour P unitMass env_single mark_kin3_3 (before 4) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _] [_] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_P024 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin3_1 (before 2) k o x =
      -lineShift P D * onContour P D env_single single_1 (before 2) k o x +
        massShift D * onContour P unitMass env_single mark_kin3_1 (before 2) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _, _] [] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P026 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin2_1 (before 2) k o x =
      -lineShift P D * onContour P D env_single single_1 (before 2) k o x +
        massShift D * onContour P unitMass env_single mark_kin2_1 (before 2) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_, _] [_] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_P029 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin2_3 (before 4) k o x =
      -lineShift P D * onContour P D env_single single_2 (before 3) k o x +
        massShift D * onContour P unitMass env_single mark_kin2_3 (before 4) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_] [_, _] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_P030 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin2_2 (before 3) k o x =
      -lineShift P D * onContour P D env_single single_1 (before 2) k o x +
        massShift D * onContour P unitMass env_single mark_kin2_2 (before 3) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_] [_, _] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_P034 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin1_1 (before 2) k o x =
      -lineShift P D * onContour P D env_single single_0 (before 1) k o x +
        massShift D * onContour P unitMass env_single mark_kin1_1 (before 2) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [] [_, _, _] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_P035 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin1_2 (before 3) k o x =
      -lineShift P D * onContour P D env_single single_1 (before 2) k o x +
        massShift D * onContour P unitMass env_single mark_kin1_2 (before 3) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [] [_, _, _] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_P036 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 2) : onContour P D env_single mark_kin1_3 (before 4) k o x =
      -lineShift P D * onContour P D env_single single_2 (before 3) k o x +
        massShift D * onContour P unitMass env_single mark_kin1_3 (before 4) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [] [_, _, _] (line_factor hD hk hm (n := -1) (by decide) f _)

/-! ### The one-loop graphs -/

theorem line_line_lift {t G : ℕ} {B : Env t G 0 0} {w u v v' : Word t G} (hw : 0 < w.length)
    (hu : 0 < u.length) (hv : 0 < v.length) (hv' : 0 < v'.length) {δ : Fin w.length → ℤ}
    {γ : Fin u.length → ℤ} {ζ : Fin v.length → ℤ} {ζ' : Fin v'.length → ℤ} (x : Loops (t+1))
    {c₁ c₂ c₃ c₄ : ℂ}
    (h : ∀ f y, loopTrace P D B w (fun i => bend (slotShift δ i • k) (atSpin B w x i)) f y =
      c₁ * loopTrace P D B u (fun i => bend (slotShift γ i • k) (atSpin B u x i)) f y +
        c₂ * loopTrace P unitMass B v (fun i => bend (slotShift ζ i • k) (atSpin B v x i)) f y +
        c₃ * loopTrace P unitMass B v' (fun i => bend (slotShift ζ' i • k) (atSpin B v' x i)) f y +
        c₄ * loopTrace P unitMass B w (fun i => bend (slotShift δ i • k) (atSpin B w x i)) f y) :
    onContour P D B w δ k o x =
      c₁ * onContour P D B u γ k o x + c₂ * onContour P unitMass B v ζ k o x +
        c₃ * onContour P unitMass B v' ζ' k o x + c₄ * onContour P unitMass B w δ k o x := by
  rw [onContour, onContour, onContour, onContour, onContour, integrand_gather _ _ _ _ hw,
    integrand_gather _ _ _ _ hu, integrand_gather _ _ _ _ hv, integrand_gather _ _ _ _ hv',
    integrand_gather _ _ _ _ hw]
  exact gather_four P B o _ _ _ _ _ _ c₁ c₂ c₃ c₄ h

theorem line_loop_after (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 1) : onContour P D loopEnv line_after (before 1) k o x =
      -lineShift P D * onContour P D loopEnv loopWord (before 1) k o x +
        massShift D * onContour P unitMass loopEnv line_after (before 1) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [_] [] (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_loop_before (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 1) : onContour P D loopEnv line_before (before 2) k o x =
      -lineShift P D * onContour P D loopEnv loopWord (before 1) k o x +
        massShift D * onContour P unitMass loopEnv line_before (before 2) k o x :=
  line_lift (by decide) (by decide) x fun f _ =>
    insert_one [] [_] (line_factor hD hk hm (n := -1) (by decide) f _)

theorem line_line_0 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 1) : onContour P D loopEnv mark_one_0 (before 1) k o x =
      lineShift P D ^ 2 * onContour P D loopEnv loopWord (before 1) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_after (before 1) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_after (before 1) k o x +
        massShift D ^ 2 * onContour P unitMass loopEnv mark_one_0 (before 1) k o x :=
  line_line_lift (by decide) (by decide) (by decide) (by decide) x fun f _ =>
    insert_same [_] [] (line_factor hD hk hm (n := 0) (by decide) f _)
      (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_line_1 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 1) : onContour P D loopEnv mark_one_1 (before 2) k o x =
      lineShift P D ^ 2 * onContour P D loopEnv loopWord (before 1) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_after (before 1) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_before (before 2) k o x +
        massShift D ^ 2 * onContour P unitMass loopEnv mark_one_1 (before 2) k o x :=
  line_line_lift (by decide) (by decide) (by decide) (by decide) x fun f _ =>
    insert_apart [] [] (line_factor hD hk hm (n := -1) (by decide) f _)
      (line_factor hD hk hm (n := 0) (by decide) f _)

theorem line_line_2 (hD : Even D) (hk : |k 0| < P.m) (hm : ∀ f, P.m ≤ (flavors P).mass f)
    (x : Loops 1) : onContour P D loopEnv mark_one_2 (before 3) k o x =
      lineShift P D ^ 2 * onContour P D loopEnv loopWord (before 1) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_before (before 2) k o x +
        -(lineShift P D * massShift D) *
          onContour P unitMass loopEnv line_before (before 2) k o x +
        massShift D ^ 2 * onContour P unitMass loopEnv mark_one_2 (before 3) k o x :=
  line_line_lift (by decide) (by decide) (by decide) (by decide) x fun f _ =>
    insert_same [] [_] (line_factor hD hk hm (n := -1) (by decide) f _)
      (line_factor hD hk hm (n := -1) (by decide) f _)

end
end QED.FourLoop.QuenchedLoop.Rows
end
