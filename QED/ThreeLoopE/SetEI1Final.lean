/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1J3
public import QED.ThreeLoopE.SetEI1UStep
public import QED.ThreeLoopE.SetEMastersLaurent
public import QED.Polylog.FinitePart
public import QED.Polylog.PVFinitePart

/-!
# The first set (e) master from eleven named pieces

`i1PInt 0 = setELaurentI1 0` is proved here CONDITIONALLY on the hypotheses `I1H1` to `I1H11`.
Each one is one step of the route in `plans/i1c/SKELETON.md`:

* `I1H1`: chart `i1UChart`, Fubini; `I1H2`: the fibre `(t,u)` integral splits into group `0`
  (`u` first, `i1uF`) and the rest (`t` first, then the principal value in `u`);
  `I1H3`: the generic outer split (only the sum is integrable);
* side A, order `u, p, t, q`: `I1H4` (`p`), `I1H5` (`t`, `q`), `I1H6` (the swap `S₁` of `t` and `p`);
* side B: `I1H7` (`t`), `I1H8` (`u`), `I1H9` (`s` in the charts `gt`, `lt`),
  `I1H10` (change of cut from `(s,g)` to `(p,q)`), `I1H11` (the constants).

The intermediate tables `WA2, WA3, WB1, WB2, WB3gt, WB3lt` and the constants `bGt, bLt, corr` are
parameters; they are instantiated later by generated data. Numbers: `z₂ = π²/6`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-- The product of two `dlog` measures. -/
noncomputable abbrev i1fDlog2 : Measure (ℝ × ℝ) := dlogMeasure.prod dlogMeasure

/-- Groups `1` to `7` as a density with respect to `dlog u dlog p dlog q dlog t`. -/
noncomputable def i1BDensity (p q t u : ℝ) : ℝ :=
  i1J3GroupRest (i1UChart p q t u) * (t * (1 + t) ^ 2 * (u * t) * p * q)

/-- The fibre integral over `(t, u)` of the whole density. -/
noncomputable def i1fFibre (p q : ℝ) : ℝ :=
  ∫ y, (i1UDensity p q y.1 y.2 + i1BDensity p q y.1 y.2) ∂i1fDlog2

open Classical in
/-- The value of a principal value of a finite part, if there is one. -/
noncomputable def i1fPVFP (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  if h : ∃ v, HasPVFP φ a v then h.choose else 0

/-- Side A after `u` and `t`: `FP_t PV_u` of group `0`. -/
noncomputable def i1fA2 (p q : ℝ) : ℝ := FP fun t => i1uF p q t

/-- Side B after `t` and `u`: `PV_u FP_t` of groups `1` to `7`. -/
noncomputable def i1fB2 (p q : ℝ) : ℝ := i1fPVFP (fun u => FP fun t => i1BDensity p q t u) (p / q)

/-- Chart `gt` (`p > q`): `p = (1+g)²(1+s)/g² - 1`, `q = s`. -/
noncomputable def i1fGtP (s g : ℝ) : ℝ := (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1

/-- Chart `lt` (`p < q`): `p = g² s/(1+g)²`, `q = (1+g)²/g² - 1 + s`. -/
noncomputable def i1fLtQ (s g : ℝ) : ℝ := (1 + g) ^ 2 / g ^ 2 - 1 + s

/-- The density of side B in the chart `gt`, for `dlog s dlog g`. -/
noncomputable def i1fKGt (WB2 : ℝ → ℝ → ℝ) (s g : ℝ) : ℝ :=
  WB2 (i1fGtP s g) s * (2 * (1 + g) * (1 + s) / g ^ 3) * s * g / (i1fGtP s g * s)

/-- The density of side B in the chart `lt`, for `dlog s dlog g`. -/
noncomputable def i1fKLt (WB2 : ℝ → ℝ → ℝ) (s g : ℝ) : ℝ :=
  WB2 (g ^ 2 * s / (1 + g) ^ 2) (i1fLtQ s g) *
      (2 * g * ((1 + g) ^ 2 / g ^ 2 + s) / (1 + g) ^ 3) * s * g /
    (g ^ 2 * s / (1 + g) ^ 2 * i1fLtQ s g)

/-- `ζ(2)`. -/
noncomputable def i1fZ2 : ℝ := π ^ 2 / 6

/-! ### The hypotheses -/

/-- **H1** (chart, Fubini). The integral of `J₃` equals the integral of the fibre function, which is
integrable, and almost every fibre is integrable. -/
def I1H1 : Prop :=
  Integrable (fun x : ℝ × ℝ => i1fFibre x.1 x.2) i1fDlog2 ∧
    (∫ z in i1PositiveOrthant 4, i1J3 (i1UnitElectronSection z)) =
      ∫ x, i1fFibre x.1 x.2 ∂i1fDlog2 ∧
    ∀ᵐ x ∂i1fDlog2,
      Integrable (fun y : ℝ × ℝ => i1UDensity x.1 x.2 y.1 y.2 + i1BDensity x.1 x.2 y.1 y.2) i1fDlog2

/-- **H2** (fibre split, with the exchange of `u` and `t` on side A, `SIDE-A.md` lemma UT). -/
def I1H2 : Prop :=
  ∀ᵐ x ∂i1fDlog2, i1fFibre x.1 x.2 = i1fA2 x.1 x.2 + i1fB2 x.1 x.2

/-- **H3** (outer split, generic). -/
def I1H3 : Prop :=
  ∀ (F G : ℝ → ℝ → ℝ) (a b : ℝ), HasIterFP F a → HasIterFP G b →
    Integrable (fun x : ℝ × ℝ => F x.1 x.2 + G x.1 x.2) i1fDlog2 →
    ∫ x, (F x.1 x.2 + G x.1 x.2) ∂i1fDlog2 = a + b

/-- **H4** (side A, `p` step: 279 terms to the table `WA2`, 201 terms). -/
def I1H4 (WA2 : ℝ → ℝ → ℝ) : Prop :=
  ∀ q t : ℝ, 0 < q → 0 < t → HasFP (fun p => i1uF p q t) (WA2 q t)

/-- **H5** (side A, `t` step to `WA3`, 16 terms, and `q` step to the constant). -/
def I1H5 (WA2 : ℝ → ℝ → ℝ) (WA3 : ℝ → ℝ) : Prop :=
  (∀ q : ℝ, 0 < q → HasFP (fun t => WA2 q t) (WA3 q)) ∧
    HasFP WA3 (21 / 2 * zeta5 + 2 * i1fZ2 * zeta3)

/-- **H6** (side A, the swap `S₁` of `t` and `p` at fixed `q`, corner `(t, p) = (∞, 0)`). -/
def I1H6 : Prop :=
  ∃ S₁ : ℝ → ℝ, (∀ᵐ q ∂dlogMeasure,
      FPable (fun p => FP fun t => i1uF p q t) ∧
      (FP fun p => FP fun t => i1uF p q t) - (FP fun t => FP fun p => i1uF p q t) = S₁ q) ∧
    HasFP S₁ (11 / 4 * zeta5 + 3 / 2 * i1fZ2 * zeta3)

/-- **H7** (side B, `t` step: the 29 terms to the table `WB1`). -/
def I1H7 (WB1 : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → ∀ᵐ u ∂dlogMeasure, HasFP (fun t => i1BDensity p q t u) (WB1 p q u)

/-- **H8** (side B, `u` step: principal value at `u = p/q`, table `WB2`). -/
def I1H8 (WB1 : ℝ → ℝ → ℝ → ℝ) (WB2 : ℝ → ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → HasPVFP (fun u => WB1 p q u) (p / q) (WB2 p q)

/-- **H9** (side B, `s` step in both charts, tables `WB3gt`, `WB3lt`). -/
def I1H9 (WB2 : ℝ → ℝ → ℝ) (WB3gt WB3lt : ℝ → ℝ) : Prop :=
  (∀ g : ℝ, 0 < g → HasFP (fun s => i1fKGt WB2 s g) (WB3gt g)) ∧
    ∀ g : ℝ, 0 < g → HasFP (fun s => i1fKLt WB2 s g) (WB3lt g)

/-- **H10** (change of cut from the charts to `(p, q)`; `corr = E₁′ + C₃ + C₄′ + C₆′`, the
diagonal `p = q` and the faces included). -/
def I1H10 (WB2 : ℝ → ℝ → ℝ) (corr : ℝ) : Prop :=
  ∀ bg bl : ℝ, HasIterFP (i1fKGt WB2) bg → HasIterFP (i1fKLt WB2) bl →
    HasIterFP WB2 (bg + bl + corr)

/-- **H11** (constants: the `g` integrals and the two certificates;
`B> + B< + E₁′ + C₆′ = -63/4 ζ₅ + 6 ζ₂ζ₃`, `C₃ + C₄′ = -5/2 ζ₅ - 13/2 ζ₂ζ₃`). -/
def I1H11 (WB3gt WB3lt : ℝ → ℝ) (bGt bLt corr : ℝ) : Prop :=
  HasFP WB3gt bGt ∧ HasFP WB3lt bLt ∧
    bGt + bLt + corr = -73 / 4 * zeta5 - 1 / 2 * i1fZ2 * zeta3

end QED.ThreeLoopE
