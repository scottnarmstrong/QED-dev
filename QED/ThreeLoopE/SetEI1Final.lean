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
* side A, order `u, p, t, q`: `I1H4` (`p`), `I1H5` (`t`, `q`), `I1H6` (the swap `S₁` of
  `t` and `p`);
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

/-- **H2** (fibre split, with the exchange of `u` and `t` on side A, `SIDE-A.md` lemma UT).
`FP` and `i1fPVFP` are `0` where no finite part exists; a proof of `H2` therefore has to show that
the finite parts exist for almost every `(p, q)`, which is true (a1gaps/PROOF2.md §3). -/
def I1H2 : Prop :=
  ∀ᵐ x ∂i1fDlog2, i1fFibre x.1 x.2 = i1fA2 x.1 x.2 + i1fB2 x.1 x.2

/-- **H3** (outer split, generic). -/
def I1H3 : Prop :=
  ∀ (F G : ℝ → ℝ → ℝ) (a b : ℝ), HasIterFP F a → HasIterFP G b →
    Integrable (fun x : ℝ × ℝ => F x.1 x.2 + G x.1 x.2) i1fDlog2 →
    ∫ x, (F x.1 x.2 + G x.1 x.2) ∂i1fDlog2 = a + b

/-- **H4** (side A, `p` step: 279 terms to the table `WA2`, 201 terms), for almost every
`(q, t)`. -/
def I1H4 (WA2 : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂i1fDlog2, HasFP (fun p => i1uF p x.1 x.2) (WA2 x.1 x.2)

/-- **H5** (side A, `t` step to `WA3`, 16 terms, and `q` step to the constant). -/
def I1H5 (WA2 : ℝ → ℝ → ℝ) (WA3 : ℝ → ℝ) : Prop :=
  (∀ᵐ q ∂dlogMeasure, HasFP (fun t => WA2 q t) (WA3 q)) ∧
    HasFP WA3 (21 / 2 * zeta5 + 2 * i1fZ2 * zeta3)

/-- **H6** (side A, the swap `S₁` of `t` and `p` at fixed `q`, corner `(t, p) = (∞, 0)`). -/
def I1H6 : Prop :=
  ∃ S₁ : ℝ → ℝ, (∀ᵐ q ∂dlogMeasure,
      FPable (fun p => FP fun t => i1uF p q t) ∧
      (FP fun p => FP fun t => i1uF p q t) - (FP fun t => FP fun p => i1uF p q t) = S₁ q) ∧
    HasFP S₁ (11 / 4 * zeta5 + 3 / 2 * i1fZ2 * zeta3)

/-- **H7** (side B, `t` step: the 29 terms to the table `WB1`), for almost every `(p, q)`
and `u`. -/
def I1H7 (WB1 : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂i1fDlog2, ∀ᵐ u ∂dlogMeasure,
    HasFP (fun t => i1BDensity x.1 x.2 t u) (WB1 x.1 x.2 u)

/-- **H8** (side B, `u` step: principal value at `u = p/q`, table `WB2`), for almost every
`(p, q)`. -/
def I1H8 (WB1 : ℝ → ℝ → ℝ → ℝ) (WB2 : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂i1fDlog2, HasPVFP (fun u => WB1 x.1 x.2 u) (x.1 / x.2) (WB2 x.1 x.2)

/-- **H9** (side B, `s` step in both charts, tables `WB3gt`, `WB3lt`). -/
def I1H9 (WB2 : ℝ → ℝ → ℝ) (WB3gt WB3lt : ℝ → ℝ) : Prop :=
  (∀ᵐ g ∂dlogMeasure, HasFP (fun s => i1fKGt WB2 s g) (WB3gt g)) ∧
    ∀ᵐ g ∂dlogMeasure, HasFP (fun s => i1fKLt WB2 s g) (WB3lt g)

/-- **H10** (change of cut from the charts to `(p, q)`; `corr = E₁′ + C₃ + C₄′ + C₆′`, the
diagonal `p = q` and the faces included). The premise on the finite part in `p` says in particular
that `WB2` is integrable at the diagonal; `i1f_sideB_fpable` derives it from `H1`, `H2`, `H6`,
`H7`, `H8`. -/
def I1H10 (WB2 : ℝ → ℝ → ℝ) (corr : ℝ) : Prop :=
  (∀ᵐ q ∂dlogMeasure, FPable fun p => WB2 p q) →
    ∀ bg bl : ℝ, HasIterFP (i1fKGt WB2) bg → HasIterFP (i1fKLt WB2) bl →
      HasIterFP WB2 (bg + bl + corr)

/-- **H11** (constants: the `g` integrals and the two certificates;
`B> + B< + E₁′ + C₆′ = -63/4 ζ₅ + 6 ζ₂ζ₃`, `C₃ + C₄′ = -5/2 ζ₅ - 13/2 ζ₂ζ₃`). -/
def I1H11 (WB3gt WB3lt : ℝ → ℝ) (bGt bLt corr : ℝ) : Prop :=
  HasFP WB3gt bGt ∧ HasFP WB3lt bLt ∧
    bGt + bLt + corr = -73 / 4 * zeta5 - 1 / 2 * i1fZ2 * zeta3

/-! ### Glue -/

theorem i1f_hasPVFP_congr_ae {φ ψ : ℝ → ℝ} {a v : ℝ} (h : HasPVFP φ a v)
    (e : φ =ᵐ[dlogMeasure] ψ) : HasPVFP ψ a v := by
  obtain ⟨c, hc, hl⟩ := h
  refine ⟨c, fun ε hε => (hc ε hε).congr_ae ?_, hl⟩
  filter_upwards [e] with u hu
  simp only [pvCut, hu]

theorem i1f_hasPVFP_unique {φ : ℝ → ℝ} {a v w : ℝ} (h : HasPVFP φ a v) (h' : HasPVFP φ a w) :
    v = w := by
  obtain ⟨c, hc, hl⟩ := h
  obtain ⟨c', hc', hl'⟩ := h'
  have e : c =ᶠ[𝓝[>] 0] c' :=
    eventually_mem_nhdsWithin.mono fun ε hε => (hc ε hε).unique (hc' ε hε)
  exact tendsto_nhds_unique (hl.congr' e) hl'

theorem i1fPVFP_eq {φ : ℝ → ℝ} {a v : ℝ} (h : HasPVFP φ a v) : i1fPVFP φ a = v := by
  have hv : ∃ v, HasPVFP φ a v := ⟨v, h⟩
  rw [i1fPVFP, dite_eq_left hv]
  exact i1f_hasPVFP_unique hv.choose_spec h

theorem i1f_hasIterFP_congr_ae {F G : ℝ → ℝ → ℝ} {a : ℝ} (h : HasIterFP F a)
    (e : ∀ᵐ x ∂i1fDlog2, F x.1 x.2 = G x.1 x.2) : HasIterFP G a := by
  obtain ⟨H, hH, ha⟩ := h
  have e' : ∀ᵐ z ∂i1fDlog2, F z.2 z.1 = G z.2 z.1 :=
    (Measure.measurePreserving_swap (μ := dlogMeasure)
      (ν := dlogMeasure)).quasiMeasurePreserving.ae e
  refine ⟨H, ?_, ha⟩
  filter_upwards [hH, Measure.ae_ae_of_ae_prod e'] with y hy hy'
  exact hy.congr_ae hy'

/-- Side A from `H4`, `H5`, `H6`. -/
theorem i1f_sideA {WA2 : ℝ → ℝ → ℝ} {WA3 : ℝ → ℝ} (h4 : I1H4 WA2) (h5 : I1H5 WA2 WA3)
    (h6 : I1H6) :
    HasIterFP i1fA2 (21 / 2 * zeta5 + 2 * i1fZ2 * zeta3 +
      (11 / 4 * zeta5 + 3 / 2 * i1fZ2 * zeta3)) := by
  obtain ⟨S₁, hS, hS₁⟩ := h6
  refine ⟨fun q => FP fun p => i1fA2 p q, hS.mono fun q hq => hq.1.hasFP, ?_⟩
  refine (h5.2.add hS₁).congr_ae ?_
  filter_upwards [hS, h5.1, Measure.ae_ae_of_ae_prod h4] with q hq h5q h4q
  have h3 : (FP fun t => FP fun p => i1uF p q t) = WA3 q :=
    (h5q.congr_ae (h4q.mono fun t ht => ht.fp_eq.symm)).fp_eq
  simp only [i1fA2]
  linarith [hq.2]

/-- The table `WB2` is side B, from `H7` and `H8`. -/
theorem i1f_sideB_eq {WB1 : ℝ → ℝ → ℝ → ℝ} {WB2 : ℝ → ℝ → ℝ} (h7 : I1H7 WB1)
    (h8 : I1H8 WB1 WB2) : ∀ᵐ x ∂i1fDlog2, WB2 x.1 x.2 = i1fB2 x.1 x.2 := by
  filter_upwards [h7, h8] with x hx7 hx8
  refine (i1fPVFP_eq (i1f_hasPVFP_congr_ae hx8 ?_)).symm
  filter_upwards [hx7] with u hu
  exact hu.fp_eq.symm

/-- The premise of `H10`: the sum of the two sides is integrable in `p` for almost every `q`, and
side A has a finite part. -/
theorem i1f_sideB_fpable {WB2 : ℝ → ℝ → ℝ} (h1 : I1H1) (h2 : I1H2) (h6 : I1H6)
    (hB : ∀ᵐ x ∂i1fDlog2, WB2 x.1 x.2 = i1fB2 x.1 x.2) :
    ∀ᵐ q ∂dlogMeasure, FPable fun p => WB2 p q := by
  obtain ⟨_, hS, _⟩ := h6
  have sw := (Measure.measurePreserving_swap (μ := dlogMeasure)
    (ν := dlogMeasure)).quasiMeasurePreserving
  have hi : Integrable (fun x : ℝ × ℝ => i1fA2 x.1 x.2 + i1fB2 x.1 x.2) i1fDlog2 :=
    h1.1.congr h2
  filter_upwards [hS, hi.swap.prod_right_ae, Measure.ae_ae_of_ae_prod (sw.ae hB)] with q hA hq hB
  obtain ⟨c, P, Q, h3, -⟩ := hA.1
  refine ⟨_, -P, -Q, ?_, rfl⟩
  refine (hq.sub h3).congr ?_
  filter_upwards [hB] with p hp
  have e : logTail (-P) (-Q) p = -logTail P Q p := by
    unfold logTail
    split_ifs <;> simp
  simp only [Prod.swap, Function.comp_apply, Pi.sub_apply] at hp ⊢
  rw [hp, e, i1fA2]
  ring

/-- Side B from `H7` to `H11`. -/
theorem i1f_sideB {WB1 : ℝ → ℝ → ℝ → ℝ} {WB2 : ℝ → ℝ → ℝ} {WB3gt WB3lt : ℝ → ℝ}
    {bGt bLt corr : ℝ} (h7 : I1H7 WB1) (h8 : I1H8 WB1 WB2) (h9 : I1H9 WB2 WB3gt WB3lt)
    (h10 : I1H10 WB2 corr) (h11 : I1H11 WB3gt WB3lt bGt bLt corr)
    (hf : ∀ᵐ q ∂dlogMeasure, FPable fun p => WB2 p q) :
    HasIterFP i1fB2 (bGt + bLt + corr) := by
  have hg : HasIterFP (i1fKGt WB2) bGt := ⟨WB3gt, h9.1, h11.1⟩
  have hl : HasIterFP (i1fKLt WB2) bLt := ⟨WB3lt, h9.2, h11.2.1⟩
  exact i1f_hasIterFP_congr_ae (h10 hf _ _ hg hl) (i1f_sideB_eq h7 h8)

/-- **The first set (e) master, conditionally on `I1H1` to `I1H11`.** -/
theorem i1PInt_zero_of_hyps {WA2 : ℝ → ℝ → ℝ} {WA3 : ℝ → ℝ} {WB1 : ℝ → ℝ → ℝ → ℝ}
    {WB2 : ℝ → ℝ → ℝ} {WB3gt WB3lt : ℝ → ℝ} {bGt bLt corr : ℝ}
    (h1 : I1H1) (h2 : I1H2) (h3 : I1H3) (h4 : I1H4 WA2) (h5 : I1H5 WA2 WA3) (h6 : I1H6)
    (h7 : I1H7 WB1) (h8 : I1H8 WB1 WB2) (h9 : I1H9 WB2 WB3gt WB3lt) (h10 : I1H10 WB2 corr)
    (h11 : I1H11 WB3gt WB3lt bGt bLt corr) :
    i1PInt 0 = setELaurentI1 0 := by
  have hint : Integrable (fun x : ℝ × ℝ => i1fA2 x.1 x.2 + i1fB2 x.1 x.2) i1fDlog2 :=
    h1.1.congr h2
  have hs := h3 _ _ _ _ (i1f_sideA h4 h5 h6) (i1f_sideB h7 h8 h9 h10 h11
    (i1f_sideB_fpable h1 h2 h6 (i1f_sideB_eq h7 h8))) hint
  have hJ : (∫ z in i1PositiveOrthant 4, i1J3 (i1UnitElectronSection z)) =
      21 / 2 * zeta5 + 2 * i1fZ2 * zeta3 + (11 / 4 * zeta5 + 3 / 2 * i1fZ2 * zeta3) +
        (-73 / 4 * zeta5 - 1 / 2 * i1fZ2 * zeta3) := by
    rw [h1.2.1, integral_congr_ae h2, hs, h11.2.2]
  rw [i1PInt_zero_eq_neg_integral_i1J3, hJ, setELaurentI1, i1fZ2]
  push_cast
  ring

end QED.ThreeLoopE
