/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Number
public import QED.FourLoop.LoopB.VacLabels
public import QED.FourLoop.LoopB.PowerBounds
public import QED.FourLoop.LoopB.ExplicitBounds
public import QED.DimReg.GaussCert.FastLabel
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Joining the certificates and the bounds of the group IV(b)

General statements that lead from the checks of single data files to the conditions of `Solved`,
when only the values of the functions at `d = 4` are used.

* `one`: a label as a combination;
* `Pieces`, `Pieces.Good`, `Pieces.Good.ok`: **a certificate in pieces** gives the conditions
  `Cert.Ok`;
* `BoundBy`, `BoundBy.le`: **the bound of a label** from its certificate;
* `DecayBy`, `DecayBy.le`: **the decay of a label** at a large mass from its certificate.
* `side_re`, `tendsto_side`: a combination of convergent labels with polynomial coefficients has the
  limit `sideLim` at `d = 4`;
* `DecayBy.side`: **the decay of such a combination** at `d = 4` from that of its labels.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop QED.FourLoop.Passage
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (prob baseTable sys labsOk vacNew boundOk certOk)
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims)
open QED.DimReg.GaussCert (PowerCert LabCert NumLab NumOne NumTwo oneOk twoOk FastLab plainF oneOkF
  twoOkF oneDecF)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ}

/-- The function of a label. -/
def one (κ : ℕ) : Side := [(κ, [(0, 0, 1)])]

theorem sideVal_one (I : ℕ → ℂ) (x y : ℂ) (κ : ℕ) : sideVal I x y (one κ) = I κ := by
  simp [one, sideVal, QED.Algebra.RowCert.Poly.eval]

/-- **A certificate in pieces.** The piece `i` has the part `bp i` of the combination and the
functions `j` with `home j = i`. -/
structure Pieces (N : ℕ) where
  P : QED.Algebra.RowCert.Box
  tab : QED.Algebra.RowCert.Tab
  l : ℕ
  σ : Fin l → Fin N
  home : Fin l → ℕ
  g₀ : ℕ
  g : Fin l → ℕ
  bp : ℕ → Side
  m : ℕ
  ρ : ℕ

/-- The certificate. -/
def Pieces.cert (C : Pieces N) (S : Fin N → Side) : Cert N where
  P := C.P
  tab := C.tab
  l := C.l
  σ := C.σ
  g₀ := C.g₀
  g := C.g
  bp := C.bp
  Sp i j := if i = C.home j then S (C.σ j) else []
  m := C.m
  ρ := C.ρ

/-- **The checks of a certificate in pieces.** The field `reduces` follows from the finite checks
of either form: `Checks.reduces` for rows and residues, `reduces_of_tables` for the check by labels;
`reduces_of_pieces` joins separate certificates.
The other fields are small finite checks. -/
structure Pieces.Good (C : Pieces N) (S : Fin N → Side) : Prop where
  reduces : Reduces C.P (sys C.tab) (C.cert S).blocks C.m
  home : ∀ j, C.home j < C.m
  labs : ∀ i < C.m, labsOk ((C.cert S).blocks i) = true
  low : C.P.low C.ρ C.g₀ = true
  order : C.ρ + 4 < C.P.E

theorem flatMap_ite {α : Type*} (l : List α) (h : ℕ) :
    ∀ m, h < m → ((List.range m).flatMap fun i => if i = h then l else []) = l := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
    · rw [ih h1, ite_eq_right (by omega), List.append_nil]
    · rw [ite_eq_left rfl, List.flatMap_eq_nil_iff.2, List.nil_append]
      exact fun i hi => ite_eq_right (List.mem_range.1 hi).ne

/-- **Separate certificates for the pieces** prove the reduction of the whole. They have the same
box and the same relations. A function can occur in several pieces with different numbers `g j`,
because the map `σ` need not be injective. -/
theorem reduces_of_pieces {P : QED.Algebra.RowCert.Box} {T : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (h : ∀ i < m, Reduces P T (fun _ => l i) 1) : Reduces P T l m := by
  intro G hF hG
  have h1 (i : ℕ) : ∃ f : ℕ →₀ Pol2, i < m → (∀ L ∈ f.support, RemS T l m L) ∧
      ∀ (I : ℕ → ℂ) (x y : ℂ), T.Sound G I x y →
        sidesVal P I x y (l i) = y ^ P.E * f.sum fun L p => ev x y p * I L := by
    by_cases hi : i < m
    · obtain ⟨f, h2, h3⟩ := h i hi G hF fun _ _ => hG i hi
      refine ⟨f, fun _ => ⟨fun L hL => ?_, fun I x y hS => by simpa using h3 I x y hS⟩⟩
      exact (h2 L hL).imp id fun ⟨_, _, h4⟩ => ⟨i, hi, h4⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using h1
  classical
  refine ⟨∑ i ∈ Finset.range m, f i, fun L hL => ?_, fun I x y hS => ?_⟩
  · obtain ⟨i, hi, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hL)
    exact (hf i (Finset.mem_range.1 hi)).1 L h2
  · rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; rw [map_add, add_mul]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i (Finset.mem_range.1 hi)).2 I x y hS

/-- **The pieces give the conditions of the certificate.** -/
theorem Pieces.Good.ok {C : Pieces N} {S : Fin N → Side} (h : C.Good S) {b : Side}
    (hb : ((List.range C.m).flatMap C.bp).Perm b) : (C.cert S).Ok S b 0 where
  checks := h.reduces
  splitB := hb
  splitS j := .of_eq (flatMap_ite _ _ _ (h.home j))
  labs := h.labs
  low := h.low
  order := h.order

/-- A sum over the pairs of a function and the order `0`. -/
theorem sum_ord_zero (f : Ord (fun _ : Fin N => 0) → ℝ) : ∑ s, f s = ∑ i, f ⟨i, 0⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_one _

/-! ### Bounds of the labels from their checks -/

/-- **What proves the bound** `B * x ^ (-pw)` of a label near `d = 4`, for `x ≥ 1`: a certificate
for a label without, with one or with two numerators, also in the form of the faster check
(`plainF`, `oneF`, `twoF`); or the known limit `c / x ^ pw` at `d = 4`,
for example that of the start function. -/
inductive BoundBy (κ : ℕ) (B : ℝ) (pw : ℕ) : Prop
  | plain {q Dd : ℕ} {e : LabCert} (h : boundOk q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | one {q Dd : ℕ} {e : NumLab NumOne} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (h : oneOk prob 14 (e.key / 16 ^ 14) q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | two {q Dd : ℕ} {e : NumLab NumTwo} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (h : twoOk prob 14 (e.key / 16 ^ 14) q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | plainF {q Dd : ℕ} {e : FastLab Unit} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (h : plainF prob 14 (e.key / 16 ^ 14) q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | oneF {q Dd : ℕ} {e : FastLab NumOne} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (h : oneOkF prob 14 (e.key / 16 ^ 14) q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | twoF {q Dd : ℕ} {e : FastLab NumTwo} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (h : twoOkF prob 14 (e.key / 16 ^ 14) q Dd e = true) (hκ : e.key = κ)
      (hB : (e.B : ℝ) ≤ B) (hp : e.pw = pw)
  | start {c : ℝ} (h : ∀ x : ℝ, 0 < x →
        Tendsto (fun d => (lab d x κ).re) toFour (𝓝 (c / x ^ pw)))
      (hc : 0 ≤ c) (hB : c < B)

theorem toFour_irr : ∀ᶠ d : ℝ in toFour, QED.DimReg.TwoLoopSESector.Irr d :=
  toFour_dims.mono fun _ hd => irr_of_dims hd

/-- A bound for the power series near `d = 4`, with a real power of `x`. -/
theorem le_of_series_rpow {κ q Dd : ℕ} {A B θ x : ℝ} (hx : 1 ≤ x) (hq : 0 < q) (hq' : q ≤ Dd)
    (hB : A ≤ B) (h : ∃ F : ℝ → ℝ, QED.DimReg.SerLe (2 * q / Dd) F (A * x ^ (-θ)) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → QED.DimReg.TwoLoopSESector.Irr d → 0 < d →
        prob.packVal 14 d x κ = F (d - 4)) :
    ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ B * x ^ (-θ) := by
  obtain ⟨F, hF, hv⟩ := h
  have hD : (0 : ℝ) < Dd := by exact_mod_cast hq.trans_le hq'
  have hr : (0 : ℝ) < 2 * q / Dd := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  filter_upwards [Families.eventually_near (l := toFour) nhdsWithin_le_nhds toFour_irr hr,
    toFour_dims] with d hd h4
  rw [hv d hd.1 hd.2 (by linarith [h4.1]), Complex.ofReal_re]
  exact (hF.le hd.1).trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by linarith) _))

theorem le_of_series {κ q Dd pw : ℕ} {A B x : ℝ} (hx : 1 ≤ x) (hq : 0 < q) (hq' : q ≤ Dd)
    (hB : A ≤ B) (h : ∃ F : ℝ → ℝ,
      QED.DimReg.SerLe (2 * q / Dd) F (A * x ^ (-(pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → QED.DimReg.TwoLoopSESector.Irr d → 0 < d →
        prob.packVal 14 d x κ = F (d - 4)) :
    ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ B * x ^ (-(pw : ℤ)) := by
  refine (le_of_series_rpow hx hq hq' hB h).mono fun d hd => hd.trans_eq ?_
  rw [← Real.rpow_intCast]
  push_cast
  rfl

/-- **The bound**, for each `x ≥ 1` near `d = 4`. For the start function it is not uniform in `x`:
its value is a multiple of `x ^ (2 * d - 12)`, which is larger than `B * x ^ (-4)` for large `x`. -/
theorem BoundBy.le {κ pw : ℕ} {B : ℝ} (h : BoundBy κ B pw) {x : ℝ} (hx : 1 ≤ x) :
    ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ B * x ^ (-(pw : ℤ)) := by
  cases h with
  | plain h hκ hB hp =>
    subst hκ hp
    filter_upwards [Families.eventually_abs_re_le h (l := toFour) nhdsWithin_le_nhds toFour_irr]
      with d hd
    exact (hd x hx).trans (mul_le_mul_of_nonneg_right hB (zpow_nonneg (by linarith) _))
  | one hk hq hq' h hκ hB hp =>
    subst hκ hp
    exact le_of_series hx hq hq' hB ((Families.shell ⟨_, hk⟩).serLe_packVal_one (by norm_num)
      (Families.card_eq ⟨_, hk⟩) (hq.trans_le hq') (by omega) h hx)
  | two hk hq hq' h hκ hB hp =>
    subst hκ hp
    exact le_of_series hx hq hq' hB ((Families.shell ⟨_, hk⟩).serLe_packVal_two (by norm_num)
      (Families.card_eq ⟨_, hk⟩) (hq.trans_le hq') (by omega) h hx)
  | plainF hk hq hq' h hκ hB hp =>
    subst hκ hp
    exact le_of_series hx hq hq' hB ((Families.shell ⟨_, hk⟩).serLe_packVal_plainF (by norm_num)
      (Families.card_eq ⟨_, hk⟩) (hq.trans_le hq') (by omega) h hx)
  | oneF hk hq hq' h hκ hB hp =>
    subst hκ hp
    exact le_of_series hx hq hq' hB ((Families.shell ⟨_, hk⟩).serLe_packVal_oneF (by norm_num)
      (Families.card_eq ⟨_, hk⟩) (hq.trans_le hq') (by omega) h hx)
  | twoF hk hq hq' h hκ hB hp =>
    subst hκ hp
    exact le_of_series hx hq hq' hB ((Families.shell ⟨_, hk⟩).serLe_packVal_twoF (by norm_num)
      (Families.card_eq ⟨_, hk⟩) (hq.trans_le hq') (by omega) h hx)
  | start h hc hB =>
    have h0 : 0 < x := by linarith
    refine ((h x h0).abs.eventually_lt_const ?_).mono fun d hd => le_of_lt hd
    rw [abs_of_nonneg (by positivity), _root_.zpow_neg, ← div_eq_mul_inv, zpow_natCast]
    exact div_lt_div_of_pos_right hB (by positivity)

/-- The bound of the label `vacNew`. -/
theorem BoundBy.vacNew {B : ℝ} (hB : 1 / 16 < B) : BoundBy vacNew B 4 :=
  .start (c := 1 / 16) (fun x hx => by
    have h := (Families.tendsto_vacNew hx).comp (tendsto_single (y := x))
    rwa [← div_div] at h) (by norm_num) hB

theorem BoundBy.nonneg {κ pw : ℕ} {B : ℝ} (h : BoundBy κ B pw) : 0 ≤ B := by
  cases h with
  | plain _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | one _ _ _ _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | two _ _ _ _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | plainF _ _ _ _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | oneF _ _ _ _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | twoF _ _ _ _ _ hB _ => exact (Nat.cast_nonneg _).trans hB
  | start _ hc hB => linarith

/-- **What proves the decay** `x ^ (-θ)` of a label with some constant: a certificate with real
exponents for a label without numerators, an explicit bound, or a certificate with the power
`pw / pd` for a label with one numerator. -/
inductive DecayBy (κ : ℕ) (θ : ℝ) : Prop
  | cert {e : PowerCert} (h : certOk e = true) (hκ : e.key = κ) (hθ : θ ≤ e.theta 11)
  | bound {B : ℝ} {pw : ℕ} (h : BoundBy κ B pw) (hθ : θ ≤ pw)
  | one {q Dd pd : ℕ} {e : FastLab NumOne} (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd)
      (hd : 0 < pd) (h : oneDecF prob 14 (e.key / 16 ^ 14) q Dd pd e = true) (hκ : e.key = κ)
      (hθ : θ ≤ (e.pw : ℝ) / pd)

theorem DecayBy.le {κ : ℕ} {θ : ℝ} (h : DecayBy κ θ) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ C * x ^ (-θ) := by
  cases h with
  | @cert e h hκ hθ =>
    subst hκ
    obtain ⟨δ, hδ, C, hC, h1⟩ := Families.exists_le_of_certs (T := [e]) (by simpa using h)
    refine ⟨C, fun x hx => ?_⟩
    filter_upwards [Families.eventually_near (l := toFour) nhdsWithin_le_nhds toFour_irr hδ]
      with d hd
    obtain ⟨v, hv, h0, h2⟩ := h1 e (List.mem_singleton.2 rfl) d hd.2 hd.1 x hx
    rw [hv, Complex.ofReal_re, abs_of_nonneg h0]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hθ)) hC)
  | @bound B pw h hθ =>
    refine ⟨B, fun x hx => (h.le hx).mono fun d hd => hd.trans ?_⟩
    rw [← Real.rpow_intCast]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hθ)) h.nonneg
  | @one q Dd pd e hk hq hq' hd h hκ hθ =>
    subst hκ
    refine ⟨e.B, fun x hx => (le_of_series_rpow hx hq hq' le_rfl
      ((Families.shell ⟨_, hk⟩).serLe_packVal_oneDecF (by norm_num) (Families.card_eq ⟨_, hk⟩) hd
        (hq.trans_le hq') (by omega) h hx)).mono fun d hd => hd.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hθ)) (Nat.cast_nonneg _)

/-! ### Combinations of labels with polynomial coefficients -/

/-- The value of a polynomial at real arguments is real. -/
theorem eval_ofReal (x y : ℝ) (p : Poly) :
    Poly.eval (x : ℂ) (y : ℂ) p = ((Poly.eval x y p : ℝ) : ℂ) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons u p ih =>
    simp only [Poly.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    rfl

/-- The real part of a combination is the combination of the real parts. -/
theorem side_re (I : ℕ → ℂ) (x d : ℝ) (S : Side) : (sideVal I x ((d : ℂ) - 4) S).re =
    (S.map fun u => Poly.eval x (d - 4) u.2 * (I u.1).re).sum := by
  induction S with
  | nil => simp [sideVal]
  | cons u S ih =>
    have h : ((d : ℂ) - 4) = ((d - 4 : ℝ) : ℂ) := by push_cast; rfl
    simp only [sideVal, List.map_cons, List.sum_cons, Complex.add_re] at ih ⊢
    rw [ih, h, eval_ofReal, Complex.re_ofReal_mul]

theorem continuous_eval (x : ℝ) (p : Poly) : Continuous fun y : ℝ => Poly.eval x y p := by
  induction p with
  | nil => simpa [Poly.eval] using continuous_const
  | cons u p ih =>
    simp only [Poly.eval, List.map_cons, List.sum_cons] at ih ⊢
    fun_prop

/-- The check that a label converges. -/
def Conv (κ : ℕ) : Prop := κ / 16 ^ 14 < 8 ∧ prob.packConv 14 baseTable κ = true

/-- The value of a label at `d = 4`. -/
def labVal (x : ℝ) (κ : ℕ) : ℝ := limUnder toFour fun d => (lab d x κ).re

/-- The value of a combination at `d = 4`. -/
def sideLim (x : ℝ) (S : Side) : ℝ := (S.map fun u => Poly.eval x 0 u.2 * labVal x u.1).sum

theorem tendsto_labVal {κ : ℕ} (h : Conv κ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d => (lab d x κ).re) toFour (𝓝 (labVal x κ)) := by
  obtain ⟨H, -, h1⟩ := Families.limit_conv h.1 h.2 (l := toFour) nhdsWithin_le_nhds toFour_irr
  have h2 := (h1 x hx).1.comp (tendsto_single (y := x))
  simp only [Function.comp_def] at h2
  exact tendsto_nhds_limUnder ⟨_, (Complex.continuous_re.tendsto (H x)).comp h2⟩

/-- **A combination of convergent labels has a limit at `d = 4`.** -/
theorem tendsto_side {S : Side} (h : ∀ u ∈ S, Conv u.1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d : ℝ => (sideVal (lab d x) x ((d : ℂ) - 4) S).re) toFour
      (𝓝 (sideLim x S)) := by
  simp only [side_re]
  unfold sideLim
  induction S with
  | nil => simp
  | cons u S ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Tendsto.add (Tendsto.mul ?_ (tendsto_labVal (h u List.mem_cons_self) hx))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h1 : Tendsto (fun d : ℝ => d - 4) toFour (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' (4 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact ((continuous_eval x u.2).tendsto 0).comp h1

/-- The value of a label with a known limit. -/
theorem labVal_eq {κ : ℕ} {x v : ℝ} (h : Tendsto (fun d => (lab d x κ).re) toFour (𝓝 v)) :
    labVal x κ = v := h.limUnder_eq

/-- The value of the start function. -/
theorem labVal_vacNew {x : ℝ} (hx : 0 < x) : labVal x vacNew = 1 / (16 * x ^ 4) :=
  ((Families.tendsto_vacNew hx).comp (tendsto_single (y := x))).limUnder_eq

theorem exists_eval_le {p : Poly} {a : ℝ} (h : ∀ t ∈ p, t.2.1 = 0 → (t.1 : ℝ) ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |Poly.eval x 0 p| ≤ C * x ^ a := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun x _ => by simp [Poly.eval]⟩
  | cons t p ih =>
    obtain ⟨C, hC, h1⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨|(t.2.2 : ℝ)| + C, by positivity, fun x hx => ?_⟩
    have h2 := h1 x hx
    have h0 : 0 ≤ x := by linarith
    simp only [Poly.eval, List.map_cons, List.sum_cons] at h2 ⊢
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ h2
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases h3 : t.2.1 = 0
    · rw [h3, pow_zero, mul_one, abs_of_nonneg (pow_nonneg h0 _), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx (h t List.mem_cons_self h3)
    · rw [zero_pow h3, mul_zero, abs_zero]
      exact Real.rpow_nonneg h0 _

theorem DecayBy.labVal {κ : ℕ} {θ : ℝ} (h : DecayBy κ θ) (hc : Conv κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ C * x ^ (-θ) := by
  obtain ⟨C, hC⟩ := h.le
  have h1 (x : ℝ) (hx : 1 ≤ x) : |NumberB.labVal x κ| ≤ C * x ^ (-θ) :=
    le_of_tendsto (tendsto_labVal hc (by linarith)).abs (hC x hx)
  have h2 := (abs_nonneg _).trans (h1 1 le_rfl)
  rw [Real.one_rpow, mul_one] at h2
  exact ⟨C, h2, h1⟩

/-- **The decay of a combination** from that of its labels. A term `x ^ i` of a coefficient takes
away `i` from the exponent; terms with a factor `d - 4` do not count. -/
theorem DecayBy.side {S : Side} {θ : ℕ → ℝ} {τ : ℝ} (hc : ∀ u ∈ S, Conv u.1)
    (h : ∀ u ∈ S, DecayBy u.1 (θ u.1))
    (hτ : ∀ u ∈ S, ∀ t ∈ u.2, t.2.1 = 0 → τ + t.1 ≤ θ u.1) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |sideLim x S| ≤ C * x ^ (-τ) := by
  induction S with
  | nil => exact ⟨0, fun x _ => by simp [sideLim]⟩
  | cons u S ih =>
    obtain ⟨C, hC⟩ := ih (fun w hw => hc w (List.mem_cons_of_mem _ hw))
      (fun w hw => h w (List.mem_cons_of_mem _ hw)) fun w hw => hτ w (List.mem_cons_of_mem _ hw)
    obtain ⟨A, hA, h1⟩ := (h u List.mem_cons_self).labVal (hc u List.mem_cons_self)
    obtain ⟨B, hB, h2⟩ := exists_eval_le (p := u.2) (a := θ u.1 - τ) fun t ht h0 => by
      linarith [hτ u List.mem_cons_self t ht h0]
    refine ⟨B * A + C, fun x hx => ?_⟩
    have h0 : 0 < x := by linarith
    have h3 := hC x hx
    unfold sideLim at h3 ⊢
    rw [List.map_cons, List.sum_cons, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    calc _ ≤ B * x ^ (θ u.1 - τ) * (A * x ^ (-θ u.1)) := by
          gcongr
          exacts [h2 x hx, h1 x hx]
      _ = B * A * x ^ (-τ) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add h0]
          congr 2
          ring

end QED.FourLoop.LoopB.NumberB

end

end
