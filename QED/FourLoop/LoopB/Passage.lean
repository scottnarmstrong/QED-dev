/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Combination
public import QED.FourLoop.LoopB.Certificate
public import QED.FourLoop.LoopB.Slopes
public import QED.FourLoop.Passage.Orders
import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Groups with a closed electron loop: from certificates to a system near `d = 4`

The labels are those of the eight families, with the values `lab d x`; here `x` is the square of the
mass in the closed loop. The functions `fam` are combinations of labels with polynomials in `x` and
`d - 4` as coefficients, divided by powers of `d - 4`. There are no other denominators, so the
functions are defined for every `x > 0`.

* `Cert`, `Cert.Ok`: a certificate for one combination of labels, with the statement `Reduces` in
  the place of its rows;
* `Red`, `Red.Passed`: the data of the reduction, a certificate for the derivative of each function
  and one for the target at `x = 1`, and their finite checks;
* `Cert.Ok.tendsto_one`: a combination of labels at `x = 1` as a row applied to the functions;
* `Red.Passed.system`: the functions satisfy a system with a small remainder, in the form
  `SystemTo`; `Red.Passed.target`: the target is a row applied to them, up to a small remainder.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims Near Small)
open QED.FourLoop.LoopB.Families (prob Lab sys OpOne OpFree labsOk labsOk_sound fitsAt_of
  RemLab remLab_of_lab packPole packPole_at zeroLab_eq slopeSide seedsOk hasDerivAt_sideVal)

/-- The values of the labels. -/
noncomputable abbrev lab (d x : ℝ) : ℕ → ℂ := prob.packVal 14 d x

/-- **The functions of the family**: a combination `S i` of labels, with polynomials in `x` and
`d - 4` as coefficients, divided by a power of `d - 4`. No other denominators are allowed, so that
the functions exist at every `x > 0`. -/
noncomputable def fam {N : ℕ} (S : Fin N → Side) (k : Fin N → ℕ) (d x : ℝ) (i : Fin N) : ℝ :=
  (sideVal (lab d x) x ((d : ℂ) - 4) (S i)).re / (d - 4) ^ k i

/-- The labels of the remainder of a certificate satisfy the hypothesis `RemLab` of the bound for
the poles at `d = 4`, for every form of the check. -/
theorem remLab_of_remS {tab : Tab} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (hT : ∀ o κ, tab.cond o κ = true → RemLab κ) (hl : ∀ i < m, labsOk (l i) = true) {L : ℕ}
    (hL : RemS (sys tab) l m L) : RemLab L := by
  rcases hL with ⟨o, ho, -⟩ | ⟨i, hi, b, hb, u, hu, rfl⟩
  · exact hT _ _ ho
  · exact remLab_of_lab (labsOk_sound (hl i hi) hb hu)

/-- **The data of one certificate.** It uses the table `tab` of relations, and reduces a combination
to the functions with the numbers `σ i`. The polynomials are read off from the numbers `g₀` and
`g i`. The certificate has `m` pieces with the parts `bp`, `Sp` of the combinations. The rows of
the pieces are no part of the data, because only the statement `Reduces` is used, which every form
of the check proves. The common denominator has at `d = 4` a zero of the order `ρ`. -/
structure Cert (N : ℕ) where
  P : QED.Algebra.RowCert.Box
  tab : Tab
  l : ℕ
  σ : Fin l → Fin N
  g₀ : ℕ
  g : Fin l → ℕ
  bp : ℕ → Side
  Sp : ℕ → Fin l → Side
  m : ℕ
  ρ : ℕ

variable {N : ℕ}

/-- The blocks of the pieces. -/
def Cert.blocks (C : Cert N) (i : ℕ) : List (ℕ × Side) := blocksOf C.g₀ (C.bp i) C.g (C.Sp i)

/-- **The conditions of one certificate**, for the combination `b`, the functions `S`, and a
relation that is divided by `(d - 4) ^ κ` afterwards. `checks` follows from the finite checks of the
rows, for example by `Checks.reduces`; the other conditions are finite checks. -/
structure Cert.Ok (C : Cert N) (S : Fin N → Side) (b : Side) (κ : ℕ) : Prop where
  checks : Reduces C.P (sys C.tab) C.blocks C.m
  splitB : ((List.range C.m).flatMap C.bp).Perm b
  splitS : ∀ j, ((List.range C.m).flatMap fun i => C.Sp i j).Perm (S (C.σ j))
  labs : ∀ i < C.m, labsOk (C.blocks i) = true
  low : C.P.low C.ρ C.g₀ = true
  order : C.ρ + κ + 4 < C.P.E

theorem Cert.Ok.combOk {C : Cert N} {S : Fin N → Side} {b : Side} {κ : ℕ} (h : C.Ok S b κ)
    (hF : C.tab.All (OpFitsAt (16 ^ 14) C.P Lab)) :
    CombOk C.P (sys C.tab) Lab C.g₀ b C.g (fun j => S (C.σ j)) C.bp C.Sp C.m C.ρ κ 4 where
  checks := h.checks
  fits := fitsAt_of hF
  splitB := h.splitB
  splitS := h.splitS
  blocks i hi _ hc _ hu := labsOk_sound (h.labs i hi) hc hu
  low := h.low
  order := h.order

/-- The coefficient of the function `j` that the certificate `C` gives, for `b / (d - 4) ^ κ`. -/
noncomputable def Cert.coeff (C : Cert N) (k : Fin N → ℕ) (κ : ℕ) (d x : ℝ) (j : Fin N) : ℝ :=
  -(∑ i, if C.σ i = j then ev x (d - 4) (C.P.pol (C.g i)) else 0) / ev x (d - 4) (C.P.pol C.g₀) *
    (d - 4) ^ k j / (d - 4) ^ κ

/-- **The data of the reduction.** `S i / (d - 4) ^ k i` are the functions, and the
certificate `row i` is for the derivative `slopeSide (S i)`. `tgt` is the target at `x = 1`,
with the factor `h d` and the certificate `one`. The finite set `bad` contains the points where a
certificate cannot be used at `d = 4` or where the system is singular there. -/
structure Red (N : ℕ) where
  S : Fin N → Side
  k : Fin N → ℕ
  row : Fin N → Cert N
  tgt : Side
  h : ℝ → ℝ
  h₀ : ℝ
  one : Cert N
  bad : Finset ℝ

/-- The row of the target, for each `d`. -/
noncomputable def Red.tar (D : Red N) (d : ℝ) (j : Fin N) : ℝ := D.h d * D.one.coeff D.k 0 d 1 j

/-- The matrix of the system, for each `d`. -/
noncomputable def Red.sys (D : Red N) (d x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => (D.row i).coeff D.k (D.k i) d x j

/-- The remainder of the system. -/
noncomputable def Red.rem (D : Red N) (d x : ℝ) (i : Fin N) : ℝ :=
  (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (D.S i))).re / (d - 4) ^ D.k i -
    ∑ j, (D.row i).coeff D.k (D.k i) d x j * fam D.S D.k d x j

/-- **The finite checks of the reduction**, for a target `T`. -/
structure Red.Passed (D : Red N) (T : ℝ → ℝ) : Prop where
  /-- The labels of the functions belong to the eight families. -/
  seeds : ∀ i, seedsOk (D.S i) = true
  /-- The tables of the certificates of the system. The other checks depend on the order in
  `d - 4` and are in `Orders.Passed`. -/
  rowTab : ∀ i, (D.row i).tab.All (OpFree (D.row i).P)
  rowLead : ∀ i, ∀ x : ℝ, 0 < x → x ∉ D.bad →
    (((D.row i).P.pol (D.row i).g₀).coeff (D.row i).ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0
  /-- The certificate of the target, at `x = 1` only. -/
  one : D.one.Ok D.S D.tgt 0
  oneTab : D.one.tab.All (OpOne D.one.P)
  oneLead : ((D.one.P.pol D.one.g₀).coeff D.one.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0
  /-- The table of the target. -/
  table : ∀ d ∈ Dims, T d = D.h d * (sideVal (lab d 1) 1 ((d : ℂ) - 4) D.tgt).re
  factor : Tendsto D.h toFour (𝓝 D.h₀)

theorem ev_real (x y : ℝ) (p : Pol2) : ev (x : ℂ) (y : ℂ) p = ((ev x y p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb, Complex.ofReal_add]
  | monomial n a =>
    rw [ev_monomial, ev_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    have h := Polynomial.hom_eval₂ a (Int.castRingHom ℝ) Complex.ofRealHom x
    rw [RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at h
    exact h.symm

theorem tendsto_y (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ) - 4) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (QED.FourLoop.SetThree.Num.tendsto_sub_four x₀)
  simpa [Function.comp_def] using h

/-- The real part of the relation of one certificate. -/
theorem re_relation (C : Cert N) (S : Fin N → Side) (k : Fin N → ℕ) (b : Side) (κ : ℕ) {d : ℝ}
    (hd : d - 4 ≠ 0) (x : ℝ) :
    ((sideVal (lab d x) x ((d : ℂ) - 4) b + ∑ i, ev (x : ℂ) ((d : ℂ) - 4) (C.P.pol (C.g i)) /
      ev (x : ℂ) ((d : ℂ) - 4) (C.P.pol C.g₀) * sideVal (lab d x) x ((d : ℂ) - 4) (S (C.σ i))) /
        ((d : ℂ) - 4) ^ κ).re =
      (sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
        ∑ i, C.coeff k κ d x i * fam S k d x i := by
  have e1 : ((d : ℂ) - 4) = ((d - 4 : ℝ) : ℂ) := by push_cast; ring
  have e2 (i : Fin C.l) : ev (x : ℂ) ((d : ℂ) - 4) (C.P.pol (C.g i)) /
      ev (x : ℂ) ((d : ℂ) - 4) (C.P.pol C.g₀) =
        ((ev x (d - 4) (C.P.pol (C.g i)) / ev x (d - 4) (C.P.pol C.g₀) : ℝ) : ℂ) := by
    rw [e1, ev_real, ev_real, Complex.ofReal_div]
  have h2 := pow_ne_zero κ hd
  have e3 (j : Fin N) : C.coeff k κ d x j * fam S k d x j =
      ∑ i, if C.σ i = j then -(ev x (d - 4) (C.P.pol (C.g i)) / ev x (d - 4) (C.P.pol C.g₀) *
        (sideVal (lab d x) x ((d : ℂ) - 4) (S j)).re) / (d - 4) ^ κ else 0 := by
    have h1 := pow_ne_zero (k j) hd
    rw [Cert.coeff, fam, show ∀ a b c u v w : ℝ, -a / b * u / v * (c / w) =
      a * (-(c * u) / (b * v * w)) by intros; ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · field_simp
    · rw [zero_mul]
  simp only [e2, e3]
  rw [show ((d : ℂ) - 4) ^ κ = (((d - 4) ^ κ : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
    Complex.add_re, Complex.re_sum, add_div, Finset.sum_comm]
  refine (sub_neg_eq_add _ _).symm.trans (congrArg (fun z =>
    (sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ κ - z) ?_)
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Complex.re_ofReal_mul, neg_div]

/-- One row of the system, divided by a power `κ` of `d - 4`. -/
theorem Red.Passed.small {D : Red N} {T : ℝ → ℝ} (h : D.Passed T) (i : Fin N) {κ : ℕ}
    (hC : (D.row i).Ok D.S (slopeSide (D.S i)) κ) :
    Small D.bad fun d x =>
      (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (D.S i))).re / (d - 4) ^ κ -
        ∑ j, (D.row i).coeff D.k κ d x j * fam D.S D.k d x j := by
  intro x₀ h0 h1
  have hA := h.rowTab i
  have hpos := QED.FourLoop.SetThree.Num.toFour_pos x₀
  have h2 := (hC.combOk (hA.imp fun _ _ h => h.1)).tendsto (l := toFour ×ˢ 𝓝 x₀)
    (I := fun p => lab p.1 p.2) (x := fun p => (p.2 : ℂ)) (y := fun p => (p.1 : ℂ) - 4)
    (x₀ := (x₀ : ℂ)) (by
      filter_upwards [toFour_dims.prod_mk (lt_mem_nhds h0)] with p hp
      exact Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ (irr_of_dims hp.1)
        (zero_lt_four.trans hp.1.1) hp.2) fun L hL hz =>
          zeroLab_eq (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2 hL hz)
    ((Complex.continuous_ofReal.tendsto x₀).comp tendsto_snd) (tendsto_y x₀)
    (hpos.mono fun p hp => by exact_mod_cast hp.ne')
    (fun L hL => by
      obtain ⟨h3, h4⟩ := remLab_of_remS (Tab.seeds (hA.imp fun _ _ h => h.2.1)) hC.labs hL
      exact packPole h3 h4 nhdsWithin_le_nhds (toFour_dims.mono fun d hd => irr_of_dims hd) h0)
    (h.rowLead i x₀ h0 h1)
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with p hp
  exact re_relation (D.row i) D.S D.k (slopeSide (D.S i)) κ hp.ne' p.2

/-- **One certificate at `x = 1`**: the combination `b`, divided by `(d - 4) ^ κ`, is a row applied
to the functions, up to a small remainder. No limit of the row is used. -/
theorem Cert.Ok.tendsto_one {C : Cert N} {S : Fin N → Side} {b : Side} {κ : ℕ} (h : C.Ok S b κ)
    (hA : C.tab.All (OpOne C.P))
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) (k : Fin N → ℕ) :
    Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
      C.coeff k κ d 1 ⬝ᵥ fam S k d 1) toFour (𝓝 0) := by
  have hpos : ∀ᶠ d : ℝ in toFour, 0 < d - 4 := toFour_dims.mono fun d hd => sub_pos.2 hd.1
  have h2 := (h.combOk (hA.imp fun _ _ h => h.1)).tendsto (l := toFour)
    (I := fun d => lab d 1) (x := fun _ => 1) (y := fun d : ℝ => (d : ℂ) - 4) (x₀ := 1)
    (toFour_dims.mono fun d hd => Tab.sound (hA.imp fun _ _ h => h.2.2 _ (irr_of_dims hd)
      (zero_lt_four.trans hd.1)) fun L hL hz =>
        zeroLab_eq (irr_of_dims hd) (zero_lt_four.trans hd.1) one_pos hL hz)
    tendsto_const_nhds ((tendsto_y 1).comp tendsto_single)
    (hpos.mono fun d hd => by exact_mod_cast hd.ne')
    (fun L hL => by
      obtain ⟨h3, h4⟩ := remLab_of_remS (Tab.seeds (hA.imp fun _ _ h => h.2.1)) h.labs hL
      exact packPole_at h3 h4 nhdsWithin_le_nhds (toFour_dims.mono fun d hd => irr_of_dims hd)
        one_pos) h0
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with d h4
  have h5 := re_relation C S k b κ h4.ne' 1
  simp only [Complex.ofReal_one] at h5
  exact h5

/-- The target, with a small remainder. -/
theorem Red.Passed.target {D : Red N} {T : ℝ → ℝ} (h : D.Passed T) :
    Tendsto (fun d => T d - D.tar d ⬝ᵥ fam D.S D.k d 1) toFour (𝓝 0) := by
  have h3 := h.factor.mul (h.one.tendsto_one h.oneTab h.oneLead D.k)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [toFour_dims] with d hd
  rw [h.table d hd, pow_zero, div_one, mul_sub, dotProduct, dotProduct, Finset.mul_sum]
  simp only [Red.tar, mul_assoc]

/-- **The certificates give the system** up to the orders `o i` in `d - 4`: the condition of the
certificate `i` is `ρ + k i + o i + 4 < E`. The expansion `A` of the matrix is given. -/
theorem Red.Passed.system {D : Red N} {T : ℝ → ℝ} (h : D.Passed T) {o : Fin N → ℕ}
    {A : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hr : ∀ i, (D.row i).Ok D.S (slopeSide (D.S i)) (D.k i + o i))
    (hA : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => A l p.2 i j) (D.sys p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (A n x₀ i j)))
    (hc : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad → ContinuousAt (fun x => A n x i j) x₀) :
    SystemTo (fam D.S D.k) D.rem D.sys A o D.bad where
  deriv := Near.of_forall fun d hd x hx => by
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_sideVal (irr_of_dims hd) (zero_lt_four.trans hd.1) hx ((d : ℂ) - 4)
        (h.seeds i))).div_const
        ((d - 4) ^ D.k i)
    refine h1.congr_deriv ?_
    simp [mulVec, dotProduct, Red.sys, Red.rem]
  rest i x₀ h0 hb := by
    refine (h.small i (hr i) x₀ h0 hb).congr' ?_
    filter_upwards [QED.FourLoop.SetThree.Num.toFour_pos x₀] with p hp
    have h2 : p.1 - 4 ≠ 0 := hp.ne'
    simp only [Red.rem, Cert.coeff, sub_div, Finset.sum_div]
    congr 1
    · rw [pow_add, div_div]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      field_simp
  matrix := hA
  cont := hc

end QED.FourLoop.LoopB.Passage
