/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SlopeLimit
public import QED.FourLoop.Passage.RowLegKnown
public import QED.FourLoop.Quadrature.EtaCert

/-!
# The number of a group with several known functions at infinity

Besides the start function `c₀ / x ^ n` some further functions are known, for example
`5 * ζ(5) / x`. The value of the row at infinity is then a combination of these constants with
rational weights, and no longer a rational number.

* `tendsto_infinity_known`: **the value of a stored row at infinity**, from the test
  `Block.knownTest`, with derivatives of some functions as further labels;
* `Frame.OkAt`: the conditions `Frame.Ok`, but with a real number `c` as the value at infinity;
  `Frame.OkAt.near`: the limit of the target differs from `c` by at most the error of the row;
* `abs_zeta5_value_le`: a rational number near `a / 16 + b * (5 * ζ(5))`, from a comparison of
  rational numbers;
* `Frame.OkAt.near_decimal`: **a decimal number near the limit of the target**.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix Set Asymptotics
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (slopeSide seedsOk)
open QED.FourLoop.SetThree.Num (toFour)
open QED.FourLoop.Passage.Leg (Stored LabData KnownStart startVal knownVal
  tendsto_known_far_labels)
open QED.Polylog (zeta5)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ}

/-! ### The value at infinity -/

/-- **The value at infinity with several known functions.** The function `start` is `c₀ / x ^ n`,
the function with the number `ks[e].1` is `c e / x ^ ks[e].2` for large `x`, and the others decay.
The list `ls` has the numbers of the functions whose derivatives are used, with the fractions of
their decay; the labels of these derivatives converge at `d = 4`. The list `Ts` contains for each
block the multipliers of the equations and the coefficients of the known functions. -/
theorem tendsto_infinity_known {S : Fin N → Side} {bad : Finset ℝ} {D : Stored}
    {Ts : List (LabData × List ℤ)} {dec : ℕ → ℕ → ℕ × ℕ} {n : ℕ} {ks : List (ℕ × ℕ)}
    {ls : List (ℕ × ℕ × ℕ)} {c₀ : ℝ} {c : Fin ks.length → ℝ} {start : Fin N}
    (h : KnownStart (D.far.zip Ts) N D.sys dec start n ks ls)
    (hT : D.far.length = Ts.length)
    (hk : ∀ k ∈ ks, k.1 < N) (conv : ∀ j, ∀ u ∈ S j, Conv u.1)
    (eqs : ∀ i : Fin N, (rowForm (N + i) (Leg.eqLead D.sys i) fun j : Fin N =>
      Leg.eqCoef D.sys i j).Vanishes bad (extVal S N))
    (lead : ∀ i : Fin N, ∀ x : ℝ, 0 < x → x ∉ bad → evp (Leg.eqLead D.sys i) x ≠ 0)
    (h0 : ∀ x : ℝ, 0 < x → sideLim x (S start) = c₀ / x ^ n)
    (hc : ∀ e, ∀ᶠ x in atTop,
      sideLim x (S ⟨ks[e].1, hk _ (List.getElem_mem _)⟩) = c e / x ^ ks[e].2)
    (hd : ∀ i : Fin N, i ≠ start → (i : ℕ) ∉ ks.map Prod.fst →
      0 < (dec i 0).2 ∧ SideDecays (S i) (dec i 0))
    (hs : ∀ e ∈ ls, ∀ hk : e.1 < N, ∀ u ∈ slopeSide (S ⟨e.1, hk⟩), Conv u.1)
    (hl : ∀ e ∈ ls, ∀ hk : e.1 < N, SideDecays (slopeSide (S ⟨e.1, hk⟩)) e.2) :
    Tendsto (fun x => (D.row N).lam (D.row N).K x ⬝ᵥ fun s : Ord fun _ : Fin N => 0 =>
      sideLim x (S s.1)) atTop
      (𝓝 (startVal D.far start n * c₀ + ∑ e, (knownVal (D.far.zip Ts) ks e : ℝ) * c e)) := by
  have hm (e : Fin ls.length) : ls[e] ∈ ls := List.getElem_mem _
  have he (i : Fin N) : ∀ᶠ x in atTop, evp (Leg.eqLead D.sys i) x ≠ 0 := by
    obtain ⟨c, hc⟩ := bad.finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x h2 h3
    exact lead i x h3 fun h => (hc h).not_gt h2
  have h1 := tendsto_known_far_labels h hk rfl (G := fun x i => sideLim x (S i))
    (c₀ := c₀) (c := c)
    (H := fun e x => sideLim x (slopeSide (S ⟨ls[e].1, h.lt _ (hm e)⟩)))
    ((eventually_gt_atTop 0).mono h0) hc hd
    (fun e h2 => he ⟨e.1, h.lt e h2⟩)
    (fun e => (eventually_sideLim_slope conv (eqs ⟨ls[e].1, h.lt _ (hm e)⟩)
      (hs _ (hm e) _) (he ⟨ls[e].1, h.lt _ (hm e)⟩)).mono fun x hx =>
        hx.trans (sum_ord_zero _))
    fun e => hl _ (hm e) (h.lt _ (hm e))
  rw [show (D.far.zip Ts).map Prod.fst = D.far from List.map_fst_zip hT.le] at h1
  exact h1.congr fun x => by
    rw [show (D.row N).lam (D.row N).K x = _ from congrFun Stored.lam_far x, dotProduct,
      sum_ord_zero]

/-! ### The number -/

namespace Frame

variable (D : Frame N)

/-- **What the data must satisfy**, if the row at infinity has the value `c`. The conditions are
those of `Frame.Ok` for a real number `c` in the place of `D.value`, which is not used. -/
structure OkAt (T : ℝ → ℝ) (tar : ℝ → Fin N → ℝ) (c : ℝ) : Prop where
  seeds : ∀ i, seedsOk (D.S i) = true
  conv : ∀ i, ∀ u ∈ D.S i, Conv u.1
  lead : ∀ i, ∀ x : ℝ, 0 < x → x ∉ D.bad → evp (D.eqLead i) x ≠ 0
  /-- The equation of each function holds at `d = 4`. -/
  eqs : ∀ i : Fin N, (rowForm (N + i) (D.eqLead i) (D.eqCoef i)).Vanishes D.bad (extVal D.S N)
  /-- The target is a row applied to the functions at the loop mass `1`, up to a small error. -/
  row_one : Tendsto (fun d => T d - tar d ⬝ᵥ fam D.S (fun _ => 0) d 1) toFour (𝓝 0)
  row_coef : ∀ i, Tendsto (fun d => tar d i) toFour (𝓝 (D.tgtRow 0 i))
  /-- The row starts at the loop mass `1` and solves the adjoint system up to its errors. -/
  one : D.W.p 0 = 1
  mono : ∀ k < D.W.K, D.W.p k < D.W.p (k + 1)
  reg : ∀ k ≤ D.W.K, ∀ x ∈ D.W.leg k, ∀ i, evp (D.eqLead i) x ≠ 0
  deriv : ∀ k ≤ D.W.K, ∀ x ∈ D.W.leg k, HasDerivAt (D.W.lam k) (D.W.lam' k x) x
  residual : ∀ k < D.W.K, ∀ x ∈ D.W.leg k, ∀ i,
    |(D.W.lam' k x + D.W.lam k x ᵥ* mat D.orders.e D.orders.m x) i| ≤ D.W.ε k i
  far : ∀ x ∈ D.W.leg D.W.K, ∀ i,
    |(D.W.lam' D.W.K x + D.W.lam D.W.K x ᵥ* mat D.orders.e D.orders.m x) i| ≤
      D.W.ε D.W.K i / x ^ D.W.a i / x ^ 2
  endOk : D.W.EndOk D.orders.e D.orders.m (ordRow D.orders.o D.orders.τ D.orders.P)
    (relCond D.orders.o [])
  joint : ∀ k < D.W.K, D.W.JointOk D.orders.e D.orders.m k
  total : D.W.total ≤ D.radius
  /-- The bounds of the functions on the legs. -/
  bounds : ∀ i, ∀ k ≤ D.W.K, ∀ x ∈ D.W.leg k, |sideLim x (D.S i)| ≤ D.W.bound k x ⟨i, 0⟩
  /-- The value of the row at infinity. -/
  infinity : Tendsto (fun x => D.W.lam D.W.K x ⬝ᵥ D.limits x) atTop (𝓝 c)

end Frame

namespace Frame.OkAt

variable {D : Frame N} {T : ℝ → ℝ} {tar : ℝ → Fin N → ℝ} {c : ℝ} (h : D.OkAt T tar c)

include h

/-- **The system at `d = 4`**, from the stored equations. -/
theorem system : SystemTo (fam D.S fun _ => 0)
    (fun d x i => (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (D.S i))).re -
      (quotMat D.eqLead D.eqCoef x *ᵥ fam D.S (fun _ => 0) d x) i)
    (fun _ => quotMat D.eqLead D.eqCoef) (fun _ => D.ents.mats 0) (fun _ => 0) D.bad :=
  system_of_forms le_rfl h.seeds h.eqs h.lead

/-- The limits of the functions solve the system. -/
theorem solution {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam D.S fun _ => 0) D.orders.K g) :
    Solution D.orders.e D.orders.m (coefs D.orders.o g) :=
  hg.solution h.system (fun _ => le_rfl)
    ⟨fun _ => continuous_evp _, fun _ _ => continuous_evp _, fun s x h0 h1 => h.lead s.1 x h0 h1⟩
    (fun x _ _ => by
      ext ⟨i, a, ha⟩ ⟨j, b, hb⟩
      obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
      obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
      rfl)
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)

/-- The coefficients of the expansion are the values at `d = 4`. -/
theorem coefs_eq {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam D.S fun _ => 0) D.orders.K g)
    {x : ℝ} (hx : 0 < x) : coefs D.orders.o g x = D.limits x := by
  funext ⟨i, a, ha⟩
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  exact expansion_eq h.conv hg hx i

/-- **All conditions of the estimate hold.** -/
theorem solved : SolvedBy T D.S (fun _ => 0) tar D.orders D.W (relCond D.orders.o []) c
    D.radius where
  seeds := h.seeds
  finite i := ⟨∅, finite_empty, fun _ h0 _ =>
    isBigO_at (f := fun d x => fam D.S (fun _ => 0) d x i) (isBigO_conv rfl (h.conv i) h0)⟩
  pole := le_rfl
  solution _ hg := h.solution hg
  row_one := h.row_one
  target i n hn := by
    obtain rfl := Nat.le_zero.1 hn
    refine (h.row_coef i).congr fun d => ?_
    change _ = (d - 4) ^ 0 * tar d i
    rw [pow_zero, one_mul]
  targetClosed _ _ _ h := absurd h (Nat.not_lt_zero _)
  rels _ _ := by simp [relCond]
  row :=
    { pos := h.one ▸ one_pos
      mono := h.mono
      reg := fun k hk x hx s => h.reg k hk x hx s.1
      deriv := h.deriv
      residual := h.residual
      far := h.far
      endOk := h.endOk
      joint := h.joint }
  one := h.one
  bounds g hg _ k hk x hx s := by
    have h1 : ∀ k ≤ D.W.K, 1 ≤ D.W.p k := by
      intro k
      induction k with
      | zero => exact fun _ => h.one.ge
      | succ k ih => exact fun hk => (ih (by omega)).trans (h.mono k (by omega)).le
    have h2 : D.W.p k < x := by
      unfold RowData.leg at hx
      split_ifs at hx
      exacts [hx.1, hx]
    obtain ⟨i, a, ha⟩ := s
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    rw [h.coefs_eq hg (one_pos.trans_le ((h1 k hk).trans h2.le))]
    exact h.bounds i k hk x hx
  start g hg _ := by
    refine h.infinity.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [h.coefs_eq hg hx]
    rfl
  total := h.total

/-- **The number**: the limit of the target differs from `c` by at most `radius`. -/
theorem near {A : ℝ} (hA : Tendsto T toFour (𝓝 A)) : |A - c| ≤ D.radius := h.solved.near hA

/-- **A decimal number near the limit of the target**, from one near the value at infinity. -/
theorem near_decimal {A : ℝ} (hA : Tendsto T toFour (𝓝 A)) {q δ ε : ℚ} (hq : |c - q| ≤ δ)
    (hε : D.radius + δ ≤ ε) : |A - q| ≤ ε := by
  have h1 := h.near hA
  have h2 : (D.radius : ℝ) + δ ≤ ε := by exact_mod_cast hε
  linarith [abs_sub_le A c (q : ℝ)]

end Frame.OkAt

/-! ### The constant -/

/-- The first 90 decimals of `ζ(5)`. -/
def zetaFive : ℚ :=
  1036927755143369926331365486457034168057080919501912811974192677903803589786281484560043106 /
    10 ^ 90

theorem abs_zeta5_sub_le : |zeta5 - zetaFive| ≤ 1 / 10 ^ 90 := by
  obtain ⟨h1, h2⟩ := QFT.MomentBounds.z5
  rw [abs_le, zetaFive]
  push_cast
  constructor <;> linarith

/-- **A rational number near the value at infinity**: the start function has the constant `1 / 16`,
and the other known function has `5 * ζ(5)`. -/
theorem abs_zeta5_value_le {a b q δ : ℚ}
    (h : |a / 16 + b * (5 * zetaFive) - q| + 5 * |b| / 10 ^ 90 ≤ δ) :
    |(a : ℝ) * (1 / 16) + b * (5 * zeta5) - q| ≤ δ := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h1
  have h2 : |(b : ℝ) * (5 * (zeta5 - zetaFive))| ≤ 5 * |(b : ℝ)| / 10 ^ 90 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    calc |(b : ℝ)| * (5 * |zeta5 - zetaFive|) ≤ |(b : ℝ)| * (5 * (1 / 10 ^ 90)) := by
          gcongr; exact abs_zeta5_sub_le
      _ = _ := by ring
  calc |(a : ℝ) * (1 / 16) + b * (5 * zeta5) - q| =
        |((a : ℝ) / 16 + b * (5 * zetaFive) - q) + b * (5 * (zeta5 - zetaFive))| := by
          congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add le_rfl h2).trans h1)

end QED.FourLoop.LoopB.NumberB

end

end
