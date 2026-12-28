/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.SideBoundTest
public import QED.FourLoop.LoopB.StoredSystem
public import QED.FourLoop.LoopB.LabelRow
public import QED.FourLoop.LoopB.TargetExtra
public import QED.FourLoop.LoopB.ChangeCert
public import QED.FourLoop.LoopB.ExtraRows
public import QED.DimReg.GaussCert.FastLabelTwo
public import QED.FourLoop.Passage.RowLegStart

/-!
# From a stored row to a number

The functions are combinations of convergent labels, and only their values at `d = 4` are used. A
stored row leads from the loop mass `1` to infinity. The number of the functions is arbitrary.

* `Frame`: the functions, the stored row, the row of the target, and the number with its error;
* `Frame.Ok`: **what the data must satisfy**. The conditions on the functions are statements about
  their values `sideLim x (S i)` at `d = 4`: their bounds on the legs of the row, and the value of
  the row at infinity;
* `Frame.Ok.near`: **the limit of the target differs from the number by at most the error**;
* `tendsto_row_one`, `tendsto_row_coef`: the row of the target from a certificate, which may use
  further functions with vanishing coefficients;
* `sideLim_le_bound`: the bounds of a function on the legs from those of its labels;
* `abs_labVal_le_one`, `abs_labVal_le_two`: labels with one and with two numerators, from
  certificates with a fractional power; `SideDecays.of_labels`: the decay of combinations;
* `tendsto_infinity`: the value at infinity if one function is known and the others decay, where the
  decay may have the exponent `0`; `tendsto_infinity_two`: the same if a second function has a known
  limit.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (slopeSide seedsOk OpOne)
open QED.FourLoop.SetThree.Num (Dims toFour)
open QED.DimReg.GaussCert (FastLab NumOne NumTwo oneDecF twoDecF)
open QED.FourLoop.Passage.Leg (Stored Block StartOk startVal tendsto_start_far
  tendsto_farRow_start farRow)

namespace QED.FourLoop.LoopB.NumberB

variable {N M : ℕ}

/-! ### The data -/

/-- **The data of a number**: `N` functions, the stored row, the numbers `num i / den i` of the row
of the target with the common factor `h₀`, the points that are left out by the equations, the number
and its error. -/
structure Frame (N : ℕ) where
  S : Fin N → Side
  row : Stored
  num : Fin N → List ℤ
  den : Fin N → List ℤ
  h₀ : ℝ
  bad : Finset ℝ
  value : ℚ
  radius : ℚ

namespace Frame

variable (D : Frame N)

/-- The equation of the function `i` at `d = 4` is `eqLead i * F i' = ∑ j, eqCoef i j * F j`. -/
def eqLead (i : Fin N) : List ℤ := Leg.eqLead D.row.sys i

/-- The coefficients of the equations. -/
def eqCoef (i j : Fin N) : List ℤ := Leg.eqCoef D.row.sys i j

/-- The row on its legs. -/
def W : RowData (Ord fun _ : Fin N => 0) := D.row.row N

/-- The matrix of the equations. -/
def ents : Ents N := ⟨fun i _ => D.eqLead i, fun i j => [D.eqCoef i j]⟩

/-- The row of the target at `d = 4`. -/
def tgtRow (l : ℕ) (i : Fin N) : ℝ :=
  QED.FourLoop.Passage.conv (fun l => evp ([D.num i].getD l []) 1 / evp (D.den i) 1)
    (fun l => if l = 0 then D.h₀ else 0) l

/-- The orders in `d - 4`: only the order zero of each function occurs. -/
def orders : Orders N where
  K := 0
  o _ := 0
  A := D.ents.mats
  P := 0
  τ := D.tgtRow
  e s := evp (D.eqLead s.1)
  m s t := evp (D.eqCoef s.1 t.1)

/-- The values of the functions at `d = 4`. -/
def limits (x : ℝ) (s : Ord fun _ : Fin N => 0) : ℝ := sideLim x (D.S s.1)

/-- **What the data must satisfy.** `T d` is the target in the dimension `d`, and `tar d` is its
row. -/
structure Ok (T : ℝ → ℝ) (tar : ℝ → Fin N → ℝ) : Prop where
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
  infinity : Tendsto (fun x => D.W.lam D.W.K x ⬝ᵥ D.limits x) atTop (𝓝 (D.value : ℝ))

end Frame

/-- The coefficient of order zero is the value of the function at `d = 4`. -/
theorem expansion_eq {S : Fin N → Side} (hS : ∀ i, ∀ u ∈ S i, Conv u.1) {K : ℕ}
    {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) K g) {x : ℝ} (hx : 0 < x)
    (i : Fin N) : g 0 x i = sideLim x (S i) := by
  have h1 := (hg.lim 0 (Nat.zero_le _) i x hx).comp (tendsto_single (y := x))
  refine (tendsto_nhds_unique (tendsto_side (hS i) hx) (h1.congr fun d => ?_)).symm
  change (sideVal (lab d x) x ((d : ℂ) - 4) (S i)).re / (d - 4) ^ 0 = _
  rw [pow_zero, div_one]

namespace Frame.Ok

variable {D : Frame N} {T : ℝ → ℝ} {tar : ℝ → Fin N → ℝ} (h : D.Ok T tar)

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

/-- **The values at `d = 4` solve the system** at each `x > 0` where the coefficient of the
derivative does not vanish. -/
theorem hasDerivAt {x : ℝ} (hx : 0 < x) (i : Fin N) (hi : evp (D.eqLead i) x ≠ 0) :
    HasDerivAt (fun y => sideLim y (D.S i))
      ((∑ j, evp (D.eqCoef i j) x * sideLim x (D.S j)) / evp (D.eqLead i) x) x := by
  obtain ⟨g, hg⟩ := exists_expansion h.seeds (finite_of_outside h.seeds
    (B := fun _ => ∅) (fun _ => finite_empty) fun j x h0 _ =>
      isBigO_at (f := fun d x => fam D.S (fun _ => 0) d x j) (isBigO_conv rfl (h.conv j) h0)) 0
  have hs := h.solution hg
  have h1 := hasDerivAt_pi.1 (hs.smooth x hx).differentiableAt.hasDerivAt ⟨i, 0⟩
  have h2 := hs.eqn x hx ⟨i, 0⟩
  have h3 : ∑ j, evp (D.eqCoef i j) x * sideLim x (D.S j) =
      evp (D.eqLead i) x * _root_.deriv (coefs D.orders.o g) x ⟨i, 0⟩ := by
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (sum_ord_zero _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.coefs_eq hg hx]
    rfl
  rw [h3, mul_div_cancel_left₀ _ hi]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [h.coefs_eq hg hy]
  rfl

/-- **All conditions of the estimate hold.** -/
theorem solved : SolvedBy T D.S (fun _ => 0) tar D.orders D.W (relCond D.orders.o []) D.value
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

/-- **The number**: the limit of the target differs from `value` by at most `radius`. -/
theorem near {A : ℝ} (hA : Tendsto T toFour (𝓝 A)) : |A - D.value| ≤ D.radius := h.solved.near hA

/-- **A decimal number near the limit of the target.** -/
theorem near_of_le {A : ℝ} (hA : Tendsto T toFour (𝓝 A)) {c ε : ℚ}
    (hc : D.radius + |D.value - c| ≤ ε) : |A - c| ≤ ε := by
  have h1 := h.near hA
  have h2 := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at h2
  linarith [abs_sub_le A (D.value : ℝ) (c : ℝ)]

end Frame.Ok

/-! ### The row of the target -/

section Target

variable {S : Fin N → Side} {R : Fin (N + M) → Side} {C : Pieces (N + M)} {h : ℝ → ℝ} {h₀ : ℝ}

/-- **The target as a row of the functions `S`**, from a certificate over the functions `R`. The
first functions of `R` are those of `S`; the others converge at the loop mass `1`, and their
coefficients vanish at `d = 4`. -/
theorem tendsto_row_one (hR : ∀ i, R (i.castAdd M) = S i) (good : C.Good R)
    (tab : C.tab.All (OpOne C.P)) (lead : evp (coefL C.P C.g₀ C.ρ) 1 ≠ 0) {b : Side}
    (hb : ((List.range C.m).flatMap C.bp).Perm b) {T : ℝ → ℝ}
    (hT : ∀ d ∈ Dims, T d = h d * (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re)
    (factor : Tendsto h toFour (𝓝 h₀)) (conv : ∀ j : Fin M, ∀ u ∈ R (j.natAdd N), Conv u.1)
    (zero : ∀ j : Fin M, (C.cert R).entTest (j.natAdd N) 0 0 0 [1] [[]] = true) :
    Tendsto (fun d => T d - (fun i : Fin N => (C.cert R).tarRow (fun _ => 0) h d (i.castAdd M)) ⬝ᵥ
      fam S (fun _ => 0) d 1) toFour (𝓝 0) := by
  have h1 : (((C.cert R).P.pol (C.cert R).g₀).coeff (C.cert R).ρ).eval₂ (Int.castRingHom ℂ) 1 ≠
      0 := by exact_mod_cast lead_ne lead
  have h2 := tendsto_target_castAdd (N := N) (M := M)
    ((good.ok hb).tendsto_target tab h1 hT factor fun _ => 0)
    (fun j => Cert.tendsto_tarRow_zero factor good.low h1 (zero j)) fun j =>
      isBigO_at (f := fun d x => fam R (fun _ => 0) d x (j.natAdd N))
        (isBigO_conv rfl (conv j) one_pos)
  refine h2.congr fun d => ?_
  have e : (fun i : Fin N => fam R (fun _ => 0) d 1 (i.castAdd M)) = fam S (fun _ => 0) d 1 :=
    funext fun i => congrArg (fun S => fam (N := 1) (fun _ => S) (fun _ => 0) d 1 0) (hR i)
  rw [e]

/-- **The coefficients of the row of the target at `d = 4`** are the numbers of the test. -/
theorem tendsto_row_coef (good : C.Good R) (lead : evp (coefL C.P C.g₀ C.ρ) 1 ≠ 0)
    (factor : Tendsto h toFour (𝓝 h₀)) {i : Fin (N + M)} {e a : List ℤ}
    (ht : (C.cert R).entTest i 0 0 0 e [a] = true) (he : evp e 1 ≠ 0) :
    Tendsto (fun d => (C.cert R).tarRow (fun _ => 0) h d i) toFour
      (𝓝 (QED.FourLoop.Passage.conv (fun l => evp ([a].getD l []) 1 / evp e 1)
        (fun l => if l = 0 then h₀ else 0) 0)) := by
  have h1 := Cert.tendsto_tarRow (C := C.cert R) (k := fun _ => 0) (P := 0)
    (β := fun l => if l = 0 then h₀ else 0) (fun n hn => by
      obtain rfl := Nat.le_zero.1 hn
      exact factor) good.low (by exact_mod_cast lead_ne lead) ht he 0 le_rfl
  refine h1.congr fun d => ?_
  change (d - 4) ^ 0 * _ = _
  rw [pow_zero, one_mul]

end Target

/-! ### The bounds of the functions -/

section Bounds

variable {B : ℕ → ℚ} {n : ℕ → ℕ} {D : Stored} {S : Side}

/-- **The bound of a label** at `d = 4`: at most `B * x ^ (-n)` for `x ≥ 1`. -/
def LabBound (κ : ℕ) (B : ℝ) (n : ℕ) : Prop :=
  0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ B * x ^ (-(n : ℤ))

theorem LabBound.of_boundBy {κ n : ℕ} {B : ℝ} (hc : Conv κ) (h : BoundBy κ B n) :
    LabBound κ B n :=
  ⟨h.nonneg, fun _ hx =>
    le_of_tendsto (tendsto_labVal hc (one_pos.trans_le hx)).abs (h.le hx)⟩

/-- The bound of a function at `d = 4` from the bounds of its labels. -/
theorem abs_sideLim_le_sideB (hB : ∀ u ∈ S, LabBound u.1 (B u.1) (n u.1)) {x : ℝ} (hx : 1 ≤ x) :
    |sideLim x S| ≤ sideB (fun κ => B κ) n S fun e => x ^ e := by
  have h0 : 0 < x := one_pos.trans_le hx
  induction S with
  | nil => simp [sideLim, sideB]
  | cons u S ih =>
    have h1 := ih fun v hv => hB v (List.mem_cons_of_mem _ hv)
    have h2 : |labVal x u.1| ≤ B u.1 * x ^ (-(n u.1 : ℤ)) :=
      (hB u List.mem_cons_self).2 x hx
    have h3 : |Poly.eval x 0 u.2| ≤ ((low u.2).map fun t => |(t.2.2 : ℝ)| * x ^ t.1).sum := by
      refine le_of_eq_of_le (congrArg abs ?_) (abs_eval_le h0.le u.2)
      exact congrArg List.sum (List.map_congr_left fun t _ => (mul_assoc _ _ _).symm)
    unfold sideLim sideB at h1 ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul]
    refine (mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)).trans_eq ?_
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    change _ = _ * (_ * x ^ ((t.1 : ℤ) - n u.1))
    rw [sub_eq_add_neg, zpow_add₀ h0.ne', zpow_natCast]
    ring

/-- **The bounds of one function on the legs**, from the bounds of its labels and the test
`boundTest`. -/
theorem sideLim_le_bound {i : Fin N} (h1 : (D.row N).p 0 = 1)
    (hp : ∀ k < (D.row N).K, (D.row N).p k < (D.row N).p (k + 1))
    (hB : ∀ u ∈ S, LabBound u.1 (B u.1) (n u.1)) (ht : boundTest D B n S i = true) :
    ∀ k ≤ (D.row N).K, ∀ x ∈ (D.row N).leg k, |sideLim x S| ≤ (D.row N).bound k x ⟨i, 0⟩ := by
  have h2 : ∀ k ≤ (D.row N).K, 1 ≤ (D.row N).p k := by
    intro k
    induction k with
    | zero => exact fun _ => h1.ge
    | succ k ih => exact fun h => (ih (by omega)).trans (hp k (by omega)).le
  intro k hk x hx
  have h3 := h2 k hk
  have h4 : (D.row N).p k < x := by
    unfold RowData.leg at hx
    split_ifs at hx
    exacts [hx.1, hx]
  have h5 : 1 ≤ x := h3.trans h4.le
  have h6 : 0 < x := one_pos.trans_le h5
  have hB' : ∀ u ∈ S, (0 : ℝ) ≤ (B u.1 : ℝ) := fun u hu => (hB u hu).1
  refine (abs_sideLim_le_sideB hB h5).trans ?_
  unfold RowData.bound
  split_ifs with h
  · rw [mul_one]
    refine (sideB_mono hB' fun u _ t _ => ?_).trans (boundTest_fin ht k h)
    have h7 : x < (D.row N).p (k + 1) := by
      rw [RowData.leg, ite_eq_left h] at hx
      exact hx.2
    rcases le_total 0 ((t.1 : ℤ) - n u.1) with h8 | h8
    · exact le_max_of_le_right (zpow_le_zpow_left₀ h8 h6.le h7.le)
    · refine le_max_of_le_left ?_
      obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h8
      rw [hm, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      have h9 : 0 < (D.row N).p k := one_pos.trans_le h3
      gcongr
  · obtain rfl : k = (D.row N).K := by omega
    refine (sideB_mono hB' (f' := fun _ => x ^ (D.row N).a ⟨i, 0⟩) fun u hu t ht' =>
      zpow_le_zpow_right₀ h5 (boundTest_pow ht u hu t ht')).trans ?_
    rw [sideB_mul]
    exact mul_le_mul_of_nonneg_right (boundTest_far ht) (zpow_nonneg h6.le _)

end Bounds

/-! ### The value at infinity -/

section Infinity

variable {D : Stored} {S : Fin N → Side} {dec dec' : ℕ → ℕ → ℕ × ℕ} {m : ℕ} {c₀ c₁ : ℝ}
  {far' : List ((Block × ℕ) × ℤ)}

/-- **What the row needs of a function at infinity**: it is at most a multiple of `x ^ (-p / q)`
with `(p, q) = pq`. The case `(0, 1)` is a bounded function. -/
def SideDecays (S : Side) (pq : ℕ × ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, |sideLim x S| ≤ C * x ^ (-(pq.1 / pq.2 : ℝ))

/-- **The decay of a label** at `d = 4`: at most a multiple of `x ^ (-θ)`. -/
def LabDecays (κ : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ C * x ^ (-θ)

/-- The value of a label with two numerators, from a certificate with the power `pw / pd`. -/
theorem abs_labVal_le_two {κ q Dd pd : ℕ} {e : FastLab NumTwo} (hc : Conv κ)
    (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd) (hd : 0 < pd)
    (h : twoDecF Families.prob 14 (e.key / 16 ^ 14) q Dd pd e = true) (hκ : e.key = κ) {x : ℝ}
    (hx : 1 ≤ x) : |labVal x κ| ≤ e.B * x ^ (-((e.pw : ℝ) / pd)) := by
  subst hκ
  exact le_of_tendsto (tendsto_labVal hc (one_pos.trans_le hx)).abs
    (le_of_series_rpow hx hq hq' le_rfl
      ((Families.shell ⟨_, hk⟩).serLe_packVal_twoDecF (by norm_num) (Families.card_eq ⟨_, hk⟩) hd
        (hq.trans_le hq') (by omega) h hx))

/-- The value of a label with one numerator, from a certificate with the power `pw / pd`. -/
theorem abs_labVal_le_one {κ q Dd pd : ℕ} {e : FastLab NumOne} (hc : Conv κ)
    (hk : e.key / 16 ^ 14 < 8) (hq : 0 < q) (hq' : q ≤ Dd) (hd : 0 < pd)
    (h : oneDecF Families.prob 14 (e.key / 16 ^ 14) q Dd pd e = true) (hκ : e.key = κ) {x : ℝ}
    (hx : 1 ≤ x) : |labVal x κ| ≤ e.B * x ^ (-((e.pw : ℝ) / pd)) := by
  subst hκ
  exact le_of_tendsto (tendsto_labVal hc (one_pos.trans_le hx)).abs
    (le_of_series_rpow hx hq hq' le_rfl
      ((Families.shell ⟨_, hk⟩).serLe_packVal_oneDecF (by norm_num) (Families.card_eq ⟨_, hk⟩) hd
        (hq.trans_le hq') (by omega) h hx))

/-- A bound with a real power gives the decay with each smaller power. -/
theorem LabDecays.of_le {κ B : ℕ} {θ θ' : ℝ} (h : ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ B * x ^ (-θ'))
    (hθ : θ ≤ θ') : LabDecays κ θ :=
  ⟨B, Nat.cast_nonneg _, fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hθ)) (Nat.cast_nonneg _))⟩

/-- A bound with a real power gives the bound with the power `0` and the same constant. -/
theorem LabBound.of_le {κ B : ℕ} {B' θ : ℝ} (h : ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ B * x ^ (-θ))
    (hθ : 0 ≤ θ) (hB : (B : ℝ) ≤ B') : LabBound κ B' 0 := by
  refine ⟨(Nat.cast_nonneg _).trans hB, fun x hx => (h x hx).trans ?_⟩
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.2 hθ))).trans ?_
  simpa using hB

/-- The decay of a combination from that of its labels. -/
theorem SideDecays.of_labels {S : Side} {pq : ℕ × ℕ} {θ : ℕ → ℝ}
    (h : ∀ u ∈ S, LabDecays u.1 (θ u.1))
    (hτ : ∀ u ∈ S, ∀ t ∈ u.2, t.2.1 = 0 → (pq.1 / pq.2 : ℝ) + t.1 ≤ θ u.1) : SideDecays S pq := by
  suffices H : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |sideLim x S| ≤ C * x ^ (-(pq.1 / pq.2 : ℝ)) by
    obtain ⟨C, hC⟩ := H
    exact ⟨C, (eventually_ge_atTop 1).mono hC⟩
  induction S with
  | nil => exact ⟨0, fun x _ => by simp [sideLim]⟩
  | cons u S ih =>
    obtain ⟨C, hC⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      fun w hw => hτ w (List.mem_cons_of_mem _ hw)
    obtain ⟨A, hA, h1⟩ := h u List.mem_cons_self
    obtain ⟨B, hB, h2⟩ := exists_eval_le (p := u.2) (a := θ u.1 - (pq.1 / pq.2 : ℝ))
      fun t ht h0 => by linarith [hτ u List.mem_cons_self t ht h0]
    refine ⟨B * A + C, fun x hx => ?_⟩
    have h0 : 0 < x := one_pos.trans_le hx
    have h3 := hC x hx
    unfold sideLim at h3 ⊢
    rw [List.map_cons, List.sum_cons, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    refine (mul_le_mul (h2 x hx) (h1 x hx) (abs_nonneg _)
      (mul_nonneg hB (Real.rpow_nonneg h0.le _))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add h0]
    congr 2
    ring

/-- The decay of a function that is one label, from its certificate. -/
theorem SideDecays.one {κ : ℕ} {pq : ℕ × ℕ} (hc : Conv κ) (h : DecayBy κ (pq.1 / pq.2 : ℝ)) :
    SideDecays (one κ) pq := by
  refine .of_labels (θ := fun _ => (pq.1 / pq.2 : ℝ)) (fun u hu => ?_) fun u hu t ht _ => ?_
  · rw [List.mem_singleton.1 hu]
    exact h.labVal hc
  · rw [List.mem_singleton.1 hu] at ht
    rw [List.mem_singleton.1 ht]
    simp

/-- **A function with a limit is bounded.** -/
theorem SideDecays.of_tendsto {S : Side} (h : Tendsto (fun x => sideLim x S) atTop (𝓝 c₁)) :
    SideDecays S (0, 1) := by
  refine ⟨|c₁| + 1, ?_⟩
  filter_upwards [h.abs.eventually_le_const (lt_add_one _)] with x hx
  simpa using hx

/-- **The value at infinity**: the function `start` is `c₀ / x ^ m`, and the others decay. A
function that is only bounded has the decay `(0, 1)`; then the test `StartOk` contains that its
coefficient in the row tends to zero. -/
theorem tendsto_infinity {start : Fin N}
    (h : StartOk D.far D.sys (fun _ : Fin N => 0) dec start m)
    (h0 : ∀ x : ℝ, 0 < x → sideLim x (S start) = c₀ / x ^ m)
    (hd : ∀ i, i ≠ start → 0 < (dec i 0).2 ∧ SideDecays (S i) (dec i 0)) :
    Tendsto (fun x => (D.row N).lam (D.row N).K x ⬝ᵥ fun s : Ord fun _ : Fin N => 0 =>
      sideLim x (S s.1)) atTop (𝓝 (startVal D.far start m * c₀)) := by
  have hz (s : Ord fun _ : Fin N => 0) (hs : s ≠ ⟨start, 0⟩) :
      s.1 ≠ start ∧ dec s.1 s.2 = dec s.1 0 := by
    obtain ⟨i, a, ha⟩ := s
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    refine ⟨?_, rfl⟩
    rintro rfl
    exact hs rfl
  have h1 := tendsto_start_far h (s₀ := ⟨start, 0⟩) rfl rfl
    (G := fun x s => sideLim x (S s.1)) (c₀ := c₀)
    (by filter_upwards [eventually_gt_atTop 0] with x hx using h0 x hx)
    (fun s hs => by rw [(hz s hs).2]; exact (hd s.1 (hz s hs).1).1) fun s hs => by
      rw [(hz s hs).2]
      exact (hd s.1 (hz s hs).1).2
  exact h1.congr fun x => by
    rw [show (D.row N).lam (D.row N).K x = _ from congrFun Stored.lam_far x]

/-- **The value at infinity with two known functions.** The function `start` is `c₀ / x ^ m`, the
function `lim` tends to `c₁`, and the others decay. The list `far'` has the blocks of the last leg
with the first coefficients for the function `lim`. In the test for `start` the function `lim` may
have any entry in `dec`, for example `(1, 1)`, and in the test for `lim` the function `start` may
have any entry in `dec'`. -/
theorem tendsto_infinity_two {start lim : Fin N} (hne : lim ≠ start)
    (h : StartOk D.far D.sys (fun _ : Fin N => 0) dec start m)
    (hf : far'.map Prod.fst = D.far.map Prod.fst)
    (h' : StartOk far' D.sys (fun _ : Fin N => 0) dec' lim 0)
    (h0 : ∀ x : ℝ, 0 < x → sideLim x (S start) = c₀ / x ^ m)
    (h1 : Tendsto (fun x => sideLim x (S lim)) atTop (𝓝 c₁)) (hq : 0 < (dec lim 0).2)
    (hd : ∀ i, i ≠ start → i ≠ lim → 0 < (dec i 0).2 ∧ SideDecays (S i) (dec i 0)) :
    Tendsto (fun x => (D.row N).lam (D.row N).K x ⬝ᵥ fun s : Ord fun _ : Fin N => 0 =>
      sideLim x (S s.1)) atTop
        (𝓝 (startVal D.far start m * c₀ + startVal far' lim 0 * c₁)) := by
  have h2 := tendsto_infinity (S := Function.update S lim []) h
    (fun x hx => by rw [Function.update_of_ne hne.symm]; exact h0 x hx) fun i hi => by
      by_cases h3 : i = lim
      · subst h3
        exact ⟨hq, 0, .of_forall fun x => by simp [sideLim]⟩
      · rw [Function.update_of_ne h3]
        exact hd i hi h3
  have h3 := (tendsto_farRow_start h' (s := ⟨lim, 0⟩) rfl rfl).mul h1
  refine (h2.add h3).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [hf, show (D.row N).lam (D.row N).K x = _ from congrFun Stored.lam_far x]
  simp only [dotProduct, sum_ord_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lim),
    ← Finset.add_sum_erase _ (fun i => farRow _ _ _ x _ * sideLim x (S i)) (Finset.mem_univ lim),
    Function.update_self]
  have h4 : ∀ i ∈ Finset.univ.erase lim, farRow (D.far.map Prod.fst) D.sys (fun _ : Fin N => 0) x
      ⟨i, 0⟩ * sideLim x (Function.update S lim [] i) =
        farRow (D.far.map Prod.fst) D.sys (fun _ : Fin N => 0) x ⟨i, 0⟩ * sideLim x (S i) :=
    fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl h4]
  simp [sideLim]

end Infinity

end QED.FourLoop.LoopB.NumberB

end

end
