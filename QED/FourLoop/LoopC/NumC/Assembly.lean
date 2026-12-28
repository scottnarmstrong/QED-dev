/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkGroup
public import QED.FourLoop.LoopC.Traces.Value
public import QED.FourLoop.LoopC.NumC.Functions
public import QED.FourLoop.LoopC.NumC.Row.Names
public import QED.FourLoop.LoopC.NumC.Row.BoundTest
public import QED.FourLoop.LoopC.NumC.Row.TargetTest
public import QED.FourLoop.LoopC.NumC.Equations
public import QED.FourLoop.LoopC.NumC.Target.All
public import QED.FourLoop.LoopB.BoundFrac
public import QED.FourLoop.LoopB.ChangeCert
public import QED.FourLoop.LoopB.LabelRow
public import QED.FourLoop.LoopB.LabelSystem
public import QED.FourLoop.LoopB.MixedLabels
public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.PiecesConv
public import QED.FourLoop.LoopB.RelOne
public import QED.FourLoop.LoopB.SideBoundTest
public import QED.FourLoop.LoopB.TablesThree
public import QED.FourLoop.LoopB.TargetExtra
public import QED.FourLoop.LoopB.TargetRow
public import QED.FourLoop.Passage.RowLegStart

/-!
# Group IV(c): from the certificates to the number

The coefficient is the limit `d → 4` of a finite combination `bareAt d 1` of values of integrals
with the loop mass `1`. This file joins the parts of the proof.

* The combination is a row, the *target*, applied to the 210 functions `fam S` at the loop mass `1`,
  up to an error which tends to zero (`target_tendsto`). The certificate is `Target.pieces`. It has
  some further functions `Target.S`; they are bounded for `d → 4` and their coefficients tend to
  zero (`further_zero`).
* At `d = 4` the functions solve a linear system of differential equations in the loop mass `x`,
  outside of a finite set `bad` of points (`system_ok`, `solution_ok`). It comes from the equations
  `rows_all`, which are combinations of relations between integrals.
* The stored row `W` consists of polynomials on finitely many legs from `x = 1` to infinity. It
  solves the adjoint system up to a small residual, and at `x = 1` it is the row of the target up to
  a small error (`row_ok`). The functions have explicit bounds (`bounded_ok`).
* At infinity the row applied to the functions tends to a rational number (`atInfinity`), since all
  functions except one decay, and that one is `1 / (16 x ^ 3)`.

`near_decimal`: **every coefficient of the group differs from the rational number `Row.decimal` by
at most `1 / 10 ^ 50`.** All tests of the stored data are evaluated by the kernel.
-/

public section

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage
open QED.FourLoop.LoopB.Families (prob slopeSide seedsOk tabOneThree_moves)
open QED.FourLoop.SetThree.Num (Dims toFour)
open QED.FourLoop.TraceModel (packTarget packTarget_flatMap)
open QED.FourLoop.Passage.Leg (Stored StartOk startVal tendsto_start_far)
open QED.OrderNine QED.OrderNine.Campaign

noncomputable section

namespace QED.FourLoop.LoopC.NumC.Assembly

/-! ### The data -/

/-- The function `i` as a combination of labels: its label with the coefficient `1`. -/
@[expose] def S (i : Fin N) : Side := NumberB.one (label i)

/-- The number of the further functions of the certificate of the target. -/
abbrev M : ℕ := further.length

/-- The stored row on its legs. -/
@[expose] def W : RowData (Ord fun _ : Fin N => 0) := Row.stored.row N

/-- The decay of the function `i`, as a numerator and a denominator. -/
@[expose] def dec (i : Fin N) : ℕ × ℕ := Stored.decOf decay i 0

/-- The points that are left out: those of the row and those of the equations. They may lie inside
a leg: there the equations hold by continuity. -/
@[expose] def bad : Finset ℝ := by
  classical
  exact Row.bad ∪ badPts

theorem rowBad_subset : Row.bad ⊆ bad := by
  classical
  exact Finset.subset_union_left

theorem badPts_subset : badPts ⊆ bad := by
  classical
  exact Finset.subset_union_right

/-- The factor of the target in the dimension `d`. -/
@[expose] def factorAt (d : ℝ) : ℝ := factor * (8 : ℕ) / (2 * (d - 3))

/-- Its limit `1 / 1536` at `d = 4`. -/
@[expose] def factorLim : ℝ := factor * (8 : ℕ) / 2

/-- The coefficients of the stored equations. -/
@[expose] def ents : Ents N := ⟨fun i _ => Row.eqLead i, fun i j => [Row.eqCoef i j]⟩

/-- The row of the target at `d = 4`. -/
@[expose] def tgtRow (l : ℕ) (i : Fin N) : ℝ :=
  QED.FourLoop.Passage.conv (fun l => evp ([Row.tgtNum i].getD l []) 1 / evp (Row.tgtDen i) 1)
    (fun l => if l = 0 then factorLim else 0) l

/-- The orders in `d - 4`: only the order zero of each function occurs. -/
@[expose] def orders : Orders N where
  K := 0
  o _ := 0
  A := ents.mats
  P := 0
  τ := tgtRow
  e s := evp (Row.eqLead s.1)
  m s t := evp (Row.eqCoef s.1 t.1)

/-! ### The functions -/

theorem mem_S {i : Fin N} {u : ℕ × Poly} (hu : u ∈ S i) : u = (label i, [(0, 0, 1)]) :=
  List.mem_singleton.1 hu

theorem conv_S (i : Fin N) (u : ℕ × Poly) (hu : u ∈ S i) : Conv u.1 := by
  have h := conv_ok i
  rw [Families.convLab, Bool.and_eq_true] at h
  rw [mem_S hu]
  exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩

/-- The functions are bounded for `d → 4`. -/
theorem finite_ok (i : Fin N) : ∃ B : Set ℝ, B.Finite ∧ ∀ x : ℝ, 0 < x → x ∉ B →
    (fun d : ℝ => fam S (fun _ => 0) d x i) =O[toFour] fun _ => (1 : ℝ) :=
  ⟨∅, finite_empty, fun _ h0 _ => isBigO_at (f := fun d x => fam S (fun _ => 0) d x i)
    (isBigO_conv rfl (conv_S i) h0)⟩

/-! ### The system -/

theorem eqLead_ne (i : Fin N) (x : ℝ) (h : 0 < x) (hb : x ∉ bad) : evp (Row.eqLead i) x ≠ 0 :=
  Row.lead_ne i x h fun h1 => hb (rowBad_subset h1)

/-- **The system at `d = 4`**, from the stored equations. -/
theorem system_ok : SystemTo (fam S fun _ => 0)
    (fun d x i => (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S i))).re -
      (quotMat Row.eqLead Row.eqCoef x *ᵥ fam S (fun _ => 0) d x) i)
    (fun _ => quotMat Row.eqLead Row.eqCoef) (fun _ => ents.mats 0) (fun _ => 0) bad :=
  system_of_forms le_rfl seeds_ok (rows_all badPts_subset) eqLead_ne

/-- The limits of the functions solve the system. -/
theorem solution_ok {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) orders.K g) :
    Solution orders.e orders.m (coefs orders.o g) :=
  hg.solution system_ok (fun _ => le_rfl)
    ⟨fun _ => continuous_evp _, fun _ _ => continuous_evp _, fun s x h0 h1 => eqLead_ne s.1 x h0 h1⟩
    (fun x _ _ => by
      ext ⟨i, a, ha⟩ ⟨j, b, hb⟩
      obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
      obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
      rfl)
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)

/-! ### The target -/

theorem target_ok :
    (Target.pieces.cert Target.S).Ok Target.S (packTarget Traces.Target.target) 0 := by
  refine Target.good.ok (.of_eq ?_)
  rw [← Target.split]
  exact packTarget_flatMap Target.targetOf Target.pieces.m

theorem target_lead : (((Target.pieces.cert Target.S).P.pol (Target.pieces.cert Target.S).g₀).coeff
    (Target.pieces.cert Target.S).ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0 := by
  exact_mod_cast lead_ne Target.lead

theorem factor_ok : Tendsto factorAt toFour (𝓝 factorLim) :=
  (tendsto_factor _).mono_left nhdsWithin_le_nhds

/-- The first functions of the certificate are those of the row. -/
theorem targetS_castAdd (i : Fin N) : Target.S (i.castAdd M) = S i := by
  rw [Target.S, Target.labelT, Fin.append_left]
  rfl

/-- The further functions are bounded for `d → 4`. -/
theorem further_bounded (j : Fin M) :
    (fun d => fam Target.S (fun _ => 0) d 1 (j.natAdd N)) =O[toFour] fun _ => (1 : ℝ) :=
  isBigO_at (f := fun d x => fam Target.S (fun _ => 0) d x (j.natAdd N))
    (isBigO_conv rfl (fun u hu => by
      have h := (further_conv _ (further.get_mem j)).2
      rw [Families.convLab, Bool.and_eq_true] at h
      rw [Target.S, Target.labelT, Fin.append_right] at hu
      rw [List.mem_singleton.1 hu]
      exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩) one_pos)

attribute [local irreducible] Target.pieces in -- the numbers of the certificate are not unfolded
/-- The coefficients of the further functions tend to zero. -/
theorem further_zero (j : Fin M) :
    Tendsto (fun d => (Target.pieces.cert Target.S).tarRow (fun _ => 0) factorAt d (j.natAdd N))
      toFour (𝓝 0) :=
  Cert.tendsto_tarRow_zero (C := Target.pieces.cert Target.S) factor_ok Target.good.low target_lead
    (Row.further_test j)

/-- The row of the target in the dimension `d`: the certificate without the further functions. -/
@[expose] def tar (d : ℝ) (i : Fin N) : ℝ :=
  (Target.pieces.cert Target.S).tarRow (fun _ => 0) factorAt d (i.castAdd M)

/-- **The combination of values is the row of the target**, applied to the functions at the loop
mass `1`, up to an error which tends to zero. -/
theorem target_tendsto : Tendsto (fun d => (bareAt d 1).re - tar d ⬝ᵥ fam S (fun _ => 0) d 1)
    toFour (𝓝 0) := by
  have h := tendsto_target_castAdd (N := N) (M := M)
    (target_ok.tendsto_target (tabOneThree_moves Target.chOne_ok Target.mvOne_ok) target_lead
      (fun d hd => (congrArg Complex.re (bareU_eq_bareAt one_pos hd)).symm.trans
        (Traces.Value.bareU_re_target hd)) factor_ok fun _ => 0) further_zero further_bounded
  refine h.congr fun d => ?_
  have e : (fun i : Fin N => fam Target.S (fun _ => 0) d 1 (i.castAdd M)) =
      fam S (fun _ => 0) d 1 :=
    funext fun i => congrArg (fun S => fam (N := 1) (fun _ => S) (fun _ => 0) d 1 0)
      (targetS_castAdd i)
  rw [e]
  rfl

/-! ### The row -/

/-- **The tests of the row**: it solves the adjoint system up to its residual, and starts with the
row of the target up to its error. It uses no relation between the functions at the mass `1`. -/
theorem row_ok : W.Passed orders.e orders.m (ordRow orders.o orders.τ orders.P)
    (relCond orders.o []) where
  pos := Row.W_start ▸ one_pos
  mono := Row.W_mono
  reg k hk x hx s := Row.W_reg k hk x hx s.1
  deriv := Row.W_deriv
  residual := Row.W_residual
  far := Row.W_far
  endOk := Row.end_ok (by norm_num [factorLim, factor, Row.tgtFactor]) fun j => j.elim0
  joint := Row.W_joint

/-- The functions have the bounds which the estimate of the errors uses. -/
theorem bounded_ok {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) orders.K g) :
    W.Bounded (coefs orders.o g) :=
  bounded_of_labels hg (B := fun κ => (expB κ : ℝ)) (n := expPw) Row.W_start.ge Row.W_mono
    (fun i u hu => by rw [mem_S hu]; exact (exp_by i).nonneg)
    (fun i u hu _ hx => by rw [mem_S hu]; exact (exp_by i).le hx)
    (fun k hk i => boundTest_fin (Row.bound_test i) k hk)
    (fun i => boundTest_far (Row.bound_test i)) fun i => boundTest_pow (Row.bound_test i)

/-! ### Infinity -/

/-- The coefficient of order zero is the value of the label at `d = 4`. -/
theorem coef_eq {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) orders.K g) {x : ℝ}
    (hx : 0 < x) (i : Fin N) : g 0 x i = sideLim x (S i) := by
  have h1 := (hg.lim 0 (Nat.zero_le _) i x hx).comp (tendsto_single (y := x))
  refine (tendsto_nhds_unique (tendsto_side (conv_S i) hx) (h1.congr fun d => ?_)).symm
  change (sideVal (lab d x) x ((d : ℂ) - 4) (S i)).re / (d - 4) ^ 0 = _
  rw [pow_zero, div_one]

/-- The function which does not decay fast enough is known. -/
theorem coef_start {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) orders.K g) {x : ℝ}
    (hx : 0 < x) : g 0 x start = 1 / 16 / x ^ 3 := by
  have h : labVal x (label start) = 1 / 16 / x ^ 3 :=
    (Families.tendsto_mixedLabs_dim start_label x hx).limUnder_eq
  rw [coef_eq hg hx, S, ← h]
  simp [NumberB.one, sideLim, Poly.eval]

/-- **The value at infinity**: the row applied to the functions tends to the number `Row.value`. -/
theorem atInfinity {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam S fun _ => 0) orders.K g) :
    Tendsto (fun x => W.lam W.K x ⬝ᵥ coefs orders.o g x) atTop (𝓝 (Row.value : ℝ)) := by
  have hne (s : Ord fun _ : Fin N => 0) (hs : s ≠ ⟨start, 0⟩) : s.1 ≠ start := by
    obtain ⟨i, a, ha⟩ := s
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    rintro rfl
    exact hs rfl
  have hz (s : Ord fun _ : Fin N => 0) : Stored.decOf decay s.1 s.2 = dec s.1 := rfl
  have hl : StartOk Row.stored.far Row.stored.sys (fun _ : Fin N => 0) (Stored.decOf decay) start
    3 := Row.lastLeg_ok
  have hv : Row.value = startVal Row.stored.far start 3 * (1 / 16) := Row.value_eq
  have h := tendsto_start_far hl (s₀ := ⟨start, 0⟩) rfl rfl (G := coefs orders.o g)
    (c₀ := 1 / 16) (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact coef_start hg hx)
    (fun s _ => by rw [hz]; exact decay_pos s.1) fun s _ => by
      obtain ⟨C, hC⟩ := DecayFor.side (conv_S s.1)
        (θ := fun _ => ((dec s.1).1 / (dec s.1).2 : ℝ))
        (fun u hu => by rw [mem_S hu]; exact decay_by s.1)
        (τ := ((dec s.1).1 / (dec s.1).2 : ℝ)) fun u hu t ht _ => by
          rw [mem_S hu] at ht
          rw [List.mem_singleton.1 ht]
          simp
      refine ⟨C, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with x hx
      obtain ⟨i, a, ha⟩ := s
      obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
      change |g 0 x i| ≤ _
      rw [coef_eq hg (by linarith)]
      exact hC x hx
  rw [hv]
  push_cast
  exact h.congr fun x => by rw [show W.lam W.K x = _ from congrFun Stored.lam_far x]

/-! ### The number -/

/-- **All conditions of the estimate hold.** -/
theorem solved : SolvedBy (fun d => (bareAt d 1).re) S (fun _ => 0)
    tar orders W (relCond orders.o []) Row.value Row.radius where
  seeds := seeds_ok
  finite := finite_ok
  pole := le_rfl
  solution _ hg := solution_ok hg
  row_one := target_tendsto
  target i n hn := Cert.tendsto_tarRow (C := Target.pieces.cert Target.S) (k := fun _ => 0) (P := 0)
    (β := fun l => if l = 0 then factorLim else 0)
    (fun n hn => by
      obtain rfl := Nat.le_zero.1 hn
      exact factor_ok) Target.good.low target_lead (Row.tgt_test i) (Row.tgtDen_ne i) n hn
  targetClosed _ _ _ h := absurd h (Nat.not_lt_zero _)
  rels _ _ := by simp [relCond]
  row := row_ok
  one := Row.W_start
  bounds _ hg _ := bounded_ok hg
  start _ hg _ := atInfinity hg
  total := Row.W_total

/-- **Every coefficient of the group IV(c) is near the stored decimal number.** -/
theorem near_decimal {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVc C g) A) :
    |A - Row.decimal| ≤ 1 / 10 ^ 50 := by
  have h1 : |A - Row.value| ≤ (Row.radius : ℝ) :=
    solved.near (Complex.continuous_re.continuousAt.tendsto.comp (coefficient_IVc_iff_limit.1 hA))
  have h2 : (Row.radius : ℝ) + |(Row.value : ℝ) - Row.decimal| ≤ 1 / 10 ^ 50 := by
    have h := (Rat.cast_le (K := ℝ)).2 Row.decimal_near
    push_cast at h
    exact h
  linarith [abs_sub_le A (Row.value : ℝ) (Row.decimal : ℝ)]

end QED.FourLoop.LoopC.NumC.Assembly

end

end
