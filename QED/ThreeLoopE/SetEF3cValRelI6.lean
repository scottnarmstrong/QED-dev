/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValSym
public import QED.ThreeLoopE.SetECertRelI6Cleared
import QED.Algebra.IBPCertSectorLocal
import Mathlib.Tactic.LinearCombination

/-!
# The certificate relation of `I₆` for the value function `f3cI6`

Every seed and every scaleless label of the certificate has nonpositive powers at the positions
`4, 6, 8`. So the reduction only uses the IBP relations and the scaleless sectors proved for `f3cI6`,
and the relation holds at every dimension with a nonzero denominator (`f3cRelI6At_f3cI6`).
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg
open QED.DimReg.F3cJet QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem mt_ok : mtOk f3c f3cRelI6Ctx 102 37 = true := by decide +kernel

private theorem fac_ok : facOk f3cRelI6Ctx f3cRelI6Fac f3cRelI6QE f3cRelI6NF = true := by
  decide +kernel

private theorem zs_eq :
    f3cRelI6ZS = f3c.zeroSectors.map fun S => S.map fun a => (a, f3cRelI6Ctx.B ^ a) := by
  decide +kernel

private theorem blocks_ok :
    f3cRelI6Blocks.all (GBlock.ok f3cRelI6Ctx 3 4 9 4 f3cRelI6QE f3cRelI6Yb f3cRelI6NF f3cRelI6ZS) =
        true := by
  simp only [f3cRelI6Blocks, rApp_eq, List.all_append, f3cRelI6B0_ok, f3cRelI6B1_ok, Bool.and_self]

private theorem claim_range :
    (f3cRelI6Target ++ f3cRelI6Ms).all (fun t => inRange 7 3 9 t.1) = true := by
  decide +kernel

private theorem bound :
    (f3cRelI6Blocks.map fun b => b.seeds.length).sum * (37 * (f3cRelI6Yb * 102)) +
      Poly.norm1 f3cRelI6Den * (f3cRelI6Target.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum +
      (f3cRelI6Ms.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum < f3cRelI6Ctx.x0 := by
  decide +kernel

private theorem ms_comb :
    LinComb.ofTerms (f3cRelI6Ms ++ LinComb.smul [-1] (f3cRelI6Masters ++ symTerms f3cRelI6Syms)) =
      [] := by
  decide +kernel

private theorem parts : ∀ p < 4,
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) p)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) p) f3cRelI6Blocks p = true := fun p hp =>
  match p, hp with
  | 0, _ => f3cRelI6Part0
  | 1, _ => f3cRelI6Part1
  | 2, _ => f3cRelI6Part2
  | 3, _ => f3cRelI6Part3
  | _ + 4, h => absurd h (by omega)

private noncomputable def offOk (c : ℕ) : Bool :=
  [4, 6, 8].all fun a => intNonpos ((digL f3cRelI6Ctx.B f3cRelI6Ctx.o 9 c).getD a 0)

private theorem seeds_off : (seedList f3cRelI6Blocks).all (fun s => offOk s.2.2) = true := by
  decide +kernel

private theorem zeros_off : (zeroLabs f3cRelI6Ctx 4 f3cRelI6Blocks).all offOk = true := by
  decide +kernel

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3cEmb6 → (b : ℕ) ∈ [4, 6, 8] := by
  decide +kernel

private theorem off_of_ok {c : ℕ} (h : offOk c = true) :
    f3cJet6.Off (decodeVec 9 f3cRelI6Ctx.B f3cRelI6Ctx.o c) := by
  intro b hb
  rw [decodeVec_eq_toVec_digL]
  exact nonpos_of_intNonpos (List.all_eq_true.1 h b (off_cases b hb))

private theorem reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3cRelI6Den ≠ 0) :
    (f3cRelI6Target.map fun t => Poly.eval d t.2 * f3cI6 (toVec f3c.nProp t.1) d).sum =
      (f3cRelI6Masters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cRelI6Den * f3cI6 (toVec f3c.nProp m.1) d).sum := by
  have hI : ∀ s ∈ seedList f3cRelI6Blocks, f3c.IBPHoldsAt f3cI6 d s.1 s.2.1
      (decodeVec f3c.nProp f3cRelI6Ctx.B f3cRelI6Ctx.o s.2.2) := by
    intro s hs
    obtain ⟨hi, hj⟩ := seedList_lt (F := f3c) (C := f3cRelI6Ctx) (P := 4) (qe := f3cRelI6QE)
      (Yb := f3cRelI6Yb) (nf := f3cRelI6NF) (zs := f3cRelI6ZS) blocks_ok s hs
    exact f3cI6_ibpHoldsAt hi hj (off_of_ok (List.all_eq_true.1 seeds_off s hs)) hd
  have hz : ∀ z ∈ zeroLabs f3cRelI6Ctx 4 f3cRelI6Blocks,
      f3cI6 (decodeVec f3c.nProp f3cRelI6Ctx.B f3cRelI6Ctx.o z) d = 0 := by
    intro z hz
    obtain ⟨S, hS, hν⟩ := zeroLabs_sector (F := f3c) (C := f3cRelI6Ctx) (P := 4)
      (qe := f3cRelI6QE) (Yb := f3cRelI6Yb) (nf := f3cRelI6NF) (zs := f3cRelI6ZS) zs_eq
      blocks_ok z hz
    exact f3cI6_eq_zero (off_of_ok (List.all_eq_true.1 zeros_off z hz)) hS hν hd
  rw [gcert_reduction_at (P := 4) (den := f3cRelI6Den) (T := f3cRelI6Target) (Ms := f3cRelI6Ms)
    (tl := f3cRelI6TargetL) (ml := f3cRelI6MsL) (zs := f3cRelI6ZS) (Yb := f3cRelI6Yb) mt_ok fac_ok
    blocks_ok claim_range (by decide +kernel) (by decide +kernel) bound parts f3cI6 d hI hz hq]
  exact masters_of_comb f3c f3cI6 d f3cRelI6Den f3cRelI6Ms f3cRelI6Masters f3cRelI6Syms ms_comb
    (f3cI6_symHoldsAt hd)

/-- The dimension `4 - 2 ε` is not rational for nonreal `ε`. -/
theorem f3cVal6_irr {ε : ℂ} (h : ε.im ≠ 0) : Irr (4 - 2 * ε) := by
  intro q hq
  have H := congrArg Complex.im hq
  norm_num [sub_im, mul_im] at H
  exact h (by linarith)

/-- **The certificate relation of `I₆`** for the values `f3cI6`, at one `ε`. -/
theorem f3cRelI6At_f3cI6 {ε : ℂ} (him : ε.im ≠ 0)
    (hq : Poly.eval (4 - 2 * ε) f3cRelI6Den ≠ 0) : F3cRelI6At f3cI6 ε := by
  have h := reduction (f3cVal6_irr him) hq
  simp only [f3cRelI6Target, f3cRelI6Target_0, f3cRelI6Masters,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval_cons, Poly.eval_nil,
    mul_zero, add_zero] at h
  have h' := congrArg (fun z => z * Poly.eval (4 - 2 * ε) f3cRelI6Den) h
  simp only [add_mul, mul_right_comm (_ / _) _ (Poly.eval _ f3cRelI6Den),
    div_mul_cancel₀ _ hq] at h'
  unfold F3cRelI6At
  apply mul_right_cancel₀ hq
  simp only [f3cDotI6, f3cLRI6, f3cLRI17, f3cLRI14, f3cLRI12, f3cLRI18]
  simp only [f3cRelI6Den, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero] at h' ⊢
  push_cast at h' ⊢
  linear_combination ((384 - 768 * ε) * (4 * ε - 1)^2) * h'

/-- **The certificate relation of `I₆`** for the values `f3cI6`, at nonreal `ε` near `0`. -/
theorem eventually_f3cRelI6At :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cRelI6At f3cI6 ε := by
  have hle : 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun z hz h => hz (by rw [Set.mem_singleton_iff.1 h, zero_im])
  filter_upwards [hle eventually_f3cRelI6_den_ne, self_mem_nhdsWithin] with ε hq him
  exact f3cRelI6At_f3cI6 him hq

end QED.ThreeLoopE
