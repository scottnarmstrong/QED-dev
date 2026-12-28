/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Families
public import QED.FourLoop.LoopB.Slopes
public import QED.FourLoop.LoopB.Limits
public import QED.FourLoop.LoopB.Certificate
import Mathlib.Tactic.FinCases

/-!
# The relations between the values of the two families

The two families of `QED.FourLoop.LoopA` have the same form as the families of
`QED.FourLoop.LoopB`: fourteen digits for the powers, eleven for the lines and three for the
numerators, and above them the number of the family. This file has for them:

* `scal`, `baseTable`, `masks`, `loops`: the table of the products of two momenta, the bases, the
  masks of the zero sectors, and the line with the constant `T`. The kernel checks all of them;
* `zero_pack`, `zeroLab_eq`: the labels with the value `0`;
* `row_fits`, `row_sound`: the relations of integration by parts satisfy the conditions for
  certificates by rows, if their terms are computed by a template;
* `packPole`: every label has at `d = 4` a pole of order at most `4`;
* `ext_conv`, `limit_conv`: a label that passes the check `packConv` has a limit at `d = 4`, which
  is analytic in `T`;
* `slopeSide`, `hasDerivAt_sideVal`: the derivative of a combination of labels in `T`.
-/

@[expose] public section

section

open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopA

/-! ### The tables of the families -/

/-- Twice each product of two momenta as an integer combination of the fourteen forms and of the
square of the external momentum. The table is the same for both families. -/
def scal0 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

namespace Families

/-- The table of the family `k`. -/
def scal (_ : Fin 2) : Scal := scal0

theorem scalOk : ∀ k : Fin 2, prob.scalOk k (scal k) = true := by decide +kernel

theorem card_eq (k : Fin 2) : (prob.sec k).K = 14 := by fin_cases k <;> rfl

/-- The bases of both families: all sets of four lines whose loop momenta are a basis, as lists of
the numbers of the lines. -/
def baseTable (_ : ℕ) : List (List ℕ) := [
  [0, 1, 5, 8], [0, 1, 5, 9], [0, 1, 5, 10], [0, 1, 6, 8], [0, 1, 6, 9], [0, 1, 6, 10],
  [0, 1, 7, 8], [0, 1, 7, 9], [0, 1, 7, 10], [0, 2, 5, 8], [0, 2, 5, 9], [0, 2, 5, 10],
  [0, 2, 6, 8], [0, 2, 6, 9], [0, 2, 6, 10], [0, 2, 7, 8], [0, 2, 7, 9], [0, 2, 7, 10],
  [0, 4, 5, 8], [0, 4, 5, 9], [0, 4, 5, 10], [0, 4, 6, 8], [0, 4, 6, 9], [0, 4, 6, 10],
  [0, 4, 7, 8], [0, 4, 7, 9], [0, 4, 7, 10], [0, 5, 7, 8], [0, 5, 7, 9], [0, 5, 7, 10],
  [0, 5, 8, 10], [0, 5, 9, 10], [0, 6, 7, 8], [0, 6, 7, 9], [0, 6, 7, 10], [0, 6, 8, 10],
  [0, 6, 9, 10], [0, 7, 8, 10], [0, 7, 9, 10], [1, 2, 5, 8], [1, 2, 5, 9], [1, 2, 5, 10],
  [1, 2, 6, 8], [1, 2, 6, 9], [1, 2, 6, 10], [1, 2, 7, 8], [1, 2, 7, 9], [1, 2, 7, 10],
  [1, 3, 5, 8], [1, 3, 5, 9], [1, 3, 5, 10], [1, 3, 6, 8], [1, 3, 6, 9], [1, 3, 6, 10],
  [1, 3, 7, 8], [1, 3, 7, 9], [1, 3, 7, 10], [1, 4, 5, 8], [1, 4, 5, 9], [1, 4, 5, 10],
  [1, 4, 6, 8], [1, 4, 6, 9], [1, 4, 6, 10], [1, 4, 7, 8], [1, 4, 7, 9], [1, 4, 7, 10],
  [1, 5, 6, 8], [1, 5, 6, 9], [1, 5, 6, 10], [1, 5, 7, 8], [1, 5, 7, 9], [1, 5, 7, 10],
  [1, 5, 8, 9], [1, 5, 8, 10], [1, 6, 8, 9], [1, 6, 8, 10], [1, 7, 8, 9], [1, 7, 8, 10],
  [2, 3, 5, 8], [2, 3, 5, 9], [2, 3, 5, 10], [2, 3, 6, 8], [2, 3, 6, 9], [2, 3, 6, 10],
  [2, 3, 7, 8], [2, 3, 7, 9], [2, 3, 7, 10], [2, 5, 6, 8], [2, 5, 6, 9], [2, 5, 6, 10],
  [2, 5, 8, 9], [2, 5, 9, 10], [2, 6, 7, 8], [2, 6, 7, 9], [2, 6, 7, 10], [2, 6, 8, 9],
  [2, 6, 9, 10], [2, 7, 8, 9], [2, 7, 9, 10], [3, 4, 5, 8], [3, 4, 5, 9], [3, 4, 5, 10],
  [3, 4, 6, 8], [3, 4, 6, 9], [3, 4, 6, 10], [3, 4, 7, 8], [3, 4, 7, 9], [3, 4, 7, 10],
  [3, 5, 7, 8], [3, 5, 7, 9], [3, 5, 7, 10], [3, 5, 8, 10], [3, 5, 9, 10], [3, 6, 7, 8],
  [3, 6, 7, 9], [3, 6, 7, 10], [3, 6, 8, 10], [3, 6, 9, 10], [3, 7, 8, 10], [3, 7, 9, 10],
  [4, 5, 6, 8], [4, 5, 6, 9], [4, 5, 6, 10], [4, 5, 8, 9], [4, 5, 9, 10], [4, 6, 7, 8],
  [4, 6, 7, 9], [4, 6, 7, 10], [4, 6, 8, 9], [4, 6, 9, 10], [4, 7, 8, 9], [4, 7, 9, 10],
  [5, 6, 7, 8], [5, 6, 7, 9], [5, 6, 7, 10], [5, 6, 8, 10], [5, 6, 9, 10], [5, 7, 8, 9],
  [5, 7, 9, 10], [5, 8, 9, 10], [6, 7, 8, 9], [6, 7, 8, 10], [6, 8, 9, 10], [7, 8, 9, 10]]

theorem baseTable_eq : ∀ k : Fin 2, baseTable k = prob.bases k := by decide +kernel

/-- The masks of the zero sectors of the two families: the bit `8` of each line outside the
sector. -/
def masks : List (List ℕ) := [
  [9380208574464, 9348138926080, 9348004741128, 9347996846080, 9347996844160, 9345991968768,
   9345991966848, 9345983086600, 9345857781768],
  [9380208574464, 9348138926080, 9348131096576, 9348131094536, 9348004741248, 9347996844160,
   9345991966848, 9345983086720, 9345857783808, 9345857781768]]

/-- The line with the constant `T` in the two families. -/
def loops : List (List ℕ) := [[0], [1]]

end Families

end QED.FourLoop.LoopA

end

section

open QED.FourLoop.LoopB.Families
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopA.Families

/-! ### The relations -/

variable {d t : ℝ}

/-! ### Packed labels -/

/-- **The packed labels with the value `0`**: the number with all digits raised by one has no bit
in common with the mask of the lines outside a zero sector. -/
theorem zero_pack (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (k : Fin 2) {z : ℕ × ℕ} (hz : z ∈ zeros k)
    {κ : ℕ} (hk : κ / 16 ^ 14 = k) (hκ : ∀ a < 14, dgt κ a ≤ 14)
    (hn : ∀ a < 14, (prob.sec k).N ≤ a → dgt κ a ≤ 6)
    (hm : Nat.land (κ + upNum 14) (outMask (prob.sec k).N z.1) = 0) :
    prob.packVal 14 d t κ = 0 := by
  have hK := card_eq k
  rw [Prob.packVal_eq hK hk]
  refine val_zero hd h0 ht k hz (fun b hb => ?_) fun i hi => ?_
  · rw [mem_range_lines, not_lt] at hb
    have := hn b (b.2.trans_eq hK) hb
    simp only [idx]
    omega
  · have h1 : (prob.sec k).N ≤ 14 := (Nat.le_add_right _ _).trans_eq hK
    have := zero_mask hκ hm (i.2.trans_le h1) (testBit_outMask i.2 hi)
    change ((dgt κ i : ℕ) : ℤ) - 6 ≤ 0
    omega

end QED.FourLoop.LoopA.Families

end

section

open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopA.Families

open QED.Algebra.RowCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

theorem lines_eq (k : Fin 2) : (prob.sec k).N = 11 := by fin_cases k <;> rfl

/-- The labels of the families. -/
abbrev Lab (L : ℕ) : Prop := IsLab 14 11 (· < 2) L

/-- An accepted seed belongs to one of the families, and the powers of the numerators are at most
`0`. -/
theorem seedOk_lab {c : SeedC} (hc : c = SeedC.make 11 7 7) (k : Fin 2) {κ : ℕ}
    (h : seedOk c 56 k κ = true) :
    κ / 16 ^ 14 < 2 ∧ ∀ a < 14, 11 ≤ a → QED.Algebra.CompactCert.dgt κ a ≤ 6 := by
  have h1 := seedOk_sound (N := 14) hc rfl h
  exact ⟨h1.fam ▸ k.2, h1.num⟩

/-- **The conditions which do not depend on the values**, for the relation of the family `k` with
the momenta `i` and `j`. With `fr = false` the mass is `1`. The coefficient with `d - 4` stands at
the seed itself. -/
theorem row_fits (k : Fin 2) {i j : ℕ} {D : ℤ} {fr : Bool} {ts : List QED.Algebra.CompactCert.Term}
    {tp : List Tm} {T : ℕ → Terms} (hD : D ≠ 0) (he : prob.relTerms k (scal k) 0 i j = ts)
    (h : tplOk 14 D fr ts tp = true) (hl : tp.length ≤ 1024) (hT : ∀ κ, T κ = Tpl.body (digK κ) tp)
    {B : QED.Algebra.RowCert.Box} (hB : fr = true → B.D + 1 ≤ B.S) {c : SeedC}
    (hc : c = SeedC.make 11 7 7) : OpFitsAt (16 ^ 14) B Lab (seedOk c 56 k) T :=
  relTerms_fits (card_eq k) hD he h hl hT hB k.2 fun _ => seedOk_sound (N := 14) hc rfl

variable {d t : ℝ}

/-- **The relation holds** for the values of the packed labels. The variables of the certificate are
the square `t` of the mass (if `fr` is `false`, then `t = 1`) and `d - 4`. -/
theorem row_sound (hd : Irr d) (ht : 0 < t) (k : Fin 2) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {D : ℤ} {fr : Bool} {ts : List QED.Algebra.CompactCert.Term} {tp : List Tm} {T : ℕ → Terms}
    (hD : D ≠ 0) (he : prob.relTerms k (scal k) 0 i j = ts) (h : tplOk 14 D fr ts tp = true)
    (hT : ∀ κ, T κ = Tpl.body (digK κ) tp) {x : ℂ} (h1 : fr = true → x = t)
    (h2 : fr = false → t = 1) {c : SeedC} (hc : c = SeedC.make 11 7 7) :
    OpSound (16 ^ 14) (prob.packVal 14 d t) x ((d : ℂ) - 4) (seedOk c 56 k) T :=
  relTerms_opSound (card_eq k) (lines_eq k) (scalOk k) (valued hd ht k) hi hj hD he h hT h1 h2
    fun _ => seedOk_sound (N := 14) hc rfl

/-- The masks of the test for the value zero belong to sectors with the value zero. -/
def zerosIn (zs : List (List ℕ)) : Bool :=
  (List.finRange 2).all fun k => (nthL zs k).all fun m =>
    (zeros k).any fun z => Nat.beq m (outMask 11 z.1)

/-- **The labels which are left out have the value zero.** -/
theorem zero_row (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) {zs : List (List ℕ)} {u v w : ℕ}
    (hz : zerosIn zs = true) (hu : u = upNum 14) (hv : maskOk 14 zs v = true) (hw : w = 56)
    {L : ℕ} (hL : Lab L) (h : zeroT zs u v w L = true) : prob.packVal 14 d t L = 0 := by
  subst hu
  have h1 : (L + upNum 14) / 16 ^ 14 = L / 16 ^ 14 := by
    have h2 := (QED.DimReg.GaussCert.label_shift (N := 14) (κ := L) (sh := List.replicate 14 1)
      rfl fun a ha => by
        have h3 : (List.replicate 14 (1 : ℤ)).getD a 0 = 1 := by interval_cases a <;> rfl
        have := hL.dig a ha
        rw [h3]; omega).1
    have h3 : shNum 14 (List.replicate 14 1) = 16 ^ 14 + upNum 14 := by decide +kernel
    rw [h3] at h2
    rwa [show L + (16 ^ 14 + upNum 14) - 16 ^ 14 = L + upNum 14 by omega] at h2
  obtain ⟨m, hm, h2⟩ := zeroT_sound hv hw h1 (lt_trans hL.fam (by norm_num)) h
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 hz ⟨L / 16 ^ 14, hL.fam⟩ (List.mem_finRange _))
    m hm
  obtain ⟨z, hz', h4⟩ := List.any_eq_true.1 h3
  rw [Nat.eq_of_beq_eq_true h4] at h2
  exact zero_pack hd h0 ht ⟨L / 16 ^ 14, hL.fam⟩ hz' rfl hL.dig
    (fun a ha hN => hL.num a ha (lines_eq _ ▸ hN)) (by rw [lines_eq]; exact h2)

/-! ### The constants -/

theorem zerosIn_masks : zerosIn masks = true := by decide +kernel

/-- **The test for labels with the value zero** in the two families. -/
noncomputable def zeroLab : ℕ → Bool := zeroT masks 4803839602528529 1080873293068142728 56

theorem zeroLab_eq (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) {L : ℕ} (hL : Lab L)
    (h : zeroLab L = true) : prob.packVal 14 d t L = 0 :=
  zero_row hd h0 ht zerosIn_masks (by decide +kernel) (by decide +kernel) rfl hL h

end QED.FourLoop.LoopA.Families

end

section

open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopA.Families

open Filter Topology
open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The label belongs to one of the two families, and the powers of its numerators are at most
`0`. -/
def RemLab (L : ℕ) : Prop := L / 16 ^ 14 < 2 ∧ ∀ a < 14, 11 ≤ a → dgt L a ≤ 6

/-- All labels of the blocks belong to the two families: the digits are at most `14`, and those
of the numerators at most `6`. -/
def labsOk (l : List (ℕ × Side)) : Bool :=
  l.all fun b => b.2.all fun u => Nat.blt (Nat.div u.1 (Nat.pow 16 14)) 2 &&
    (List.range 14).all fun a => Nat.ble (Nat.mod (Nat.div u.1 (Nat.pow 16 a)) 16)
      (bif Nat.ble 11 a then 6 else 14)

theorem labsOk_sound {l : List (ℕ × Side)} (h : labsOk l = true) {b : ℕ × Side} (hb : b ∈ l)
    {u : ℕ × Poly} (hu : u ∈ b.2) : Lab u.1 := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h b hb) u hu
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  have h2 : ∀ a < 14, dgt u.1 a ≤ bif Nat.ble 11 a then 6 else 14 := fun a ha =>
    Nat.le_of_ble_eq_true (h1.2 a (List.mem_range.2 ha))
  refine ⟨Nat.le_of_ble_eq_true h1.1, fun a ha => (h2 a ha).trans ?_, fun a ha h3 => ?_⟩
  · cases Nat.ble 11 a <;> decide
  · have h4 := h2 a ha
    rwa [Nat.ble_eq_true_of_le h3] at h4

variable {tab : Tab} {P : QED.Algebra.RowCert.Box} {l : ℕ → List (ℕ × Side)} {m n : ℕ}
  {r : ℕ → List (List Row)} {s : ℕ → R}

/-- The system of a table for the labels of the two families. -/
noncomputable abbrev sys (tab : Tab) : Sys := tab.sys zeroLab (16 ^ 14)

/-- **The conditions for one relation of a table for every `t > 0`.** -/
def OpFree (P : QED.Algebra.RowCert.Box) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  OpFitsAt (16 ^ 14) P Lab ok T ∧ (∀ κ, ok κ = true → RemLab κ) ∧
    ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
      OpSound (16 ^ 14) (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4) ok T

theorem fitsAt_of (h : tab.All (OpFitsAt (16 ^ 14) P Lab)) : (sys tab).FitsAt P Lab :=
  ⟨fun o κ ho => (Tab.fitsAt h o κ ho).1, fun o κ ho => (Tab.fitsAt h o κ ho).2⟩

/-! ### The limit `d → 4` -/

variable {g z : ℕ} {u : ℕ → Side} {ms : ℕ → List (ℕ × ℕ)}

end QED.FourLoop.LoopA.Families

end

section

open QED.FourLoop.LoopB.Families
open Filter Topology Asymptotics QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopA.Families

theorem prob_L : prob.L = 4 := rfl

theorem sec_K : ∀ k : Fin 2, (prob.sec k).K = 14 := by decide

theorem sec_N : ∀ k : Fin 2, (prob.sec k).N = 11 := by decide

/-- **The poles of all labels of the two families have at most the order `4`**, for `d → 4` along
dimensions that are not rational, locally uniformly in `t` near each `t₀ > 0`. The number of the
family is less than `2`, and the digits of the numerators are at most `6`. -/
theorem packPole {κ : ℕ} (hk : κ / 16 ^ 14 < 2) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    prob.PackPole 14 (l ×ˢ 𝓝 t₀) 4 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  have h := (shell k).packPole (sec_K k) hk (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (t₀ := t₀) (by simpa using ht₀)
  rwa [prob_L] at h

/-- The bound at one constant `t` of the heavy photon. -/
theorem packPole_at {κ : ℕ} (hk : κ / 16 ^ 14 < 2) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t : ℝ} (ht : 0 < t) :
    (fun d : ℝ => prob.packVal 14 d t κ) =O[l] fun d => (((d : ℂ) - 4)⁻¹) ^ 4 :=
  (packPole hk hκ hl hi ht).at_const

end QED.FourLoop.LoopA.Families

end

section

open QED.FourLoop.LoopB.Families
open Filter Topology Asymptotics Set QED.DimReg QED.DimReg.GaussCert
open QED.Algebra.RowCert (Side Poly)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopA.Families

variable {l : Filter ℝ} [l.NeBot]

/-- **Every label near `d = 4`.** The number of the family is less than `2`, and the digits of the
numerators are at most `6`. -/
theorem ext_label {κ : ℕ} (hk : κ / 16 ^ 14 < 2) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 4 fun x => prob.packVal 14 x.1 x.2 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  have h := (shell k).ext_pack (sec_K k) hk (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (t₀ := t₀) (by simpa using ht₀)
  rwa [prob_L] at h

/-- **Combinations of labels** near `d = 4`. -/
theorem ext_side {S : Side} (hS : ∀ u ∈ S, u.1 / 16 ^ 14 < 2 ∧ ∀ a < 14, 11 ≤ a → dgt u.1 a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 4 fun x => (S.map fun u =>
      u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) * prob.packVal 14 x.1 x.2 u.1).sum :=
  Ext.list_sum S fun u hu =>
    (ext_poly u.2 t₀).mul_left (ext_label (hS u hu).1 (hS u hu).2 hl hi ht₀)

/-- **Bounded combinations have limits, to every order in `d - 4`.** If the real part of the
combination, divided by `(d - 4) ^ k`, is bounded near `(4, t₀)` for each `t₀ > 0`, then it is
`∑ i < n, (d - 4) ^ i g i + (d - 4) ^ n R` with functions `g i` of `t` that are analytic on
`(0, ∞)`, and `R` has a limit at each `(4, t₀)`. -/
theorem expansion_side {S : Side}
    (hS : ∀ u ∈ S, u.1 / 16 ^ 14 < 2 ∧ ∀ a < 14, 11 ≤ a → dgt u.1 a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {k : ℕ}
    (hb : ∀ t₀ : ℝ, 0 < t₀ → (fun x : ℝ × ℝ => ((S.map fun u =>
      u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) * prob.packVal 14 x.1 x.2 u.1).sum).re /
        (x.1 - 4) ^ k) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℝ)) (n : ℕ) :
    ∃ (g : ℕ → ℝ → ℝ) (R : ℝ × ℝ → ℝ), (∀ i, AnalyticOnNhd ℝ (g i) (Ioi 0)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ v, Tendsto R (l ×ˢ 𝓝 t₀) (𝓝 v)) ∧ ∀ x : ℝ × ℝ, x.1 ≠ 4 →
        ((S.map fun u => u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) *
          prob.packVal 14 x.1 x.2 u.1).sum).re / (x.1 - 4) ^ k =
            ∑ i ∈ Finset.range n, (x.1 - 4) ^ i * g i x.2 + (x.1 - 4) ^ n * R x :=
  exists_expansion_re hl (ne_four_of_irr hi) (fun _ ht₀ => ⟨4, ext_side hS hl hi ht₀⟩) hb n

/-! ### Labels without a pole -/

/-- **A label that passes the check** has a holomorphic extension near `(4, t₀)`. In particular it
is bounded there (`Ext.isBigO_one`). The label may have two numerators, or one numerator with the
power two. -/
theorem ext_conv {κ : ℕ} (hk : κ / 16 ^ 14 < 2) (hκ : prob.packConv 14 baseTable κ = true)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 0 fun x => prob.packVal 14 x.1 x.2 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  exact (shell k).ext_pack_of_conv (sec_K k) hk (baseTable_eq k) hκ hl hi (by simpa using ht₀)

/-- **The limit of a label that passes the check**: it exists at each `t₀ > 0`, locally uniformly in
`t`, and is analytic in `t`. The derivatives in `t` converge to the derivative of the limit. -/
theorem limit_conv {κ : ℕ} (hk : κ / 16 ^ 14 < 2) (hκ : prob.packConv 14 baseTable κ = true)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ t₀ : ℝ, 0 < t₀ →
      Tendsto (fun x : ℝ × ℝ => prob.packVal 14 x.1 x.2 κ) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => prob.packVal 14 x.1 t κ) x.2) (l ×ˢ 𝓝 t₀)
        (𝓝 (deriv g t₀)) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_limit hl fun t₀ ht₀ => ext_conv hk hκ hl hi ht₀
  refine ⟨g, h1, fun t₀ ht₀ => ⟨h2 t₀ ht₀, ?_⟩⟩
  obtain ⟨G, hG, h4⟩ := ext_conv hk hκ hl hi ht₀
  have h5 := h4.mono fun x h => show prob.packVal 14 x.1 x.2 κ = G (HolNear.cpt x) by
    rw [← h, pow_zero, one_mul]
  rw [Filter.EventuallyEq.deriv_eq (h3 t₀ ht₀ G hG h5)]
  exact Ext.tendsto_deriv hl hG h5

end QED.FourLoop.LoopA.Families

end

section

open QED.FourLoop.LoopB.Families
open QED.Algebra.RowCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopA.Families

/-! ### The derivative of a label -/

/-- The constants of these lines are `t`, and no other constant depends on `t`. -/
theorem loops_spec : ∀ k : Fin 2, (nthL loops k).Nodup ∧ (∀ h ∈ nthL loops k, h < 14) ∧
    ∀ h < 14, ((prob.sec k).var h).b = if h ∈ nthL loops k then 1 else 0 := by decide +kernel

variable {d x : ℝ} {κ : ℕ}

/-- **The derivative of a label**: the power of the line with the constant `T` is raised. -/
theorem hasDerivAt_packVal (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {k : Fin 2}
    (hκ : IsSeed 14 11 k κ) : HasDerivAt (fun x => prob.packVal 14 d x κ)
      ((nthL loops k).map fun h =>
        ((6 - (dgt κ h : ℤ) : ℤ) : ℂ) * prob.packVal 14 d x (κ + 16 ^ h)).sum x := by
  obtain ⟨h1, h2, h3⟩ := loops_spec k
  have hK := card_eq k
  have hS : prob.Seed 14 k κ := ⟨hκ.fam, fun a ha => ⟨(hκ.dig a ha).1, by
    have := (hκ.dig a ha).2
    omega⟩, fun a ha hN => hκ.num a ha (lines_eq k ▸ hN)⟩
  have h4 := (shell k).hasDerivAt hd h0 hx (hS.off hK)
  simp only [Prob.packVal_eq hK hκ.fam]
  refine h4.congr_deriv ?_
  have h5 (h : ℕ) (hh : h < 14) : prob.packVal 14 d x (κ + 16 ^ h) =
      prob.val d x k (idx _ κ + Pi.single ⟨h, hh.trans_eq hK.symm⟩ 1) := by
    have h6 := hκ.dig h hh
    have h7 : (κ + 16 ^ h) / 16 ^ 14 = k := (fam_raise hh (by omega)).trans hκ.fam
    rw [Prob.packVal_eq hK h7, idx_add (by omega)]
  rw [← List.sum_toFinset _ h1, ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij_ne_zero (fun h hh _ => ⟨h, (h2 h (List.mem_toFinset.1 hh)).trans_eq
    hK.symm⟩) (fun _ _ _ => Finset.mem_univ _) (fun a _ _ b _ _ hab => congrArg Fin.val hab)
    (fun v _ hv => ?_) fun h hh _ => ?_
  · have h6 : (v : ℕ) ∈ nthL loops k := by
      by_contra h6
      refine hv ?_
      rw [h3 v (v.2.trans_eq hK), ite_eq_right h6]
      simp
    refine ⟨v, List.mem_toFinset.2 h6, ?_, rfl⟩
    rw [h3 v (v.2.trans_eq hK), ite_eq_left h6] at hv
    rw [h5 v (v.2.trans_eq hK)]
    intro h7
    refine hv ?_
    rw [← h7, idx]
    push_cast
    ring
  · have h6 := List.mem_toFinset.1 hh
    rw [h5 h (h2 h h6)]
    simp only
    rw [h3 h (h2 h h6), ite_eq_left h6, idx]
    push_cast
    ring

/-! ### The derivative of a combination -/

/-- **The derivative of a combination** in `x`. -/
def slopeSide (S : Side) : Side :=
  S.flatMap fun v => (v.1, diffX v.2) ::
    ((nthL loops (v.1 / 16 ^ 14)).filter fun h => !Nat.beq (dgt v.1 h) 6).map (raised v.1 v.2)

/-- The labels belong to the two families, with digits between `1` and `13` and at most `6` for
the numerators. -/
def seedsOk (S : Side) : Bool :=
  S.all fun v => Nat.blt (v.1 / 16 ^ 14) 2 && seedOk seedC 56 (v.1 / 16 ^ 14) v.1

theorem seedsOk_spec {S : Side} (h : seedsOk S = true) :
    ∀ v ∈ S, ∃ k : Fin 2, IsSeed 14 11 k v.1 := by
  intro v hv
  have h1 := List.all_eq_true.1 h v hv
  rw [Bool.and_eq_true] at h1
  exact ⟨⟨v.1 / 16 ^ 14, by simpa using h1.1⟩, seedOk_sound (N := 14) seedC_eq rfl h1.2⟩

/-- **The derivative of a combination of labels**, for irrational `d > 0` and each `x > 0`. The
second variable `y` of the coefficients is fixed. -/
theorem hasDerivAt_sideVal (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (y : ℂ) : ∀ {S : Side},
    seedsOk S = true → HasDerivAt (fun x : ℝ => sideVal (prob.packVal 14 d x) (x : ℂ) y S)
      (sideVal (prob.packVal 14 d x) (x : ℂ) y (slopeSide S)) x
  | [], _ => by simpa [sideVal, slopeSide] using hasDerivAt_const x (0 : ℂ)
  | v :: S, h => by
    obtain ⟨k, hk⟩ := seedsOk_spec h v List.mem_cons_self
    have hS : seedsOk S = true := by
      rw [seedsOk, List.all_cons, Bool.and_eq_true] at h
      exact h.2
    have h1 := ((hasDerivAt_eval y x v.2).mul (hasDerivAt_packVal hd h0 hx hk)).add
      (hasDerivAt_sideVal hd h0 hx y hS)
    refine h1.congr_deriv ?_
    have h2 : slopeSide (v :: S) = ((v.1, diffX v.2) :: ((nthL loops (v.1 / 16 ^ 14)).filter
      fun h => !Nat.beq (dgt v.1 h) 6).map (raised v.1 v.2)) ++ slopeSide S := rfl
    rw [h2, sideVal_append, sideVal_cons, hk.fam]
    refine congrArg (· + _) (congrArg (HAdd.hAdd _) ?_)
    clear h1 h2
    induction nthL loops k with
    | nil => simp [sideVal]
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, mul_add, ih, List.filter_cons]
      cases h6 : Nat.beq (dgt v.1 a) 6
      · rw [Bool.not_false, ite_eq_left rfl, List.map_cons, sideVal_cons, raised, eval_map_mul]
        ring
      · rw [Bool.not_true, ite_eq_right Bool.false_ne_true, Nat.eq_of_beq_eq_true h6]
        simp

end QED.FourLoop.LoopA.Families

end

end
