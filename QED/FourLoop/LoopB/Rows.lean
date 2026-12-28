/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Rows
public import QED.FourLoop.LoopB.Relations
import Mathlib.Tactic.FinCases

/-!
# The relations of the eight families as rows of a certificate

The labels have fourteen digits, eleven for the lines and three for the numerators, and above them
the number of the family. For each relation of integration by parts of
`QED.FourLoop.LoopB.Families` whose terms are computed by a template:

* `row_fits`, `row_sound`: the relation satisfies the conditions for certificates by rows;
* `zero_row`: the test `zeroT` accepts only labels with the value zero.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

theorem lines_eq (k : Fin 8) : (prob.sec k).N = 11 := by fin_cases k <;> rfl

/-- The labels of the families. -/
abbrev Lab (L : ℕ) : Prop := IsLab 14 11 (· < 8) L

/-- An accepted seed belongs to one of the families, and the powers of the numerators are at most
`0`. -/
theorem seedOk_lab {c : SeedC} (hc : c = SeedC.make 11 7 7) (k : Fin 8) {κ : ℕ}
    (h : seedOk c 56 k κ = true) :
    κ / 16 ^ 14 < 8 ∧ ∀ a < 14, 11 ≤ a → QED.Algebra.CompactCert.dgt κ a ≤ 6 := by
  have h1 := seedOk_sound (N := 14) hc rfl h
  exact ⟨h1.fam ▸ k.2, h1.num⟩

/-- **The conditions which do not depend on the values**, for the relation of the family `k` with
the momenta `i` and `j`. With `fr = false` the mass is `1`. The coefficient with `d - 4` stands at
the seed itself. -/
theorem row_fits (k : Fin 8) {i j : ℕ} {D : ℤ} {fr : Bool} {ts : List QED.Algebra.CompactCert.Term}
    {tp : List Tm} {T : ℕ → Terms} (hD : D ≠ 0) (he : prob.relTerms k (scal k) 0 i j = ts)
    (h : tplOk 14 D fr ts tp = true) (hl : tp.length ≤ 1024) (hT : ∀ κ, T κ = Tpl.body (digK κ) tp)
    {B : QED.Algebra.RowCert.Box} (hB : fr = true → B.D + 1 ≤ B.S) {c : SeedC}
    (hc : c = SeedC.make 11 7 7) : OpFitsAt (16 ^ 14) B Lab (seedOk c 56 k) T :=
  relTerms_fits (card_eq k) hD he h hl hT hB k.2 fun _ => seedOk_sound (N := 14) hc rfl

variable {d t : ℝ}

/-- **The relation holds** for the values of the packed labels. The variables of the certificate are
the square `t` of the mass (if `fr` is `false`, then `t = 1`) and `d - 4`. -/
theorem row_sound (hd : Irr d) (ht : 0 < t) (k : Fin 8) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {D : ℤ} {fr : Bool} {ts : List QED.Algebra.CompactCert.Term} {tp : List Tm} {T : ℕ → Terms}
    (hD : D ≠ 0) (he : prob.relTerms k (scal k) 0 i j = ts) (h : tplOk 14 D fr ts tp = true)
    (hT : ∀ κ, T κ = Tpl.body (digK κ) tp) {x : ℂ} (h1 : fr = true → x = t)
    (h2 : fr = false → t = 1) {c : SeedC} (hc : c = SeedC.make 11 7 7) :
    OpSound (16 ^ 14) (prob.packVal 14 d t) x ((d : ℂ) - 4) (seedOk c 56 k) T :=
  relTerms_opSound (card_eq k) (lines_eq k) (scalOk k) (valued hd ht k) hi hj hD he h hT h1 h2
    fun _ => seedOk_sound (N := 14) hc rfl

/-- The masks of the test for the value zero belong to sectors with the value zero. -/
def zerosIn (zs : List (List ℕ)) : Bool :=
  (List.finRange 8).all fun k => (nthL zs k).all fun m =>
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

/-- The constants of the test of the seeds. -/
def seedC : SeedC := ⟨4238682002231055, 4521260802379792, 2535482437272066, 4238682002231055,
  4521260802379792, 2543179018666498⟩

theorem seedC_eq : seedC = SeedC.make 11 7 7 := by
  have h : ∀ {a b c a' b' c' : ℕ}, a = a' → b = b' → c = c' → ∀ {d e f d' e' f' : ℕ}, d = d' →
      e = e' → f = f' → (⟨a, b, c, d, e, f⟩ : SeedC) = ⟨a', b', c', d', e', f'⟩ := by
    rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The masks of the zero sectors of the eight families: the bit `8` of each line outside the
sector. -/
def masks : List (List ℕ) := [
  [9382356058112, 9380351705088, 9348139450368, 9347996844160, 9347996844040, 8832743374848,
   8832608634880, 8832608632960, 8798249420800, 8798249418760, 8796227272704, 8796227241984,
   586406166528, 586397286400, 586397255680, 552038074496, 552038074376, 552038072456,
   552038041736, 549764204544, 549764202624, 36649861120, 36649828480, 34360262784, 34360262664,
   2290647040, 2290614280],
  [9382356058112, 9380351705088, 9348139450368, 9347996844160, 9347996844040, 9345857226752,
   9345857224832, 8832743374848, 8796227272704, 8796227241984, 586406166528, 586397286400,
   586397255680, 552038074496, 552038074376, 552038072456, 552038041736, 549898452992,
   549898420352, 36515612672, 36515610752, 34360262784, 34360262664, 2156398592, 2156396552],
  [9382356058112, 9380351705088, 9348139450368, 9345983086592, 9345983055872, 8832743374848,
   8832608634880, 8832608632960, 8830587537536, 8830587537416, 8830587535496, 8830587504776,
   8798241030272, 8798241030152, 8796235661312, 8796235628672, 586406166528, 584116076672,
   584116076552, 552038074496, 552038074376, 552038072456, 552038041736, 549764204544,
   549764202624, 36641472512, 36641441792, 34368653312, 34368651272, 2290647040, 2290614280],
  [9348005265408, 9345991966720, 9345983578240, 9345983578120, 9345857226752, 9345857224832,
   8832609189888, 8830595923968, 8830587535488, 8830587535368, 8830587502728, 8830461184000,
   8830461182080, 8830461151360, 8798374723584, 8798249453568, 8798249451528, 8798249420808,
   584115552256, 552046460928, 552045938688, 552045936768, 552045906048, 551903854720,
   551903854600, 551903821960, 36650352640, 36649830400, 36649828480, 36507746432, 36507746312,
   143132672, 143130632],
  [9380217487360, 9348005265408, 9345983053824, 8830595923968, 8830587535488, 8830587535368,
   8830587502728, 8798383636480, 8798375248000, 8798375247880, 8796101412864, 8796101410944,
   584258715648, 584116076672, 584116076552, 552046460928, 551903854720, 551903854600,
   551903821960, 549898455040, 549898453120, 549898422400, 36507222016, 34502903808,
   34502901768, 34502871048, 2290616320, 2290614280],
  [9380208574464, 9348138926080, 9348131094528, 9348005265408, 9347996878848, 9347996876808,
   9347996846088, 8832742850560, 8832735019008, 8832609189888, 8830587535488, 8830587535368,
   8830587502728, 8830461149312, 8830461149192, 8798374725632, 8798374723712, 8798249453568,
   8798249451648, 8798249420928, 586405642240, 586397810688, 586397255680, 586397253760,
   586271981568, 549890588800, 549890588680, 549890556040, 549764202624, 549764202504,
   36649830400, 36649828360, 36507781120, 36507779080, 36507748360, 143130624],
  [9380208574464, 9348138926080, 9348131094528, 8832742850560, 8832735019008, 8830595367040,
   8830595366920, 8830587535488, 8830587535368, 8830587502728, 8798240507904, 8798240505984,
   586405642240, 586397810688, 586263037952, 586263036032, 549898420352, 549898420232,
   549890588800, 549890588680, 549890556040, 36649830400, 36649828360, 36641998848, 36641996808,
   36641966088, 8912896],
  [9380208574464, 9348131094528, 9348005265408, 9347996878848, 9347996876808, 9347996846088,
   8832735019008, 8832609189888, 8830587535488, 8830587535368, 8830587502728, 8830461673600,
   8830461673480, 8798374725632, 8798374723712, 8798248929280, 8798248927360, 8798248896640,
   586397810688, 586397255680, 586397253760, 586271981568, 586271459328, 586271457408,
   586271426688, 549890588800, 549890588680, 549890556040, 549764726912, 549764726792,
   36507781120, 36507779080, 36507748360, 142606336]]

theorem zerosIn_masks : zerosIn masks = true := by decide +kernel

/-- **The test for labels with the value zero** in the eight families. -/
noncomputable def zeroLab : ℕ → Bool := zeroT masks 4803839602528529 1080873293068142728 56

theorem zeroLab_eq (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) {L : ℕ} (hL : Lab L)
    (h : zeroLab L = true) : prob.packVal 14 d t L = 0 :=
  zero_row hd h0 ht zerosIn_masks (by decide +kernel) (by decide +kernel) rfl hL h

end QED.FourLoop.LoopB.Families
