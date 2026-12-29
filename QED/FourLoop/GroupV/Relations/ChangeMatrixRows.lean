/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeDigits

/-!
# Change Matrix Rows

Decoding packed matrix rows and relating their dot products to signed coefficients.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The base used to store the 32-bit coefficient lanes. -/
abbrev LBase : ℤ := 2 ^ 32

/-- Encodes a linear form in the lanes assigned to the five momenta. -/
def lin (f : Fin 5 → ℤ) : ℤ := ∑ i, f i * LBase ^ eL i

private theorem modSum {α : Type*} {B : ℤ} (s : Finset α) (f g : α → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD B]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD B] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Sums the coefficients mapped to a given lane. -/
def place {α : Type*} [Fintype α] {n : ℕ} (loc : α → Fin n) (f : α → ℤ) (j : Fin n) : ℤ :=
  ∑ i, if j = loc i then f i else 0

/-- The positional sum of the coefficients placed in their lanes is the sum of each coefficient
times the power of its lane. -/
theorem encode_place {α : Type*} [Fintype α] {n : ℕ} (loc : α → Fin n)
    (f : α → ℤ) (B : ℤ) :
    encode B (place loc f) = ∑ i, f i * B ^ (loc i).val := by
  classical
  simp only [encode, place, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- If the placement is injective, then the lane of `i` holds the coefficient of `i`. -/
theorem place_hit {α : Type*} [Fintype α] {n : ℕ} {loc : α → Fin n}
    (hl : Function.Injective loc) (f : α → ℤ) (i : α) : place loc f (loc i) = f i := by
  classical
  simp [place, hl.eq_iff]

/-- If the placement is injective and all coefficients are at most `B` in absolute value, then so
is every lane. -/
theorem place_bound {α : Type*} [Fintype α] {n : ℕ} {loc : α → Fin n}
    (hl : Function.Injective loc) {B : ℤ} (hB : 0 ≤ B) {f : α → ℤ}
    (hf : ∀ i, |f i| ≤ B) (j : Fin n) : |place loc f j| ≤ B := by
  classical
  by_cases h : ∃ i, loc i = j
  · obtain ⟨i, rfl⟩ := h
    rw [place_hit hl]
    exact hf i
  · simpa [place, show ∀ i, j ≠ loc i from fun i hi => h ⟨i, hi.symm⟩] using hB

/-- The five momenta have different lanes. -/
theorem eL_injective : Function.Injective (fun i : Fin 5 => eL i) := by decide
/-- The lanes of the five momenta are below `25`. -/
theorem eL_lt : ∀ i : Fin 5, eL i < 25 := by decide

/-- The lane of a momentum index, as an index into the full coefficient vector. -/
def locL (i : Fin 5) : Fin 25 := ⟨eL i, eL_lt i⟩

private theorem lin_encode (f : Fin 5 → ℤ) : lin f = encode LBase (place locL f) :=
  (encode_place locL f LBase).symm

/-- Two linear forms whose coefficients differ by less than the lane base and whose packed values
agree modulo `2 ^ 800` are equal. -/
theorem lin_inj {f g : Fin 5 → ℤ} {B : ℤ} (hB : 0 ≤ B) (hB' : B < LBase)
    (hb : ∀ i, |f i - g i| ≤ B) (h : lin f ≡ lin g [ZMOD 2 ^ 800]) : f = g := by
  have hl : Function.Injective locL := fun i j h => eL_injective (congrArg Fin.val h)
  have he : place locL f = place locL g := by
    refine encode_inj (by positivity) _ _ (fun j => lt_of_le_of_lt ?_ hB') ?_
    · have heq : place locL f j - place locL g j = place locL (fun i => f i - g i) j := by
        simp only [place, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      rw [heq]
      exact place_bound hl hB hb j
    · rw [← lin_encode, ← lin_encode]
      simpa only [LBase, ← pow_mul] using h
  funext i
  have := congrFun he (locL i)
  simpa only [place_hit hl] using this

private theorem pack_all_digits (B : ℕ) (hB : 0 < B) (n r : ℕ) (hr : r < B ^ n) :
    pack B (fun i : Fin n => r / B ^ i.val % B) = r := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simp [pack, show r = 0 by omega]
  | succ n ih =>
    rw [pack_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ,
      Nat.mul_comm (B ^ _) B, ← Nat.div_div_eq_div_mul]
    have h : r / B < B ^ n := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [pow_succ] using hr)
    rw [ih _ h]
    exact Nat.mod_add_div _ _

private theorem row_mask_digits : ∀ j : Fin 45,
    (255 * lineOnes) / 256 ^ j.val % 256 = if ∃ i : Fin 5, 4 * eL i = j.val then 255 else 0 := by
  decide +kernel

private theorem row_mask_lt : 255 * lineOnes < 256 ^ 45 := by decide +kernel

private theorem row_byte_land (r m j : ℕ) :
    (r &&& m) / 256 ^ j % 256 = (r / 256 ^ j % 256) &&& (m / 256 ^ j % 256) := by
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- Reads the biased byte for a momentum from a packed matrix row. -/
def byte (r i : ℕ) : ℕ := r / 2 ^ (32 * eL i) % 256

private theorem byte_lt (r i : ℕ) : byte r i < 256 := Nat.mod_lt _ (by decide)

private theorem row_byte (r : ℕ) (i : Fin 5) : r / 256 ^ (4 * eL i) % 256 = byte r i := by
  change r / (2 ^ 8) ^ (4 * eL i) % 256 = r / 2 ^ (32 * eL i) % 256
  rw [← pow_mul, ← Nat.mul_assoc]

/-- A row unchanged by its mask is the sum of its five packed bytes. -/
theorem row_reconstruct (r : ℕ) (hr : Nat.land r (255 * lineOnes) = r) :
    r = ∑ i : Fin 5, byte r i * 2 ^ (32 * eL i) := by
  classical
  have hle : r ≤ 255 * lineOnes := hr ▸ Nat.and_le_right (n := r) (m := 255 * lineOnes)
  have hrlt := hle.trans_lt row_mask_lt
  have hloc : ∀ i : Fin 5, 4 * eL i < 45 := by decide
  let loc (i : Fin 5) : Fin 45 := ⟨4 * eL i, hloc i⟩
  have hinj : Function.Injective loc := by
    intro i j h
    have h' : 4 * eL i = 4 * eL j := congrArg Fin.val h
    apply eL_injective
    change eL i = eL j
    omega
  calc
    r = pack 256 (fun j : Fin 45 => r / 256 ^ j.val % 256) :=
      (pack_all_digits 256 (by decide) 45 r hrlt).symm
    _ = ∑ j : Fin 45, ∑ i : Fin 5, if j = loc i then byte r i * 256 ^ (4 * eL i) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : ∃ i, loc i = j
      · obtain ⟨i, rfl⟩ := hij
        simp only [hinj.eq_iff]
        simp [loc, row_byte]
      · have hd : r / 256 ^ j.val % 256 = 0 := by
          have hh := congrArg (fun t => t / 256 ^ j.val % 256) hr
          change (r &&& (255 * lineOnes)) / 256 ^ j.val % 256 = _ at hh
          rw [row_byte_land, row_mask_digits,
            ite_eq_right (fun ⟨i, hi⟩ => hij ⟨i, Fin.ext hi⟩), Nat.and_zero] at hh
          exact hh.symm
        simp [hd, show ∀ i, j ≠ loc i from fun i hi => hij ⟨i, hi.symm⟩]
    _ = _ := by
      rw [sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine sum_congr rfl fun i _ => ?_
      change _ * (2 ^ 8) ^ (4 * eL i) = _
      rw [← pow_mul, ← Nat.mul_assoc]

/-- Acceptance gives the dimensions, byte constraints, and fixed external row. -/
theorem rows_spec {x : List ℕ} (h : rowsOk x = true) :
    x.length = 5 ∧ (∀ r ∈ x, Nat.land r (255 * lineOnes) = r) ∧
      x.getD 4 0 = 128 * lineOnes + 2 ^ 352 := by
  have hl (x : List ℕ) : List.rec 0 (fun _ _ n => Nat.succ n) x = x.length := by
    induction x <;> simp_all
  have hm (x : List ℕ) :
      List.rec true (fun r _ ih => andB (Nat.beq (Nat.land r (Nat.mul 255 lineOnes)) r) ih)
          x = true ↔
        ∀ r ∈ x, Nat.land r (255 * lineOnes) = r := by
    induction x <;> simp_all [andB_true]
  have he (x : List ℕ) :
      List.rec 0 (fun r t ih => List.rec r (fun _ _ _ => ih) t) x = x.getLastD 0 := by
    induction x with
    | nil => rfl
    | cons r t ih =>
      cases t with
      | nil => rfl
      | cons s t =>
        rw [List.getLastD_cons]
        change _ = List.getLastD (s :: t) 0 at ih ⊢
        exact ih
  rw [rowsOk, andB_true, andB_true, hl, hm, he] at h
  obtain ⟨h1,h2,h3⟩ := h
  have hn := Nat.eq_of_beq_eq_true h1
  refine ⟨hn,h2,?_⟩
  have hp : ∀ n : ℕ, Nat.pow 2 n = 2 ^ n := fun _ => rfl
  simp only [hp, Nat.add_eq, Nat.mul_eq] at h3
  generalize lineOnes = o at h3 ⊢
  generalize (352 : ℕ) = m at h3 ⊢
  have heq : x.getLastD 0 = 128 * o + 2 ^ m := Nat.eq_of_beq_eq_true h3
  simpa [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hn] using heq

/-- The entry of a decoded matrix is the byte of the packed row minus `128`. -/
theorem ent_matX {x : List ℕ} {a j : ℕ} (ha : a < x.length) (hj : j < 5) :
    ent (matX x) a j = (byte (x.getD a 0) j : ℤ) - 128 := by
  simp [ent, matX, byte, List.getD_eq_getElem?_getD, ha, hj]

/-- The entries of a decoded matrix are at most `128` in absolute value. -/
theorem ent_bound {x : List ℕ} {a j : ℕ} (ha : a < x.length) (hj : j < 5) :
    |ent (matX x) a j| ≤ 128 := by
  rw [ent_matX ha hj, abs_le]
  have := byte_lt (x.getD a 0) j
  omega

/-- If the rows pass the test `rowsOk`, then the last row of the matrix is the unit vector of the
external momentum. -/
theorem row_last {x : List ℕ} (h : rowsOk x = true) (j : Fin 5) :
    ent (matX x) 4 j = if j.val = 4 then 1 else 0 := by
  obtain ⟨hl, _, hr⟩ := rows_spec h
  rw [ent_matX (by omega) j.isLt, hr]
  revert j
  decide +kernel

/-- The power `2 ^ (32 * i)` is the `i`-th power of the lane base. -/
theorem cast_pow32 (i : ℕ) : ((2 ^ (32 * i) : ℕ) : ℤ) = LBase ^ i := by
  simp [← pow_mul]

private theorem lin_bias : lin (fun _ => 128) = 128 * (lineOnes : ℤ) := by decide +kernel

/-- A packed row with its bias removed encodes the signed row modulo the word base. -/
theorem row_mod {x : List ℕ} {a : ℕ} (ha : a < x.length)
    (hm : ∀ r ∈ x, Nat.land r (255 * lineOnes) = r) :
    ((x.getD a 0 + lineBias : ℕ) : ℤ) ≡ lin (fun j => ent (matX x) a j) [ZMOD 2 ^ 800] := by
  have hr : Nat.land (x.getD a 0) (255 * lineOnes) = x.getD a 0 :=
    hm _ (by simp [List.getD_eq_getElem?_getD, ha])
  have hn : (lineBias : ℤ) = 2 ^ 800 - 128 * (lineOnes : ℤ) := by decide +kernel
  rw [Nat.cast_add, hn]
  rw [show (x.getD a 0 : ℤ) + (2 ^ 800 - 128 * (lineOnes : ℤ)) =
    (x.getD a 0 : ℤ) - 128 * (lineOnes : ℤ) + 2 ^ 800 by abel, Int.add_modulus_modEq_iff]
  have hx : (x.getD a 0 : ℤ) = ((∑ i : Fin 5, byte (x.getD a 0) i * 2 ^ (32 * eL i) : ℕ) : ℤ) :=
    congrArg Int.ofNat (row_reconstruct _ hr)
  push_cast at hx
  have hex : lin (fun j => (byte (x.getD a 0) j : ℤ)) = (x.getD a 0 : ℤ) := by
    simpa only [lin, LBase, pow_mul] using hx.symm
  rw [← hex, ← lin_bias]
  have he : lin (fun j => ent (matX x) a j) =
      lin (fun j => (byte (x.getD a 0) j : ℤ)) - lin (fun _ => 128) := by
    simp [ent_matX ha (Fin.isLt _), lin, sub_mul, Finset.sum_sub_distrib]
  rw [he]

private theorem dotN_sum {u x : List ℕ} (h : u.length = x.length) :
    dotN u x = ∑ a : Fin u.length, u.getD a 0 * (x.getD a 0 + lineBias) := by
  induction u generalizing x with
  | nil => simp [dotN]
  | cons c u ih =>
    cases x with
    | nil => simp at h
    | cons r x =>
      change _ = ∑ a : Fin (u.length + 1), _
      rw [Fin.sum_univ_succ]
      change c * (r + lineBias) + dotN u x = _
      rw [ih (by simpa using h)]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]

/-- The packed dot product encodes the signed linear combination of matrix rows. -/
theorem dot_mod {x u : List ℕ} {f : List ℤ}
    (hx : x.length = 5) (hm : ∀ r ∈ x, Nat.land r (255 * lineOnes) = r)
    (hu : u.length = 5) (hf : ∀ i : Fin 5, (u.getD i 0 : ℤ) ≡ f.getD i 0 [ZMOD 2 ^ 800]) :
    (dotN u x : ℤ) ≡ lin (fun j => pullX 4 (matX x) f j) [ZMOD 2 ^ 800] := by
  have he : dotN u x = ∑ a : Fin 5, u.getD a 0 * (x.getD a 0 + lineBias) := by
    have hsum := dotN_sum (u := u) (x := x) (hu.trans hx.symm)
    rw [hu] at hsum
    exact hsum
  rw [he]
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  have hs := modSum univ _ _ (fun (a : Fin 5) _ =>
    (hf a).mul (row_mod (show a.val < x.length by rw [hx]; exact a.isLt) hm))
  refine hs.trans ?_
  suffices he : (∑ a : Fin 5, f.getD a 0 * lin (fun j => ent (matX x) a j)) =
      lin (fun j => pullX 4 (matX x) f j) by rw [he]
  simp only [lin, pullX, sumR_eq, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]

private theorem dgX_mod (r e : ℕ) :
    (dgX r e : ℤ) ≡ (↑(r / 2 ^ e % 256) : ℤ) - 128 [ZMOD 2 ^ 800] := by
  have hn : (lineMinus : ℤ) = 2 ^ 800 - 128 := by decide +kernel
  have hmask : Nat.land (Nat.shiftRight r e) 255 = r / 2 ^ e % 256 := by
    calc
      _ = (r >>> e) % 2 ^ 8 := land_mod _ 8
      _ = _ := by rw [Nat.shiftRight_eq_div_pow]; rfl
  rw [dgX, hmask]
  change (↑(r / 2 ^ e % 256 + lineMinus) : ℤ) ≡ _ [ZMOD 2 ^ 800]
  rw [Nat.cast_add, hn]
  simpa only [zero_add, sub_eq_add_neg] using
    (Int.ModEq.refl (↑(r / 2 ^ e % 256) : ℤ)).add
      (Int.modulus_modEq_zero.sub (Int.ModEq.refl (128 : ℤ)))

/-- The function `digX` gives five entries. -/
theorem digX_len (r : ℕ) : (digX r).length = 5 := rfl

/-- Each decoded entry is congruent to its signed matrix entry. -/
theorem digX_mod (r : ℕ) (j : Fin 5) :
    ((digX r).getD j 0 : ℤ) ≡ (byte r j : ℤ) - 128 [ZMOD 2 ^ 800] := by
  have key : (digX r).getD j 0 = dgX r (32 * eL j) := by fin_cases j <;> simp [digX, eL]
  rw [key]
  exact dgX_mod _ _

end QED.FourLoop.GroupV.Relations.ChangeProof
