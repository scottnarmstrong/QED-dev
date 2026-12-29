/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationCells
public import QED.FourLoop.GroupV.Relations.RelationLabels

/-!
# Relation Semantics

How individual packed integration-by-parts terms evaluate as integrals.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- Reads the positive exponent data at the given row of a chunk. -/
def upSeed (a : Dat) (s r : ℕ) := seedU (192 * a.st) s a.U r
/-- Reads the negative exponent data at the given row of a chunk. -/
def downSeed (a : Dat) (s r : ℕ) := seedD (192 * a.st) s a.D r
/-- The packed row with the unshifted seed exponents and row identifiers. -/
def Krow (a : Dat) (s f c r : ℕ) := bytes (base (upSeed a s r) (downSeed a s r)) + rowHead f c r

private theorem Krow_lt {a : Dat} {s f c r : ℕ} (H : Seeds a s f c) (hc : c < NC) (hr : r < 32) :
    Krow a s f c r < 2 ^ 175 := by
  apply row_bound _ H.fam_lt hc hr
  intro j hj
  have h := seedU_le (192 * a.st) s a.U r j
  unfold base upSeed
  omega

/-- The lowest 16 bits of a seed row are zero. -/
theorem Krow_mod (a : Dat) (s f c r : ℕ) : Krow a s f c r % 2 ^ 16 = 0 := by
  unfold Krow bytes rowHead
  rw [show (2 : ℕ) ^ 128 = 2 ^ 112 * 2 ^ 16 by rw [← pow_add],
    show (2 : ℕ) ^ 146 = 2 ^ 130 * 2 ^ 16 by rw [← pow_add], ← mul_assoc, ← mul_assoc, ← add_mul, ←
        add_mul]
  exact Nat.mul_mod_left _ _

/-- If the cells of a segment are a packing of lanes over rows, then the lane of a term is the
lane of its row and position, and zero for unused rows. -/
theorem x_grid {T : Tr} {c g r t : ℕ} {L : ℕ → ℕ → ℕ}
    (h : cells (dat T c) g = pack (192 * (dat T c).st) (dat T c).n (fun i => pack 192 (dat T c).st
        (L i)))
    (hL : ∀ i < (dat T c).n, ∀ j < (dat T c).st, L i j < 2 ^ 191)
    (ht : t < (dat T c).st) :
    Pl.x T ⟨c,g,r,t⟩ = if r < (dat T c).n then L r t else 0 := by
  have hn (i : ℕ) (hi : i < (dat T c).n) : pack 192 (dat T c).st (L i) < 2 ^ (192 * (dat T c).st) :=
    pack_lt fun j hj => (hL i hi j hj).trans (by omega)
  unfold Pl.x rowOf stOf
  rw [h]
  change digit (192 * (dat T c).st) (pack (192 * (dat T c).st) (dat T c).n _) r / 2 ^ (192 * t) % 2
      ^ 191 = _
  by_cases hr : r < (dat T c).n
  · rw [ite_eq_left hr, digit_pack hn hr,
      ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 191 ≤ 192))]
    change digit 192 (pack 192 (dat T c).st (L r)) t % 2 ^ 191 = L r t
    rw [digit_pack (fun j hj => (hL r hr j hj).trans (by omega)) ht, Nat.mod_eq_of_lt (hL r hr t
        ht)]
  · simp only [ite_eq_right hr, digit_pack_out hn (show (dat T c).n ≤ r by omega), Nat.zero_div,
      Nat.zero_mod]

private theorem segI_false {a : Dat} {g s st J : ℕ} {l : List Ln}
    (h : a.s[g]? = some (encI s st J l)) :
    isE a.s g = false := by rw [isE, nth_eq, h]; rfl

private theorem segE_true {a : Dat} {g st cE : ℕ} (h : a.s[g]? = some (encE st cE)) :
    isE a.s g = true := by rw [isE, nth_eq, h]; rfl

/-- Calculates the unsigned coefficient of one integration-by-parts term. -/
def coeffI (s : ℕ) (U D : ℕ → ℕ) (u : Ln) :=
  u.c + weighted u.f (fun j => if s.testBit j then U j else D j)

/-- The byte word encoding zero shift in all 14 exponents. -/
def eUp := pack 8 14 (fun _ => 2)

/-- Every digit of the word `eUp` is `2`. -/
theorem digit_eUp {j : ℕ} (hj : j < 14) : digit 8 eUp j = 2 :=
  digit_pack (fun _ _ => by decide) hj

/-- The word `eUp` has shifts between `-1` and `1`. -/
theorem eUp_ok (j : ℕ) (hj : j < 14) : -1 ≤ upAt eUp j ∧ upAt eUp j ≤ 1 := by
  change -1 ≤ (digit 8 eUp j : ℤ) - 2 ∧ (digit 8 eUp j : ℤ) - 2 ≤ 1
  simp [digit_eUp hj]

private theorem eUp_shift : shift eUp = List.replicate 14 0 := shift_zero _ fun _ => digit_eUp

/-- The contents of a relation lane are the encoding of the coefficient, the shifted label, the
identifier and the sign of the term. -/
theorem fullI_code {a : Dat} {s f c r J t : ℕ} {u : Ln} (hu : LaneOk u) :
    fullI s J u t (upSeed a s r) (downSeed a s r) (Krow a s f c r) =
      code (coeffI s (upSeed a s r) (downSeed a s r) u)
        (label8 f (shiftBytes (upSeed a s r) (downSeed a s r) u.up))
        (J + t + (32 * c + r) * 2 ^ 13) u.neg := by
  unfold fullI constI coeffI Krow rowHead code label8 shiftBytes
  rw [weighted_partition, pack_add, bytes, pack_digit, Nat.mod_eq_of_lt hu.up_lt]
  have h₁ : (2 : ℕ) ^ 128 = 2 ^ 112 * 2 ^ 16 := by rw [← pow_add]
  have h₂ : (2 : ℕ) ^ 146 = 2 ^ 13 * 2 ^ 133 := by rw [← pow_add]
  rw [h₁, h₂]
  ring

/-- The extra lane is the encoding of its coefficient, the unshifted label and its identifier. -/
theorem fullE_code (a : Dat) (s f c r cE : ℕ) :
    Krow a s f c r + Econst cE =
      code cE (label8 f (shiftBytes (upSeed a s r) (downSeed a s r) eUp))
        (16 * 63 * 4 + 2 + (32 * c + r) * 2 ^ 13) false := by
  unfold Econst Krow rowHead code label8
  rw [full_digs]
  have hb : bytes (base (upSeed a s r) (downSeed a s r)) + bytes (fun _ => 2) =
      bytes (shiftBytes (upSeed a s r) (downSeed a s r) eUp) := by
    rw [← bytes_add]
    exact congrArg (· * 2 ^ 16) (pack_congr fun j hj => by rw [shiftBytes, digit_eUp hj])
  have h₁ : (2 : ℕ) ^ 128 = 2 ^ 112 * 2 ^ 16 := by rw [← pow_add]
  have h₂ : (2 : ℕ) ^ 146 = 2 ^ 13 * 2 ^ 133 := by rw [← pow_add]
  rw [h₁, h₂]
  simp only [ite_false, Bool.false_eq_true, add_zero]
  rw [show bytes (base (upSeed a s r) (downSeed a s r)) + (f * (2 ^ 112 * 2 ^ 16) +
      (32 * c + r) * (2 ^ 13 * 2 ^ 133)) +
       (bytes (fun _ => 2) + (16 * 63 * 4 + 2) * 2 ^ 133 + cE) =
       (bytes (base (upSeed a s r) (downSeed a s r)) + bytes (fun _ => 2)) +
       f * (2 ^ 112 * 2 ^ 16) + (32 * c + r) * (2 ^ 13 * 2 ^ 133) +
       (16 * 63 * 4 + 2) * 2 ^ 133 + cE by ring, hb, bytes]
  ring

/-- The coefficient of a term is below `2 ^ 16`. -/
theorem coeffI_lt {a : Dat} {s r : ℕ} {u : Ln} (hu : LaneOk u) :
    coeffI s (upSeed a s r) (downSeed a s r) u < 2 ^ 16 := by
  have h :
      weighted u.f (fun j => if s.testBit j then upSeed a s r j else downSeed a s r j) ≤
        (u.f.map Prod.snd).sum * 7 := by
    rw [← weighted_const]
    exact weighted_le fun _ _ => by split; exact seedU_le ..; exact seedD_le ..
  have hco := hu.co_lt
  unfold coeffI
  omega

/-- The shifted label bytes are below `256`. -/
theorem shiftBytes_lt {a : Dat} {s r up j : ℕ} (hj : j < 14)
    (h : -1 ≤ upAt up j ∧ upAt up j ≤ 1) : shiftBytes (upSeed a s r) (downSeed a s r) up j < 256 :=
        by
  have _ := hj
  change -1 ≤ (digit 8 up j : ℤ) - 2 ∧ (digit 8 up j : ℤ) - 2 ≤ 1 at h
  have hu : upSeed a s r j ≤ 7 := seedU_le ..
  unfold shiftBytes base
  omega

/-- The identifier of a lane is below `2 ^ 57`. -/
theorem meta_lt {c r j : ℕ} (hc : c < NC) (hr : r < 32) (hj : j < 4096) :
    j + (32 * c + r) * 2 ^ 13 < 2 ^ 57 := by rw [NC_eq] at hc; omega

/-- All lanes of a segment of relation terms are below `2 ^ 191`. -/
theorem I_bounds {a : Dat} {s f c J : ℕ} {l : List Ln}
    (H : Seeds a s f c) (hc : c < NC) (hJ : J < 32 * 63) (hlen : l.length ≤ 32)
    (hl : ∀ u ∈ l, LaneOk u) (r : ℕ) (hr : r < a.n) (t : ℕ) :
    lane l (Krow a s f c r) (fun u j => fullI s J u j (upSeed a s r) (downSeed a s r) (Krow a s f c
        r)) t
      < 2 ^ 191 := by
  have hk := Krow_lt H hc (hr.trans_le H.n_le)
  cases t with
  | zero => exact hk.trans (by omega)
  | succ t =>
    simp only [lane]
    by_cases ht : t < l.length
    · rw [indexed_eq _ _ _ ht]
      exact fullI_bound hJ (by omega) (hl _ (List.getElem_mem ht))
        (fun _ _ => seedU_le ..) (fun _ _ => seedD_le ..) hk
    · rw [indexed_none _ _ _ (by omega)]
      positivity

/-- The lanes of the extra segment are below `2 ^ 191`. -/
theorem E_bounds {a : Dat} {s f c cE : ℕ} (H : Seeds a s f c) (hc : c < NC)
    (hE : cE < 2 ^ 16) (r : ℕ) (hr : r < a.n) (t : ℕ) :
    once 1 (Krow a s f c r + Econst cE) t < 2 ^ 191 := by
  apply once_lt
  rw [fullE_code]
  exact (fields hE (label8_lt H.fam_lt (fun j hj => shiftBytes_lt hj (eUp_ok j hj)))
    (meta_lt hc (hr.trans_le H.n_le) (by decide))).1

/-- The signed contribution of a single lane to the row sum. -/
noncomputable def valueAt (T : Tr) (V : ℕ → ℂ) (e : ℂ) (p : Pl) : ℂ :=
  (p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V (p.lab T)

/-- The value of a packed integral label after an exponent shift. -/
noncomputable def shiftedVal (P : Prob) (d : ℝ) (κ : ℕ) (sh : List ℤ) :=
  P.packVal 14 d 1 (κ + shNum 14 sh - 16 ^ 14)

/-- The integral contribution specified by one relation template lane. -/
noncomputable def laneVal (P : Prob) (d : ℝ) (κ s : ℕ) (U D : ℕ → ℕ) (u : Ln) : ℂ :=
  (sgn u.neg : ℂ) * coeffI s U D u * shiftedVal P d κ (shift u.up)

/-- A term with coefficient zero has the value zero. -/
theorem value_zero {T : Tr} {V : ℕ → ℂ} {e : ℂ} {p : Pl} (h : p.co T = 0) :
    valueAt T V e p = 0 := by simp [valueAt, Pl.sc, h]

/-- Evaluates a relation lane using the coefficient and shift in its template. -/
theorem value_I {T : Tr} {s f c g r t J : ℕ} {l : List Ln} {P : Prob} {d : ℝ} {k : ℕ} {fam : List ℕ}
    (hc : c < NC) (ht : t < (dat T c).st) (hf : fam.getD f 0 = k) (H : Seeds (dat T c) s f c)
    (h₂ : 2 ≤ (dat T c).st) (hJ : J < 32 * 63)
    (hseg : (dat T c).s[g]? = some (encI s (dat T c).st J l))
    (hn : l.length < (dat T c).st) (hlen : l.length ≤ 32) (hl : ∀ u ∈ l, LaneOk u) :
    let a := dat T c
    let U := upSeed a s r
    let D := downSeed a s r
    valueAt T (labVal P fam d) ((d : ℂ) - 4) ⟨c,g,r,t⟩ =
      if r < a.n then
        match t with
        | 0 => 0
        | j + 1 => indexed 0 l (fun u _ => laneVal P d (seedLabel k U D) s U D u) j
      else 0 := by
  dsimp only
  have hx := x_grid (cells_I rfl h₂ hc H hseg hn hlen hJ hl)
    (fun i hi j _ => I_bounds H hc hJ hlen hl i hi j) ht (r := r)
  change Pl.x T ⟨c,g,r,t⟩ =
    if r < (dat T c).n then lane l (Krow (dat T c) s f c r)
      (fun u j => fullI s J u j (upSeed (dat T c) s r) (downSeed (dat T c) s r) (Krow (dat T c) s f
          c r)) t
    else 0 at hx
  by_cases hr : r < (dat T c).n
  · rw [ite_eq_left hr] at hx ⊢
    cases t with
    | zero => exact value_zero (by rw [Pl.co, hx]; exact Krow_mod ..)
    | succ j =>
      change _ = indexed 0 l (fun u _ =>
        laneVal P d (seedLabel k (upSeed (dat T c) s r) (downSeed (dat T c) s r)) s
          (upSeed (dat T c) s r) (downSeed (dat T c) s r) u) j
      simp only [lane] at hx
      by_cases hj : j < l.length
      · rw [indexed_eq _ _ _ hj, fullI_code (hl _ (List.getElem_mem hj))] at hx
        rw [indexed_eq _ _ _ hj]
        have hu := hl _ (List.getElem_mem hj)
        have hF := fields (coeffI_lt hu (a := dat T c) (s := s) (r := r))
          (label8_lt H.fam_lt (fun b hb => shiftBytes_lt (a := dat T c) (s := s) (r := r) hb
              (hu.shift_bounds b hb)))
          (meta_lt hc (hr.trans_le H.n_le) (j := J + j) (by omega)) (neg := l[j].neg)
        unfold valueAt Pl.sc Pl.co Pl.lab Pl.neg
        rw [hx, hF.2.1, hF.2.2.1, hF.2.2.2]
        have he : segE T c g = false := segI_false hseg
        rw [he]
        simp only [Bool.false_eq_true, ite_false, mul_one, Int.cast_mul, Int.cast_natCast, labVal]
        rw [unp_shift (U := upSeed (dat T c) s r) (D := downSeed (dat T c) s r) hf (fun _ _ =>
            seedU_le ..) (H.d_five r hr) hu.shift_bounds]
        rfl
      · rw [indexed_none _ _ _ (by omega)] at hx ⊢
        exact value_zero (by simp [Pl.co, hx])
  · rw [ite_eq_right hr] at hx ⊢
    exact value_zero (by simp [Pl.co, hx])

/-- Evaluates the single dimension term at the unshifted integral. -/
theorem value_E {T : Tr} {s f c g r t cE : ℕ} {P : Prob} {d : ℝ} {k : ℕ} {fam : List ℕ}
    (hc : c < NC) (ht : t < (dat T c).st) (hf : fam.getD f 0 = k) (H : Seeds (dat T c) s f c)
    (h₂ : 2 ≤ (dat T c).st) (hE : cE < 2 ^ 16)
    (hseg : (dat T c).s[g]? = some (encE (dat T c).st cE)) :
    valueAt T (labVal P fam d) ((d : ℂ) - 4) ⟨c,g,r,t⟩ =
      if r < (dat T c).n ∧ t = 1 then
        -(cE : ℂ) * ((d : ℂ) - 4) *
          shiftedVal P d (seedLabel k (upSeed (dat T c) s r) (downSeed (dat T c) s r))
            (List.replicate 14 0)
      else 0 := by
  have hx := x_grid (cells_E h₂ hc hE H hseg) (fun i hi j _ => E_bounds H hc hE i hi j) ht (r := r)
  change Pl.x T ⟨c,g,r,t⟩ =
    if r < (dat T c).n then once 1 (Krow (dat T c) s f c r + Econst cE) t else 0 at hx
  by_cases hr : r < (dat T c).n
  · rw [ite_eq_left hr] at hx
    by_cases ht' : t = 1
    · rw [ite_eq_left ⟨hr, ht'⟩]
      rw [once, ite_eq_left ht', fullE_code] at hx
      have hF := fields hE (label8_lt H.fam_lt (fun b hb => shiftBytes_lt (a := dat T c) (s := s) (r
          := r) hb (eUp_ok b hb)))
        (meta_lt hc (hr.trans_le H.n_le) (j := 16 * 63 * 4 + 2) (by decide)) (neg := false)
      unfold valueAt Pl.sc Pl.co Pl.lab Pl.neg
      rw [hx, hF.2.1, hF.2.2.1, hF.2.2.2]
      have he : segE T c g = true := segE_true hseg
      rw [he]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, Int.cast_natCast, labVal]
      rw [unp_shift (U := upSeed (dat T c) s r) (D := downSeed (dat T c) s r) hf (fun _ _ =>
          seedU_le ..) (H.d_five r hr) eUp_ok, eUp_shift]
      unfold shiftedVal
      ring
    · rw [ite_eq_right (fun h => ht' h.2)]
      rw [once, ite_eq_right ht'] at hx
      exact value_zero (by simp [Pl.co, hx])
  · rw [ite_eq_right hr] at hx
    rw [ite_eq_right (fun h => hr h.1)]
    exact value_zero (by simp [Pl.co, hx])

end QED.FourLoop.GroupV.Relations.RelationRowProof
