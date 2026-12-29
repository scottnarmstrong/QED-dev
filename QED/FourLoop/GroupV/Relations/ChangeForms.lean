/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeDigits

/-!
# Change Forms

Specifications for packed polynomial forms and the checks on their terms.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.ChangeProof
noncomputable section

/-- The packed host stores the packed variables of the corresponding sector. -/
theorem hd_vs (k : ℕ) : (hdOf k).vs = (prob.sec k).vars.map hvOf := rfl

private theorem host_length : ∀ k : Fin 17, (prob.sec k).vars.length = 14 := by decide +kernel

/-- The header of each of the 17 sectors has 14 variables. -/
theorem hd_length {k : ℕ} (hk : k < 17) : (hdOf k).vs.length = 14 := by
  rw [hd_vs, List.length_map]
  exact host_length ⟨k, hk⟩

/-- Each of the 17 sectors has 14 variables. -/
theorem sec_length {k : ℕ} (hk : k < 17) : (prob.sec k).K = 14 := sec_K ⟨k, hk⟩
/-- Each of the 17 sectors has 11 lines. -/
theorem sec_lines {k : ℕ} (hk : k < 17) : (prob.sec k).N = 11 := sec_N ⟨k, hk⟩

private theorem hvN_getD (l : List HV) (i : ℕ) : hvN l i = l.getD i ⟨[], [], 0⟩ := by
  induction l generalizing i with
  | nil => rfl
  | cons w l ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (List.getD_cons_succ ..).symm

/-- A valid packed host index reads the corresponding sector variable. -/
theorem hd_var {k i : ℕ} (hk : k < 17) (hi : i < 14) :
    hvN (hdOf k).vs i = hvOf ((prob.sec k).var i) := by
  have hl := host_length ⟨k, hk⟩
  change (prob.sec k).vars.length = 14 at hl
  rw [hvN_getD, hd_vs]
  simp [Sec.var, List.getD_eq_getElem?_getD, hl, hi]

private theorem andBits_one (s e : ℕ) : Nat.land (Nat.shiftRight s e) 1 = s / 2 ^ e % 2 := by
  exact (Nat.and_one_is_mod _).trans (by change (s >>> e) % 2 = _; rw [Nat.shiftRight_eq_div_pow])

/-- Reads an 800-bit word by division and remainder. -/
theorem at8_digit (q i : ℕ) : at8 q i = q / (2 ^ 800) ^ i % 2 ^ 800 := by
  have hp : ∀ n : ℕ, Nat.pow 2 n = 2 ^ n := fun _ => rfl
  unfold at8 lineMask
  generalize (800 : ℕ) = n
  rw [hp n]
  change Nat.land (q >>> (n * i)) (2 ^ n - 1) = _
  rw [land_mod, Nat.shiftRight_eq_div_pow, pow_mul]

private theorem ixK_key : ∀ i : Fin 15, i.val ≠ 0 → ixK (keyI i) = i.val := by decide +kernel

/-- The keys `keyI i` of the 15 indices `i` are different. -/
theorem keyI_inj : Function.Injective (fun i : Fin 15 => keyI i) := by decide +kernel

/-- A term with the key of the index `i` has the variable index `0` if `i = 0` and else `i + 1`,
with its coefficient. -/
theorem term_gs (t : Ft) {i : Fin 15} (hi : t.kc.1 = keyI i) :
    t.gs = (if i.val = 0 then 0 else i.val + 1, t.kc.2) := by
  have key_zero : ∀ i : Fin 15, keyI i = 0 ↔ i.val = 0 := by decide +kernel
  have hiK := ixK_key i
  cases t <;> simp only [Ft.kc] at hi <;>
    simp only [Ft.gs, Ft.kc, hi, key_zero] <;> split <;> simp_all

/-- The unsigned representative of a term's signed coefficient. -/
def termNat (t : Ft) : ℕ :=
  match t with
  | .p _ m => m + 1
  | .n _ m => 2 ^ 800 - (m + 1)

/-- The sum of the packed contributions of a list of form terms. -/
def formNat (q : ℕ) (f : List Ft) : ℕ :=
  (f.map fun t => termNat t * at8 q t.gs.1).sum

private theorem formS_cons (q : ℕ) (t : Ft) (f : List Ft) (lo m : ℕ)
    (k : ℕ → Bool) (acc : ℕ) :
    formS q (t :: f) lo m k acc = true ↔
    let key := t.kc.1
    let i := ixF key
    lo ≤ key ∧ i ≤ 14 ∧ key = keyI i ∧ t.kc.2.natAbs ≤ m ∧
      formS q f (key + 1) (m - t.kc.2.natAbs) k
        (acc + termNat t * at8 q (if i = 0 then 0 else i + 1)) = true := by
  have hab (z : ℕ) : ((z : ℤ) + 1).natAbs = z + 1 :=
    Int.natAbs_natCast (z + 1)
  have hp : ∀ n : ℕ, Nat.pow 2 n = 2 ^ n := fun _ => rfl
  have hnf (key : ℕ) (h : ixF key ≠ 0) : Nat.beq (ixF key) 0 = false :=
    beq_eq_false_iff_ne.2 h
  cases t with
  | p key z =>
    by_cases h : ixF key = 0
    · simp only [formS, Ft.kc, h, termNat, hab, keyI, Nat.beq_refl,
        andB_true, Nat.beq_eq, Nat.ble_eq, ↓reduceIte, Nat.succ_eq_add_one]
      rfl
    · simp only [formS, Ft.kc, h, termNat, hab, keyI,
        hnf key h, andB_true, Nat.beq_eq, Nat.ble_eq,
        ↓reduceIte, Nat.succ_eq_add_one]
      rfl
  | n key z =>
    by_cases h : ixF key = 0
    · simp only [formS, Ft.kc, h, termNat, Int.natAbs_neg, hab, keyI,
        Nat.beq_refl, andB_true, Nat.beq_eq, Nat.ble_eq, ↓reduceIte, Nat.succ_eq_add_one, hp]
      generalize (800 : ℕ) = m
      rfl
    · simp only [formS, Ft.kc, h, termNat, Int.natAbs_neg, hab, keyI,
        hnf key h, andB_true, Nat.beq_eq, Nat.ble_eq,
        ↓reduceIte, Nat.succ_eq_add_one, hp]
      generalize (800 : ℕ) = m
      rfl

/-- Conditions on the keys, order, and total coefficient magnitude of a form. -/
structure ValidForm (lo m : ℕ) (f : List Ft) : Prop where
  lower : ∀ t ∈ f, lo ≤ t.kc.1
  keys : ∀ t ∈ f, ∃ i : Fin 15, t.kc.1 = keyI i
  sorted : (f.map fun t => t.kc.1).Pairwise (· < ·)
  bound : (f.map fun t => t.kc.2.natAbs).sum ≤ m

/-- The empty list of terms is a valid form. -/
theorem ValidForm.nil (lo m : ℕ) : ValidForm lo m [] :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Acceptance certifies the form terms and their contribution to the accumulator. -/
theorem formS_spec {q : ℕ} {f : List Ft} {lo m : ℕ} {k : ℕ → Bool} {acc : ℕ}
    (h : formS q f lo m k acc = true) :
    ValidForm lo m f ∧ k (acc + formNat q f) = true := by
  induction f generalizing lo m acc with
  | nil => exact ⟨ValidForm.nil .., by simpa [formNat, formS] using h⟩
  | cons t f ih =>
    obtain ⟨hlo, hi, hk, hb, htail⟩ := (formS_cons ..).1 h
    let i : Fin 15 := ⟨ixF t.kc.1, by omega⟩
    have hkey : t.kc.1 = keyI i := hk
    have hgs := congrArg Prod.fst (term_gs t hkey)
    obtain ⟨hv, he⟩ := ih htail
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hlo
      · have := hv.lower u hu
        omega
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨i, hkey⟩
      · exact hv.keys u hu
    · rw [List.map_cons, List.pairwise_cons]
      exact ⟨fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        have := hv.lower u hu
        omega, hv.sorted⟩
    · simp only [List.map_cons, List.sum_cons]
      have := hv.bound
      omega
    · change t.gs.1 = (if ixF t.kc.1 = 0 then 0 else ixF t.kc.1 + 1) at hgs
      simpa only [← hgs, Nat.add_assoc, formNat, List.map_cons, List.sum_cons] using he

/-- Reads the line flag stored in the low bit of byte `a`. -/
def lineBit (s a : ℕ) : ℕ := s / 256 ^ a % 2

/-- The lowest bit of byte `a` of `s` is `lineBit s a`. -/
theorem andBits_line (s a : ℕ) : Nat.land (Nat.shiftRight s (Nat.mul 8 a)) 1 = lineBit s a := by
  rw [andBits_one, lineBit]
  change s / 2 ^ (8 * a) % 2 = s / (2 ^ 8) ^ a % 2
  rw [pow_mul]

/-- The packed initial accumulator determined by the parameter coefficient. -/
def startForm (c : ℕ × ℕ) : ℕ := (c.2 + lineMinus) * (2 ^ 768 - 2 ^ 736)

/-- The pulled polynomial with the packed external-momentum correction. -/
def pullForm (w : HV) (x : List ℕ) (c : ℕ × ℕ) : ℕ := pull w x + (c.1 + lineMinus) * lineSquare

/-- The form check certifies the form or line condition at each variable index. -/
theorem formsOk_spec {q s : ℕ} {x : List ℕ} {vs : List HV}
    {ec : List (ℕ × ℕ)} {fs : List (List Ft)} {a : ℕ}
    (h : formsOk q s x vs ec fs a = true) :
    a + vs.length = 14 ∧ ec.length = vs.length ∧ fs.length = vs.length ∧
    ∀ i < vs.length,
      let c := ec.getD i (128, 128)
      let f := fs.getD i []
      ValidForm 0 40 f ∧
        (lineBit s (a + i) ≠ 1 →
          c.1 ≤ 255 ∧ c.2 ≤ 255 ∧
          Nat.land (startForm c + formNat q f) lineMask =
            Nat.land (pullForm (hvN vs i) x c) lineMask) := by
  induction vs generalizing a ec fs with
  | nil =>
    cases ec <;> cases fs <;> simp_all [formsOk, andB_true]
  | cons w vs ih =>
    cases ec with
    | nil => cases h
    | cons c ec =>
      cases fs with
      | nil => cases h
      | cons f fs =>
        change andB (Bool.rec _ _ _) (formsOk q s x vs ec fs (a + 1)) = true at h
        obtain ⟨hhead, htail⟩ := (andB_true ..).1 h
        obtain ⟨hlen, hec, hfs, hrec⟩ := ih htail
        refine ⟨by simp only [List.length_cons]; omega, by simp [hec], by simp [hfs], ?_⟩
        intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          by_cases hb : lineBit s a = 1
          · have hbeq : (Nat.land (Nat.shiftRight s (Nat.mul 8 a)) 1).beq 1 = true :=
              by rw [Nat.beq_eq, andBits_line, hb]
            rw [hbeq] at hhead
            cases f with
            | nil => exact ⟨ValidForm.nil .., fun h => (h hb).elim⟩
            | cons t f => cases hhead
          · have hbeq : (Nat.land (Nat.shiftRight s (Nat.mul 8 a)) 1).beq 1 = false := by
              rw [andBits_line]
              exact beq_eq_false_iff_ne.2 hb
            rw [hbeq] at hhead
            change andB _ (andB _ (formS q f 0 40 _ _)) = true at hhead
            obtain ⟨h₁, h₂, hcheck⟩ := by simpa only [andB_true] using hhead
            obtain ⟨hv, ht⟩ := formS_spec hcheck
            have hp : ∀ n : ℕ, Nat.pow 2 n = 2 ^ n := fun _ => rfl
            simp only [hp, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at ht
            unfold startForm
            generalize (768 : ℕ) = m at ht ⊢
            generalize (736 : ℕ) = k at ht ⊢
            exact ⟨hv, fun _ => ⟨Nat.le_of_ble_eq_true h₁, Nat.le_of_ble_eq_true h₂,
              Nat.eq_of_beq_eq_true ht⟩⟩
        | succ i =>
          have hh := hrec i (by simpa using hi)
          simpa only [List.getD_cons_succ, Nat.add_right_comm a 1 i, Nat.add_assoc,
            Nat.add_comm 1 i, hvN] using hh

/-- The function `lsumN` is the sum of the values of `f` over the list. -/
theorem lsumN_eq (ls : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    lsumN ls f = (ls.map f).sum := by
  induction ls <;> simp_all [lsumN]

/-- The function `grpS` is the sum of the first entries of the groups. -/
theorem grpS_eq (grp : List (ℕ × ℕ × ℕ)) : grpS grp = (grp.map Prod.fst).sum := by
  induction grp <;> simp_all [grpS]

/-- Extracts the component checks from an accepted packed change. -/
theorem okF_spec {p : PC} {H H' : HD} {f0 : ℕ} (h : p.okF H H' f0 = true) :
    f0 < 32 ∧ rowsOk p.x = true ∧ rowsOk p.y = true ∧ invOk p.x p.y = true ∧
    linesOk H.vs H'.q H'.l p.x p.ls 0 0 = true ∧ spanN H'.p p.E p.ls p.C = true ∧
    p.l1 = lsumN p.ls (fun w => 256 ^ w.1) ∧
    formsOk H'.q p.l1 p.x H.vs p.ec p.fs 0 = true ∧
    p.gb = (6 * (0x0101010101010101010101010101 - lsumN p.ls (fun w => 256 ^ w.2)) +
      (f0 <<< 112)) <<< 16 ∧
    grpOk p.ls p.grp = true ∧ p.grp.length ≤ 60 ∧
    grpS p.grp = 0xff0000 * p.l1 + (0xffffff <<< 146) := by
  have hl (l : List (ℕ × ℕ × ℕ)) : List.rec 0 (fun _ _ n => Nat.succ n) l = l.length := by
    induction l <;> simp_all
  simp only [PC.okF, andB_true, Nat.beq_eq, Nat.ble_eq, hl] at h
  exact ⟨by have := h.1; omega, h.2⟩

end
end QED.FourLoop.GroupV.Relations.ChangeProof
