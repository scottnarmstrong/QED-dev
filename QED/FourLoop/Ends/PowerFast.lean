/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LabelLimit

/-!
# A faster check of the powers of a label

The data of a certificate are stored after evaluation, and the test compares them once.

* `ok_of_okF`, `labOk_of_fast`: **the faster check gives the check** of `PowerCheck` and of
  `LabelLimit`.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.Ends

noncomputable section

/-- The largest amount by which the circuits lower the sum of the powers, by recursion. -/
def hitsF (T : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | c :: cs, s => hitsF T cs (bif Nat.beq (Nat.land T c.2) 0 then s else Nat.add s c.1)

/-- The least amount by which the circuits lower the sum of the powers, by recursion. -/
def redsF (T P : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | c :: cs, s => redsF T P cs (bif Nat.beq (Nat.land T c.2) c.2 then
    (bif Nat.beq (Nat.land P c.2) c.2 then Nat.add s (2 * c.1) else Nat.add s c.1) else s)

/-- The fast count of the hits adds them to the counter `s`. -/
theorem hitsF_eq (T : ℕ) : ∀ (cs : List (ℕ × ℕ)) (s : ℕ), hitsF T cs s = s + hits T cs
  | [], s => rfl
  | c :: cs, s => by
    rw [hitsF, hitsF_eq T cs]
    change _ = s + ((bif Nat.beq (Nat.land T c.2) 0 then 0 else c.1) + hits T cs)
    cases Nat.beq (Nat.land T c.2) 0 <;> simp [Nat.add_assoc]

/-- The fast count of the reductions adds them to the counter `s`. -/
theorem redsF_eq (T P : ℕ) : ∀ (cs : List (ℕ × ℕ)) (s : ℕ), redsF T P cs s = s + reds T P cs
  | [], s => rfl
  | c :: cs, s => by
    rw [redsF, redsF_eq T P cs]
    change _ = s + ((bif Nat.beq (Nat.land T c.2) c.2 then
      (bif Nat.beq (Nat.land P c.2) c.2 then 2 * c.1 else c.1) else 0) + reds T P cs)
    cases Nat.beq (Nat.land T c.2) c.2 <;> cases Nat.beq (Nat.land P c.2) c.2 <;>
      simp [Nat.add_assoc]

/-- The condition for one set, with evaluated data; `d2 = 2 den` and `m = d2 L`. -/
def leafF (R on hv el ph d2 m up : ℕ) (cs : List (ℕ × ℕ)) (T lo hi : ℕ) : Bool :=
  Nat.beq T 0 || Nat.blt (hitsF T cs (Nat.sub m (Nat.mul d2 (nib R (Nat.sub on T))))) lo &&
    (bif Nat.beq (Nat.land T hv) 0 then
      Nat.blt (bif Nat.beq (Nat.land T el) 0 then hi else Nat.add hi up)
        (redsF T ph cs (Nat.mul (Nat.mul 2 d2) (nib R T))) else true)

/-- All sets of lines; a line is given by its bit, its power, and its power counted twice for a
photon. -/
def walkF (f : ℕ → ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], T, lo, hi => f T lo hi
  | l :: ls, T, lo, hi => walkF f ls T lo hi &&
      walkF f ls (Nat.add T l.1) (Nat.add lo l.2.1) (Nat.add hi l.2.2)

/-- The fast walk is the original one. -/
theorem walkF_eq (f : ℕ → ℕ → ℕ → Bool) : ∀ (ls : List Ln) (T lo hi : ℕ),
    walkF f (ls.map fun l => (2 ^ l.i, l.nu, bif l.el then l.nu else 2 * l.nu)) T lo hi =
      walk f ls T lo hi
  | [], _, _, _ => rfl
  | l :: ls, T, lo, hi => by
    rw [List.map_cons, walkF, walkF_eq f ls, walkF_eq f ls]
    rfl

/-- The fast check of a leaf is the original one. -/
theorem leafF_eq (c : Cert) (L R on hv el ph T lo hi : ℕ) :
    leafF R on hv el ph (2 * c.den) (2 * c.den * L) c.up c.cs T lo hi =
      c.leaf L R on hv el ph T lo hi := by
  have h1 : Nat.sub (2 * c.den * L) (Nat.mul (2 * c.den) (nib R (Nat.sub on T))) =
      2 * c.den * (L - nib R (on - T)) := (Nat.mul_sub _ _ _).symm
  rw [leafF, Cert.leaf, hitsF_eq, redsF_eq, h1]
  congr 2
  have h2 : Nat.mul (Nat.mul 2 (2 * c.den)) (nib R T) = 4 * c.den * nib R T := by
    change 2 * (2 * c.den) * _ = _
    rw [← Nat.mul_assoc]
  rw [h2]
  cases Nat.beq (Nat.land T hv) 0 <;> cases Nat.beq (Nat.land T el) 0 <;> rfl

/-- Two lists of triples are equal. -/
def triEq : List (ℕ × ℕ × ℕ) → List Ln → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq a.1 (2 ^ b.i) && Nat.beq a.2.1 b.nu &&
      Nat.beq a.2.2 (bif b.el then b.nu else 2 * b.nu) && triEq l l'
  | _, _ => false

/-- Triples that pass the comparison are the stored form of the lines. -/
theorem triEq_sound : ∀ {l : List (ℕ × ℕ × ℕ)} {l' : List Ln}, triEq l l' = true →
    l = l'.map fun l => (2 ^ l.i, l.nu, bif l.el then l.nu else 2 * l.nu)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [triEq] at h
  | _ :: _, [], h => by simp [triEq] at h
  | (a, b, c) :: l, x :: l', h => by
    simp only [triEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [List.map_cons, ← triEq_sound h4, ← Nat.eq_of_beq_eq_true h1, ← Nat.eq_of_beq_eq_true h2]
    rw [Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h2]

/-- **The check with evaluated data** of a certificate: `ls` are the lines, then the four masks. -/
def okF (c : Cert) (L R : ℕ) (ls : List (ℕ × ℕ × ℕ)) (on hv el ph d2 dL up : ℕ) : Bool :=
  Nat.blt 0 c.den && (Nat.beq (nib R on) L &&
    (c.ls.all (fun l => !(l.el && l.hv)) &&
    (c.cs.all (fun e => !(Nat.beq e.2 0) && Nat.beq (Nat.land e.2 on) e.2) &&
      ((triEq ls c.ls && Nat.beq on (c.mask fun _ => true) && Nat.beq hv (c.mask (·.hv)) &&
        Nat.beq el (c.mask (·.el)) && Nat.beq ph (c.mask fun l => !l.el) &&
        Nat.beq d2 (2 * c.den) && Nat.beq dL (2 * c.den * L) && Nat.beq up c.up) &&
        walkF (leafF R on hv el ph d2 dL up c.cs) ls 0 0 0))))

/-- The check with evaluated data gives the check. -/
theorem ok_of_okF {c : Cert} {L R : ℕ} {ls : List (ℕ × ℕ × ℕ)}
    {on hv el ph d2 dL up : ℕ} (h : okF c L R ls on hv el ph d2 dL up = true) :
    c.ok L R = true := by
  simp only [okF, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, h5⟩ := h
  obtain rfl := triEq_sound a1
  obtain rfl := Nat.eq_of_beq_eq_true a2
  obtain rfl := Nat.eq_of_beq_eq_true a3
  obtain rfl := Nat.eq_of_beq_eq_true a4
  obtain rfl := Nat.eq_of_beq_eq_true a5
  obtain rfl := Nat.eq_of_beq_eq_true a6
  obtain rfl := Nat.eq_of_beq_eq_true a7
  obtain rfl := Nat.eq_of_beq_eq_true a8
  rw [walkF_eq, show leafF R (c.mask fun _ => true) (c.mask (·.hv)) (c.mask (·.el))
    (c.mask fun l => !l.el) (2 * c.den) (2 * c.den * L) c.up c.cs = c.leaf L R
      (c.mask fun _ => true) (c.mask (·.hv)) (c.mask (·.el)) (c.mask fun l => !l.el) from
    funext fun T => funext fun lo => funext fun hi => leafF_eq c L R _ _ _ _ T lo hi] at h5
  simp only [Cert.ok, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Two certificates are equal. -/
def certEq (c c' : Cert) : Bool :=
  Nat.beq c.den c'.den && Nat.beq c.up c'.up && lnEq c.ls c'.ls && csEq c.cs c'.cs
where
  /-- Two lists of lines are equal. -/
  lnEq : List Ln → List Ln → Bool
    | [], [] => true
    | a :: l, b :: l' => Nat.beq a.i b.i && Nat.beq a.nu b.nu && (bif a.el then b.el else !b.el) &&
        (bif a.hv then b.hv else !b.hv) && lnEq l l'
    | _, _ => false
  /-- Two lists of circuits are equal. -/
  csEq : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
    | [], [] => true
    | a :: l, b :: l' => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && csEq l l'
    | _, _ => false

/-- Lists of lines that pass the comparison are equal. -/
theorem lnEq_sound : ∀ {l l' : List Ln}, certEq.lnEq l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [certEq.lnEq] at h
  | _ :: _, [], h => by simp [certEq.lnEq] at h
  | ⟨i, a, e, v⟩ :: l, ⟨j, b, e', v'⟩ :: l', h => by
    simp only [certEq.lnEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    obtain rfl := Nat.eq_of_beq_eq_true h2
    obtain rfl : e = e' := by revert h3; cases e <;> cases e' <;> decide
    obtain rfl : v = v' := by revert h4; cases v <;> cases v' <;> decide
    rw [lnEq_sound h5]

/-- Lists of circuits that pass the comparison are equal. -/
theorem csEq_sound : ∀ {l l' : List (ℕ × ℕ)}, certEq.csEq l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [certEq.csEq] at h
  | _ :: _, [], h => by simp [certEq.csEq] at h
  | (a, b) :: l, (a', b') :: l', h => by
    simp only [certEq.csEq, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, csEq_sound h3]

/-- Certificates that pass the comparison are equal. -/
theorem certEq_sound {c c' : Cert} (h : certEq c c' = true) : c = c' := by
  obtain ⟨a, b, e, f⟩ := c
  obtain ⟨a', b', e', f'⟩ := c'
  simp only [certEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, lnEq_sound h3, csEq_sound h4]

/-- The evaluated data of a certificate: the certificate itself, the lines for the walk, the masks
of all lines, of the heavy lines, of the electrons and of the photons, and the numbers `2 den`,
`2 den L`. -/
structure Flat where
  /-- The certificate. -/
  c : Cert
  /-- The lines. -/
  ls : List (ℕ × ℕ × ℕ)
  /-- All lines. -/
  on : ℕ
  /-- The heavy lines. -/
  hv : ℕ
  /-- The electrons on the mass shell. -/
  el : ℕ
  /-- The photons. -/
  ph : ℕ
  /-- Twice the denominator. -/
  d2 : ℕ
  /-- Twice the denominator times the number of loops. -/
  dL : ℕ

/-- The check of a certificate with its evaluated data. -/
def Flat.ok (a : Flat) (c : Cert) (L R : ℕ) : Bool :=
  certEq c a.c && okF a.c L R a.ls a.on a.hv a.el a.ph a.d2 a.dL a.c.up

/-- The check of a flat certificate gives the check of the certificate. -/
theorem Flat.ok_sound {a : Flat} {c : Cert} {L R : ℕ} (h : a.ok c L R = true) :
    c.ok L R = true := by
  rw [Flat.ok, Bool.and_eq_true] at h
  rw [certEq_sound h.1]
  exact ok_of_okF h.2

/-- **The check of a label** with evaluated data. -/
def labFast (S : Sec) (L R κ : ℕ) (e : Lab) (a : Flat) : Bool :=
  ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) &&
  numOk S L κ e && a.ok (e.cert S L κ) L R

/-- The fast check of a label gives the check of the label. -/
theorem labOk_of_fast {S : Sec} {L R κ : ℕ} {e : Lab} {a : Flat}
    (h : labFast S L R κ e a = true) : labOk S L R κ e = true := by
  rw [labFast, Bool.and_eq_true] at h
  rw [labOk, Bool.and_eq_true]
  exact ⟨h.1, Flat.ok_sound h.2⟩

end

end QED.FourLoop.Ends

end
