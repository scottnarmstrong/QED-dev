/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.PowerFast
public import QED.FourLoop.Ends.EdgeRate
public import QED.FourLoop.Ends.FarRate

/-!
# The checks at the ends for tables of labels

The walk over all sets of lines is the expensive part of each check. Here it is written with the
recursors of the lists and with operations on natural numbers only, so that the kernel evaluates it
without unfolding other definitions. The certificates come with evaluated data (`Flat`).

* `Flat.okR`: the check of a certificate, with `Flat.okR_sound`;
* `labR`, `edgeR`, `plainR`, `numR`, `prodR`: the checks of a label on the mass shell, near the mass
  shell, and far from it, each with the theorem that it gives the check it replaces.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.Ends

noncomputable section

/-- The digit `x` in base `16`. -/
def nibR (R x : ℕ) : ℕ := Nat.land (Nat.shiftRight R (Nat.mul 4 x)) 15

/-- `hitsF` with the recursor of the lists. -/
def hitsR (T : ℕ) (cs : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (fun s => s)
    (fun c _ ih s => ih (Bool.rec (Nat.add s c.1) s (Nat.beq (Nat.land T c.2) 0))) cs

/-- `redsF` with the recursor of the lists. -/
def redsR (T P : ℕ) (cs : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (fun s => s)
    (fun c _ ih s => ih (Bool.rec s
      (Bool.rec (Nat.add s c.1) (Nat.add s (Nat.mul 2 c.1)) (Nat.beq (Nat.land P c.2) c.2))
      (Nat.beq (Nat.land T c.2) c.2))) cs

/-- `leafF` with the recursor of the truth values. -/
def leafR (R on hv el ph d2 m up : ℕ) (cs : List (ℕ × ℕ)) (T lo hi : ℕ) : Bool :=
  Bool.rec (Bool.rec false (Bool.rec true
      (Nat.blt (Bool.rec (Nat.add hi up) hi (Nat.beq (Nat.land T el) 0))
        (redsR T ph cs (Nat.mul (Nat.mul 2 d2) (nibR R T)))) (Nat.beq (Nat.land T hv) 0))
    (Nat.blt (hitsR T cs (Nat.sub m (Nat.mul d2 (nibR R (Nat.sub on T))))) lo)) true (Nat.beq T 0)

/-- `walkF` with the recursor of the lists. -/
def walkR (f : ℕ → ℕ → ℕ → Bool) (ls : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec f (fun l _ ih T lo hi => Bool.rec false
    (ih (Nat.add T l.1) (Nat.add lo l.2.1) (Nat.add hi l.2.2)) (ih T lo hi)) ls

/-- The recursive form of the digits is the original one. -/
theorem nibR_eq (R x : ℕ) : nibR R x = nib R x := by
  change (R >>> (4 * x)) &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The recursive count of the hits is the fast one. -/
theorem hitsR_eq (T : ℕ) : ∀ (cs : List (ℕ × ℕ)) (s : ℕ), hitsR T cs s = hitsF T cs s
  | [], _ => rfl
  | c :: cs, s => by
    rw [hitsF, ← hitsR_eq T cs]
    change hitsR T cs _ = _
    cases Nat.beq (Nat.land T c.2) 0 <;> rfl

/-- The recursive count of the reductions is the fast one. -/
theorem redsR_eq (T P : ℕ) : ∀ (cs : List (ℕ × ℕ)) (s : ℕ), redsR T P cs s = redsF T P cs s
  | [], _ => rfl
  | c :: cs, s => by
    rw [redsF, ← redsR_eq T P cs]
    change redsR T P cs _ = _
    cases Nat.beq (Nat.land T c.2) c.2 <;> cases Nat.beq (Nat.land P c.2) c.2 <;> rfl

/-- The recursive check of a leaf is the fast one. -/
theorem leafR_eq (R on hv el ph d2 m up : ℕ) (cs : List (ℕ × ℕ)) (T lo hi : ℕ) :
    leafR R on hv el ph d2 m up cs T lo hi = leafF R on hv el ph d2 m up cs T lo hi := by
  rw [leafR, leafF, hitsR_eq, redsR_eq, nibR_eq, nibR_eq]
  cases Nat.beq T 0 <;> cases Nat.beq (Nat.land T hv) 0 <;> cases Nat.beq (Nat.land T el) 0 <;>
    cases Nat.blt (hitsF T cs (Nat.sub m (Nat.mul d2 (nib R (Nat.sub on T))))) lo <;> rfl

/-- The recursive walk is the fast one. -/
theorem walkR_eq (f : ℕ → ℕ → ℕ → Bool) : ∀ (ls : List (ℕ × ℕ × ℕ)) (T lo hi : ℕ),
    walkR f ls T lo hi = walkF f ls T lo hi
  | [], _, _, _ => rfl
  | l :: ls, T, lo, hi => by
    rw [walkF, ← walkR_eq f ls, ← walkR_eq f ls]
    change (Bool.rec false (walkR f ls (Nat.add T l.1) (Nat.add lo l.2.1) (Nat.add hi l.2.2))
      (walkR f ls T lo hi) : Bool) = _
    cases walkR f ls T lo hi <;> rfl

/-- **The check of a certificate** with evaluated data and the fast walk. -/
def Flat.okR (a : Flat) (c : Cert) (L R : ℕ) : Bool :=
  certEq c a.c && (Nat.blt 0 a.c.den && (Nat.beq (nibR R a.on) L &&
    (a.c.ls.all (fun l => !(l.el && l.hv)) &&
    (a.c.cs.all (fun e => !(Nat.beq e.2 0) && Nat.beq (Nat.land e.2 a.on) e.2) &&
      ((triEq a.ls a.c.ls && Nat.beq a.on (a.c.mask fun _ => true) &&
        Nat.beq a.hv (a.c.mask (·.hv)) && Nat.beq a.el (a.c.mask (·.el)) &&
        Nat.beq a.ph (a.c.mask fun l => !l.el) && Nat.beq a.d2 (2 * a.c.den) &&
        Nat.beq a.dL (2 * a.c.den * L) && Nat.beq a.c.up a.c.up) &&
        walkR (leafR R a.on a.hv a.el a.ph a.d2 a.dL a.c.up a.c.cs) a.ls 0 0 0)))))

/-- The recursive check of a flat certificate gives the check of the certificate. -/
theorem Flat.okR_sound {a : Flat} {c : Cert} {L R : ℕ} (h : a.okR c L R = true) :
    c.ok L R = true := by
  refine Flat.ok_sound (a := a) ?_
  rw [okR, nibR_eq, walkR_eq, show leafR R a.on a.hv a.el a.ph a.d2 a.dL a.c.up a.c.cs =
    leafF R a.on a.hv a.el a.ph a.d2 a.dL a.c.up a.c.cs from
      funext fun T => funext fun lo => funext fun hi => leafR_eq _ _ _ _ _ _ _ _ _ T lo hi] at h
  exact h

/-- The check of the lines of a family for the label `κ`. -/
def linesOk (S : Sec) (L κ : ℕ) : Bool :=
  (List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)

/-- The check of a label on the mass shell. -/
def labR (S : Sec) (L R κ : ℕ) (e : Lab) (a : Flat) : Bool :=
  linesOk S L κ && numOk S L κ e && a.okR (e.cert S L κ) L R

/-- The check of a row gives the check of a label on the mass shell. -/
theorem labOk_of_labR {S : Sec} {L R κ : ℕ} {e : Lab} {a : Flat}
    (h : labR S L R κ e a = true) : labOk S L R κ e = true := by
  rw [labR, Bool.and_eq_true] at h
  rw [labOk, Bool.and_eq_true]
  exact ⟨h.1, Flat.okR_sound h.2⟩

/-- The check of a label near the mass shell. -/
def edgeR (S : Sec) (L R κ den : ℕ) (es : List (ℕ × ℕ)) (a : Flat) : Bool :=
  linesOk S L κ && ((List.range S.M).all fun a => Nat.beq (dgt κ (S.N + a)) 6) &&
  (es.all fun e => Nat.blt e.2 S.N && Nat.blt 6 (dgt κ e.2) &&
    !decide ((S.var e.2).u.getD L 0 = 0)) &&
  a.okR ⟨den, lines S L κ den, 0, es.map fun e => (e.1, 2 ^ e.2)⟩ L R

/-- The check of a row gives the check of a label below the mass shell. -/
theorem edgeOk_of_edgeR {S : Sec} {L R κ den : ℕ} {es : List (ℕ × ℕ)} {a : Flat}
    (h : edgeR S L R κ den es a = true) : edgeOk S L R κ den es = true := by
  rw [edgeR, Bool.and_eq_true] at h
  rw [edgeOk, Bool.and_eq_true]
  exact ⟨h.1, Flat.okR_sound h.2⟩

/-- The check of the powers far from the mass shell. -/
def farR (S : Sec) (L R κ den : ℕ) (cs : List (ℕ × List (ℕ × ℤ))) (a : Flat) : Bool :=
  a.okR ⟨den, lines (noExt L S) L κ den, 0, masks cs⟩ L R

/-- The check of a row gives the check of a label at infinity. -/
theorem farOk_of_farR {S : Sec} {L R κ den : ℕ} {cs : List (ℕ × List (ℕ × ℤ))} {a : Flat}
    (h : farR S L R κ den cs a = true) : farOk S L R κ den cs = true := Flat.okR_sound h

/-- The check of a label without a numerator far from the mass shell. -/
def plainR (S : Sec) (L R κ den q : ℕ) (cr : List (ℕ × List (ℕ × ℤ))) (a : Flat) : Bool :=
  farLines S L κ none && Nat.beq (wtL cr) q && farCirc S L [] 1 cr && farR S L R κ den cr a

/-- The check of a row gives the check at infinity of a label without a numerator. -/
theorem farPlain_of_plainR {S : Sec} {L R κ den q : ℕ} {cr : List (ℕ × List (ℕ × ℤ))} {a : Flat}
    (h : plainR S L R κ den q cr a = true) : farPlain S L R κ den q cr = true := by
  rw [plainR, Bool.and_eq_true] at h
  rw [farPlain, Bool.and_eq_true]
  exact ⟨h.1, farOk_of_farR h.2⟩

/-- The check of a label with a numerator far from the mass shell, with the evaluated data of its
certificates. -/
def numR (S : Sec) (L R κ den q b₀ : ℕ) (a b : ℤ)
    (cr cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))) (e e1 e2 e3 : Flat) : Bool :=
  farLines S L κ (some b₀) && Nat.beq (2 * wtL cv) den && Nat.beq (2 * wtL cw) den &&
  farCirc S L (S.var b₀).u a cv && farCirc S L (S.var b₀).v b cw &&
  farCirc S L [] 1 (cr ++ c1 ++ c2 ++ c3) &&
  (Nat.beq (wtL cr) q && farR S L R κ den (cr ++ cv ++ cw) e) &&
  (decide (a * b = 0) || Nat.beq (wtL c1) (q + den) && farR S L R κ den c1 e1) &&
  (decide (a = 0) || Nat.beq (2 * wtL c2) (2 * q + den) && farR S L R κ den (c2 ++ cw) e2) &&
  (decide (b = 0) || Nat.beq (2 * wtL c3) (2 * q + den) && farR S L R κ den (c3 ++ cv) e3)

/-- The check of a row gives the check at infinity of a label with a numerator. -/
theorem farNum_of_numR {S : Sec} {L R κ den q b₀ : ℕ} {a b : ℤ}
    {cr cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))} {e e1 e2 e3 : Flat}
    (h : numR S L R κ den q b₀ a b cr cv cw c1 c2 c3 e e1 e2 e3 = true) :
    farNum S L R κ den q b₀ a b cr cv cw c1 c2 c3 = true := by
  simp only [numR, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [farNum, Bool.and_eq_true, Bool.or_eq_true]
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨⟨⟨h1, h2, farOk_of_farR h3⟩, h4.imp_right fun h => ⟨h.1, farOk_of_farR h.2⟩⟩,
    h5.imp_right fun h => ⟨h.1, farOk_of_farR h.2⟩⟩, h6.imp_right fun h => ⟨h.1, farOk_of_farR h.2⟩⟩

/-- The check of a label with a numerator that contains a line, far from the mass shell, with the
evaluated data of its certificates. -/
def prodR (S : Sec) (L R κ den q b₀ i r : ℕ) (c a b : ℤ)
    (cr cv cw c1 : List (ℕ × List (ℕ × ℤ))) (e e1 : Flat) : Bool :=
  farLines S L κ (some b₀) && Nat.beq (2 * wtL cv) den && Nat.beq (2 * wtL cw) den &&
  farCirc S L (S.var b₀).u a cv && farCirc S L (S.var b₀).v b cw && farCirc S L [] 1 (cr ++ c1) &&
  Nat.beq (wtL cr) q && farR S L R κ den (cr ++ cv ++ cw) e &&
  Nat.blt i S.N && Nat.blt 6 (dgt κ i) && decide ((S.var i).u.getD L 0 = 0) &&
  ((List.range L).all fun j => decide ((S.var b₀).u.getD j 0 = c * (S.var i).u.getD j 0)) &&
  Nat.ble r den && Nat.beq (wtL c1 + r) (q + den) &&
  farR S L R κ den (c1 ++ [(r, [(i, 1)])]) e1

/-- The check of a row gives the check at infinity of a label with a product. -/
theorem farProd_of_prodR {S : Sec} {L R κ den q b₀ i r : ℕ} {c a b : ℤ}
    {cr cv cw c1 : List (ℕ × List (ℕ × ℤ))} {e e1 : Flat}
    (h : prodR S L R κ den q b₀ i r c a b cr cv cw c1 e e1 = true) :
    farProd S L R κ den q b₀ i r c a b cr cv cw c1 = true := by
  rw [prodR] at h
  rw [farProd]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, farOk_of_farR h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, farOk_of_farR h9⟩

end

end QED.FourLoop.Ends
