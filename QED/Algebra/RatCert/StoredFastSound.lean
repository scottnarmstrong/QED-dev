/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplayFast
public import QED.Algebra.RatCert.StoredSound

/-!
# Stored labels: the faster test

The faster test looks up the entry of a label once and reads the numerators in large blocks that
several labels share. It implies the test of `StoredFun`, so an accepted label has the value of its
functions.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
open QED.Algebra.RowCert (ev)
noncomputable section

/-- The lanes without the large blocks. -/
def StoredLanes.plain : StoredLanes → PlainLanes
  | .z => .z
  | .c d p _ _ f l => .c d p f l.plain
/-- The groups without the large blocks. -/
def StoredGroups.plain : StoredGroups → PlainGroups
  | .z => .z
  | .c g k p n l => .c g k p.plain n.plain l.plain
/-- The stored label without the large blocks. -/
def StoredLabel.plain (t : StoredLabel) : PlainLabel := ⟨t.L, t.V, t.l.plain⟩

private theorem lnAF_eq (x y : ℕ) : ∀ (l : StoredLanes) (i : ℕ), lanesMatch x y l i =
    plainLanesMatch x y l.plain i
  | .z, _ => rfl
  | .c d p _ _ f l, i => congrArg (lazyAnd (checkFunction x y p (i + d) f)) (lnAF_eq x y l (i + d))
private theorem lnTF_eq : ∀ l : StoredLanes, lanesEnd l = plainLanesEnd l.plain
  | .z => rfl
  | .c d _ _ _ _ l => congrArg (Nat.add d) (lnTF_eq l)
private theorem lnSF_eq (r : ℕ) : ∀ l : StoredLanes, lanesFunctionSet l r = plainFunctionSet l.plain
    r
  | .z => rfl
  | .c _ p _ _ _ l => congrArg (Nat.add (twoPow p)) (lnSF_eq r l)
private theorem lnNF_eq (r : ℕ) : ∀ l : StoredLanes, lanesCount l r = plainLanesCount l.plain r
  | .z => rfl
  | .c _ _ _ _ _ l => congrArg Nat.succ (lnNF_eq r l)
private theorem lnDF_eq : ∀ l : StoredLanes, lanesSorted l = plainLanesSorted l.plain
  | .z => rfl
  | .c d p S r f l => by
    have h : StoredLanes.rec (motive := fun _ => Bool) true (fun d _ _ _ _ _ _ =>
        Nat.ble (nat_lit 1) d) l =
      PlainLanes.rec (motive := fun _ => Bool) true (fun d _ _ _ _ => Nat.ble (nat_lit 1) d)
          l.plain := by
      cases l <;> rfl
    exact congrArg₂ lazyAnd h (lnDF_eq l)
private theorem lnMF_eq : ∀ l : StoredLanes, laneSet l = plainLaneSet l.plain
  | .z => rfl
  | .c d _ _ _ _ l => congrArg (fun s => Nat.shiftLeft (Nat.succ s) d) (lnMF_eq l)
private theorem grSF_eq : ∀ l : StoredGroups, storedGroupSet l = plainGroupSet l.plain
  | .z => rfl
  | .c g _ _ _ l => congrArg (Nat.lor (twoPow g)) (grSF_eq l)
private theorem okGsF_eq (G : ℕ) : ∀ (l : StoredGroups) (lo : ℕ), storedGroupsSorted G l lo =
    plainGroupsSorted G l.plain lo
  | .z, _ => rfl
  | .c g _ _ _ l, lo => congrArg (lazyAnd (lazyAnd (Nat.ble lo g) (Nat.ble (Nat.succ g) G)))
      (okGsF_eq G l (g + 1))

/-- The first part of the test does not use the large blocks. -/
theorem checkStoredShape_eq (G : ℕ) (T : ℕ → ℕ) (t : StoredLabel) : checkStoredShape G T t =
    checkPlainShape G T t.plain := by
  obtain ⟨L, ⟨n, B, x⟩, l⟩ := t
  have h1 (l : StoredGroups) : StoredGroups.rec (motive := fun _ => Bool) true (fun g _ p m _ s =>
      lazyAnd (lazyAnd (lazyAnd
      (lanesMatch x (T g) p (nat_lit 0)) (lanesMatch x (T g) m (nat_lit 0)))
          (lazyAnd (lazyAnd (lanesSorted p) (lanesSorted m))
        (Nat.beq (Nat.land (laneSet p) (laneSet m)) (nat_lit 0)))) s) l =
      PlainGroups.rec (motive := fun _ => Bool) true (fun g _ p m _ s => lazyAnd (lazyAnd (lazyAnd
      (plainLanesMatch x (T g) p (nat_lit 0)) (plainLanesMatch x (T g) m (nat_lit 0)))
          (lazyAnd (lazyAnd (plainLanesSorted p) (plainLanesSorted m))
        (Nat.beq (Nat.land (plainLaneSet p) (plainLaneSet m)) (nat_lit 0)))) s) l.plain := by
    induction l with
    | z => rfl
    | c g c p m l ih =>
      refine congrArg₂ lazyAnd ?_ ih
      rw [lnAF_eq, lnAF_eq, lnDF_eq, lnDF_eq, lnMF_eq, lnMF_eq]
  have h2 (l : StoredGroups) : StoredGroups.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ p m _
      s => lanesCount p (lanesCount m s)) l =
      PlainGroups.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ p m _ s => plainLanesCount p
          (plainLanesCount m s)) l.plain := by
    induction l with
    | z => rfl
    | c g c p m l ih =>
      change lanesCount p (lanesCount m _) = plainLanesCount p.plain (plainLanesCount m.plain _)
      rw [lnNF_eq, lnNF_eq, ih]
  have h3 (l : StoredGroups) : StoredGroups.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ p m _
      s => lanesFunctionSet p (lanesFunctionSet m s)) l =
      PlainGroups.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ p m _ s => plainFunctionSet p
          (plainFunctionSet m s)) l.plain := by
    induction l with
    | z => rfl
    | c g c p m l ih =>
      change lanesFunctionSet p (lanesFunctionSet m _) = plainFunctionSet p.plain (plainFunctionSet
          m.plain _)
      rw [lnSF_eq, lnSF_eq, ih]
  change lazyAnd (lazyAnd (storedGroupsSorted G l 0) (Nat.beq (storedGroupSet l) (labelGroups L)))
      (lazyAnd (checkBlocks B) <| lazyAnd (smallPowers n x) <| lazyAnd _
    (lazyAnd (Nat.beq _ n) (Nat.beq (Nat.succ _) (twoPow n)))) = _
  rw [h1, h2, h3, okGsF_eq, grSF_eq]
  rfl

/-- One entry: the numerator read in the large block is the numerator of the function. -/
private theorem entry_plain {Fs : ℕ → Factor} {P : PackParams} {V : StoredValue} {p r i y : ℕ}
    {S : DigitBlock} {f : Cofactor} (hP : checkParams P = true)
    (hB : checkBlocks V.B = true) (hF : checkFunction V.x y p i f = true) (h : functionInside V p S
        r = true)
    (hc : checkCofactor Fs ⟨P.w, P.nz⟩ f = true) (hb : boundsLe (storedLimits P)
        (Nat.add (blockDigitsBounds S (rowCount V p)) (cofactorBounds Fs f)) = true) :
    blockDigits ⟨P.w, P.nz⟩ S (Nat.add r (firstRow V p)) (rowCount V p) = numeratorDigits ⟨P.w,
        P.nz⟩ V p ∧
      blockDigitsBias ⟨P.w, P.nz⟩ S (rowCount V p) = numeratorBias ⟨P.w, P.nz⟩ V p ∧
          blockDigitsBounds S (rowCount V p) = numeratorBounds V p := by
  obtain ⟨n, Bs, x⟩ := V
  obtain ⟨B, hs⟩ : ∃ B, withBlock Bs (shortField x p 448) some none = some B := by
    rcases hs : withBlock Bs (shortField x p 448) some none with _ | B
    · have h1 : functionInside ⟨n, Bs, x⟩ p S r = false := by
        change withBlock Bs (shortField x p 448) _ false = false
        rw [withBlock_eq_option, hs]
        rfl
      rw [h1] at h
      cases h
    · exact ⟨B, rfl⟩
  have hBk : checkBlock B = true := checkBlock_of_withBlock hB hs
  have h1 : lazyAnd (blockInside S r B) (DigitBlock.rec (motive := fun _ => Bool) (fun _ _ _ l2 _ =>
      Nat.ble (Nat.add (shortField x p 464)
      (shortField x p 480)) (twoPow l2)) B) = true := by
    change withBlock Bs (shortField x p 448) _ false = true at h
    rw [withBlock_eq_option, hs] at h
    exact h
  have h2 : blockDigitsBounds S (shortField x p 480) = numeratorBounds ⟨n, Bs, x⟩ p ∧ checkBlock S =
      true ∧ B.b = S.b ∧ B.z = S.z ∧
      S.x / 2 ^ (S.b * S.z * r) % 2 ^ (S.b * S.z * 2 ^ B.l2) = B.x ∧ shortField x p 464 +
          shortField x p 480 ≤ 2 ^ B.l2 := by
    obtain ⟨b', z', l1', l2', X⟩ := S
    obtain ⟨b, z, l1, l2, u⟩ := B
    have h3 : lazyAnd (lazyAnd (lazyAnd (checkBlock ⟨b', z', l1', l2', X⟩) (lazyAnd (Nat.beq b b')
        (Nat.beq z z')))
      (Nat.beq (bitField X (b' * z' * r) (b' * z' * 2 ^ l2)) u)) (Nat.ble (shortField x p 464 +
          shortField x p 480) (2 ^ l2)) = true := h1
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h3
    obtain ⟨⟨⟨h4, rfl, rfl⟩, h5⟩, h6⟩ := h3
    refine ⟨?_, h4, rfl, rfl, ?_, h6⟩
    · rw [numeratorBounds_of_block hs]
      change b + (z <<< 20 + (shortField x p 480) <<< 40) = b + 2 ^ 20 * z + 2 ^ 40 * shortField x p
          480
      simp only [Nat.shiftLeft_eq, Nat.add_assoc, Nat.mul_comm z, Nat.mul_comm (shortField x p 480)]
    · rw [← h5, bitField, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
      rfl
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h2
  have hb' : boundsLe (storedLimits P) (numeratorBounds ⟨n, Bs, x⟩ p + cofactorBounds Fs f) =
      true := by
    rw [← h3]
    exact hb
  obtain ⟨ho, hce, -⟩ := checkFunction_fields hF
  obtain ⟨q, s, dz, de, h9, h10, h11, hcf, -⟩ := cofactorSound Fs ⟨P.w, P.nz⟩ f hc ho hce
  obtain ⟨-, hw, hz, -⟩ := checked_block_bounds hP hB hb' hs h9 h10 h11 hcf
  have hb1 : B.b ≤ P.w := by omega
  have hz1 : B.z ≤ P.nz := by omega
  refine ⟨?_, ?_, h3⟩
  · change bitField (spreadBlock _ S) (rows _ (r + shortField x p 464)) (rows _ (shortField x p
      480)) = withBlock Bs (shortField x p 448) _ 0
    rw [withBlock_eq_option, hs]
    exact block_window h4 hBk h5 h6 h7 hb1 hz1 h8
  · change _ = withBlock Bs (shortField x p 448) _ 0
    rw [withBlock_eq_option, hs]
    obtain ⟨b, z, l1, l2, u⟩ := B
    obtain ⟨b', z', l1', l2', X⟩ := S
    obtain rfl : b = b' := h5
    obtain rfl : z = z' := h6
    rfl

/-- The lanes of one sign: the test and the value do not depend on the place where the numerators
are read. -/
private theorem lanes_plain {Fs : ℕ → Factor} {P : PackParams} {V : StoredValue} {y : ℕ} {b : Bool}
    (C : ℕ) (hP : checkParams P = true)
    (hB : checkBlocks V.B = true) : ∀ (l : StoredLanes) (i : ℕ), plainLanesMatch V.x y l.plain i =
        true →
      lanesBounded Fs V ⟨P.w, P.nz⟩ (storedLimits P) b l = true → plainLanesBounded Fs V ⟨P.w, P.nz⟩
          (storedLimits P) b l.plain = true ∧
        lanesValue V ⟨P.w, P.nz⟩ C b l = plainLanesValue V ⟨P.w, P.nz⟩ C b l.plain
  | .z, _, _, _ => ⟨rfl, rfl⟩
  | .c d p S r f l, i, hA, h => by
    have h1 : lazyAnd (checkFunction V.x y p (i + d) f) (plainLanesMatch V.x y l.plain (i + d)) =
        true := hA
    have h2 : lazyAnd (lazyAnd (functionInside V p S r) (lazyAnd (Bool.rec (motive := fun _ => Bool)
      (Nat.ble (blockDigits ⟨P.w, P.nz⟩ S (Nat.add r (firstRow V p)) (rowCount V p))
          (blockDigitsBias ⟨P.w, P.nz⟩ S (rowCount V p)))
      (Nat.ble (blockDigitsBias ⟨P.w, P.nz⟩ S (rowCount V p)) (blockDigits ⟨P.w, P.nz⟩ S
          (Nat.add r (firstRow V p)) (rowCount V p))) b)
      (lazyAnd (checkCofactor Fs ⟨P.w, P.nz⟩ f) (boundsLe (storedLimits P)
          (Nat.add (blockDigitsBounds S (rowCount V p)) (cofactorBounds Fs f))))))
      (lanesBounded Fs V ⟨P.w, P.nz⟩ (storedLimits P) b l) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1 h2
    obtain ⟨⟨h3, h4, h5, h6⟩, h7⟩ := h2
    obtain ⟨e1, e2, e3⟩ := entry_plain hP hB h1.1 h3 h5 h6
    obtain ⟨h8, h9⟩ := lanes_plain C hP hB l (i + d) h1.2 h7
    rw [e1, e2] at h4
    rw [e3] at h6
    constructor
    · change lazyAnd (lazyAnd (Bool.rec (motive := fun _ => Bool) (Nat.ble (numeratorDigits ⟨P.w,
        P.nz⟩ V p) (numeratorBias ⟨P.w, P.nz⟩ V p))
        (Nat.ble (numeratorBias ⟨P.w, P.nz⟩ V p) (numeratorDigits ⟨P.w, P.nz⟩ V p)) b)
            (lazyAnd (checkCofactor Fs ⟨P.w, P.nz⟩ f)
        (boundsLe (storedLimits P) (Nat.add (numeratorBounds V p) (cofactorBounds Fs f)))))
            (plainLanesBounded Fs V ⟨P.w, P.nz⟩ (storedLimits P) b l.plain) = true
      simp only [lazyAnd_eq, Bool.and_eq_true]
      exact ⟨⟨h4, h5, h6⟩, h8⟩
    · change Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b (blockDigits ⟨P.w, P.nz⟩ S
        (Nat.add r (firstRow V p)) (rowCount V p))
        (blockDigitsBias ⟨P.w, P.nz⟩ S (rowCount V p))) (cofactorValue f)) (lanesValue V ⟨P.w, P.nz⟩
            C b l)) (Nat.mul C d) =
        Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b (numeratorDigits ⟨P.w, P.nz⟩ V p)
            (numeratorBias ⟨P.w, P.nz⟩ V p)) (cofactorValue f))
          (plainLanesValue V ⟨P.w, P.nz⟩ C b l.plain)) (Nat.mul C d)
      rw [e1, e2, h9]

private theorem class_eq {P : PackParams} {c : DigitClass} (h : checkClass P c = true) : c = ⟨P.w,
    P.nz⟩ := by
  obtain ⟨w, nz⟩ := c
  have h1 : lazyAnd (Nat.beq P.w w) (Nat.beq P.nz nz) = true := h
  simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h1
  rw [h1.1, h1.2]

/-- **The faster test implies the test of a stored label in a group.** -/
theorem checkPlainInGroup_of_stored {Fs : ℕ → Factor} {P : ℕ → PackParams} {G g : ℕ} {T : ℕ → ℕ}
    {t : StoredLabel} (hP : checkParams (P g) = true)
    (hi : labelSorted t.L = true) (hA : checkStoredShape G T t = true) (h : checkStoredInGroup Fs P
        g t = true) : checkPlainInGroup Fs P g t.plain = true := by
  rw [checkStoredShape_eq] at hA
  obtain ⟨L, ⟨n, B, x⟩, l⟩ := t
  have h1 : lazyAnd (lazyAnd (plainGroupsSorted G l.plain 0) (Nat.beq (plainGroupSet l.plain)
      (labelGroups L))) (lazyAnd (checkBlocks B) <| lazyAnd (smallPowers n x) <| lazyAnd
    (PlainGroups.rec (motive := fun _ => Bool) true (fun g _ p m _ s =>
        lazyAnd (lazyAnd (lazyAnd (plainLanesMatch x (T g) p (nat_lit 0))
      (plainLanesMatch x (T g) m (nat_lit 0))) (lazyAnd (lazyAnd (plainLanesSorted p)
          (plainLanesSorted m)) (Nat.beq (Nat.land (plainLaneSet p) (plainLaneSet m)) (nat_lit 0))))
          s)
      l.plain) _) = true := hA
  simp only [lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨-, hB, -, h2, -⟩ := h1
  have h3 : lazyAnd (smallLabelFast (P g) g L) (StoredGroups.rec (motive := fun _ => Bool) true
      (fun g' c p n' _ s => Bool.rec s (lazyAnd (lazyAnd
    (checkClass (P g) c) (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (lanesEnd n')) (P g).ts))
    (lazyAnd (lazyAnd (lanesBounded Fs ⟨n, B, x⟩ c (storedLimits (P g)) true p) (lanesBounded Fs ⟨n,
        B, x⟩ c (storedLimits (P g)) false n'))
    (Nat.beq (Nat.add (lanesValue ⟨n, B, x⟩ c (C (P g)) true p) (withGroupValueFast L g false
        (fun v => v) (nat_lit 0)))
      (Nat.add (lanesValue ⟨n, B, x⟩ c (C (P g)) false n') (withGroupValueFast L g true (fun v => v)
          (nat_lit 0))))))) s)
      (Nat.beq g' g)) l) = true := h
  change lazyAnd (smallLabelInGroup (P g) g L) (PlainGroups.rec (motive := fun _ => Bool) true
      (fun g' c p n' _ s => Bool.rec s (lazyAnd (lazyAnd
    (checkClass (P g) c) (lazyAnd (lazyAnd (Nat.ble (Nat.succ (plainLanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (plainLanesEnd n')) (P g).ts))
    (lazyAnd (lazyAnd (plainLanesBounded Fs ⟨n, B, x⟩ c (storedLimits (P g)) true p)
        (plainLanesBounded Fs ⟨n, B, x⟩ c (storedLimits (P g)) false n'))
    (Nat.beq (Nat.add (plainLanesValue ⟨n, B, x⟩ c (C (P g)) true p) (withGroupValue L g false
        (fun v => v) (nat_lit 0)))
      (Nat.add (plainLanesValue ⟨n, B, x⟩ c (C (P g)) false n') (withGroupValue L g true (fun v =>
          v) (nat_lit 0))))))) s)
      (Nat.beq g' g)) l.plain) = true
  rw [lazyAnd_eq, Bool.and_eq_true] at h3 ⊢
  refine ⟨smallLabelInGroup_of_fast h3.1 hi, ?_⟩
  have h4 := h3.2
  clear h3 h hA hi
  induction l with
  | z => rfl
  | c g' c p m l ih =>
    have h5 : lazyAnd (lazyAnd (lazyAnd (plainLanesMatch x (T g') p.plain 0) (plainLanesMatch x
        (T g') m.plain 0)) (lazyAnd (lazyAnd (plainLanesSorted p.plain)
      (plainLanesSorted m.plain)) (Nat.beq (Nat.land (plainLaneSet p.plain) (plainLaneSet m.plain))
          0))) (PlainGroups.rec (motive := fun _ => Bool) true
      (fun g _ p m _ s => lazyAnd (lazyAnd (lazyAnd (plainLanesMatch x (T g) p (nat_lit 0))
          (plainLanesMatch x (T g) m (nat_lit 0)))
      (lazyAnd (lazyAnd (plainLanesSorted p) (plainLanesSorted m))
          (Nat.beq (Nat.land (plainLaneSet p) (plainLaneSet m)) (nat_lit 0)))) s) l.plain) = true :=
          h2
    simp only [lazyAnd_eq, Bool.and_eq_true] at h5
    have ih := ih h5.2
    simp only [StoredGroups.plain]
    rcases hb : Nat.beq g' g with _ | _
    · simp only [hb] at h4 ⊢
      exact ih h4
    · simp only [hb, lazyAnd_eq, Bool.and_eq_true] at h4 ⊢
      obtain ⟨⟨h6, h7, ⟨h8, h9⟩, h10⟩, h11⟩ := h4
      obtain rfl := class_eq h6
      obtain ⟨u1, u2⟩ := lanes_plain (V := ⟨n, B, x⟩) (C (P g)) hP hB p 0 h5.1.1.1 h8
      obtain ⟨v1, v2⟩ := lanes_plain (V := ⟨n, B, x⟩) (C (P g)) hP hB m 0 h5.1.1.2 h9
      rw [u2, v2, withGroupValueFast_eq, withGroupValueFast_eq] at h10
      rw [lnTF_eq, lnTF_eq] at h7
      exact ⟨⟨h6, h7, ⟨u1, v1⟩, h10⟩, ih h11⟩

/-- **An accepted stored label has the value of its functions**, for the faster test. -/
theorem storedLabel_sound {Fs : ℕ → Factor} {P : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ}
    {t : StoredLabel}
    (hP : ∀ g < G, checkParams (P g) = true) (hi : labelSorted t.L = true) (hA : checkStoredShape G
        T t = true)
    (h : ∀ g < G, checkStoredInGroup Fs P g t = true) (J : ℕ → ℂ) (x y : ℂ) (hF : ∀ i < 64,
        ev x y (Fs i).pol ≠ 0) :
    tableValue P G (laneValue Fs J x y T) x y t.L = t.V.val Fs J x y :=
  storedSound Fs P G T t.plain hP (checkStoredShape_eq G T t ▸ hA) (fun g hg =>
      checkPlainInGroup_of_stored (hP g hg) hi hA (h g hg)) J x y hF

end
end QED.Algebra.RatCert.Replay

end
