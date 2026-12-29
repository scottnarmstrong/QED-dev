/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.LegTestEq

/-!
# The test of a leg in parts

The test of a leg goes through all columns of the system. For a large system one theorem needs too
much memory. `finPart` and `farPart` test some consecutive columns, and `finCheck_of_parts` and
`farCheck_of_parts` put the parts together.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-- `slopesK` is a test of the polynomials and the rest of the test with the derivatives. -/
theorem slopesK_split {ms : List ℕ} {lim : ℕ} : ∀ (us : List ℕ) (c : List ℕ → Bool),
    slopesK ms lim us c =
      (slopesK ms lim us (fun _ => true) && c (us.map fun x => slopeL x ms x))
  | [], _ => rfl
  | u :: us, c => by
    change and _ (slopeK u ms u fun s => slopesK ms lim us fun l => c (s :: l)) =
      (and _ (slopeK u ms u fun _ => slopesK ms lim us fun _ => true) && _)
    rw [slopeK_eq, slopeK_eq, slopesK_split us, Bool.and_assoc]
    rfl

/-- `logsK` is a test of the polynomials and the rest of the test with the values. -/
theorem logsK_split {ms : List ℕ} {lim : ℕ} : ∀ (L : List (List ℕ))
    (c : List (List ℕ × List ℕ) → Bool),
    logsK ms lim L c = (logsK ms lim L (fun _ => true) && c (valsOf ms L))
  | [], _ => rfl
  | us :: L, c => by
    change slopesK ms lim us (fun ss => logsK ms lim L fun V => c ((us, ss) :: V)) =
      (slopesK ms lim us (fun _ => logsK ms lim L fun _ => true) && _)
    rw [slopesK_split us, slopesK_split us (fun _ => logsK ms lim L fun _ => true),
      logsK_split L, Bool.and_assoc]
    rfl

/-- `treeK` is a test of the polynomials and the rest of the test with the values. -/
theorem treeK_split {ms : List ℕ} {lim : ℕ} : ∀ (W : ITree (Fn (List (List ℕ))))
    (c : ITree Vals → Bool),
    treeK ms lim W c = (treeK ms lim W (fun _ => true) && c (W.map (Fn.map (valsOf ms))))
  | .leaf r, _ => logsK_split r.u _
  | .node m l r, c => by
    change treeK ms lim l (fun a => treeK ms lim r fun b => c (.node m a b)) =
      (treeK ms lim l (fun _ => treeK ms lim r fun _ => true) && _)
    rw [treeK_split l, treeK_split l (fun _ => treeK ms lim r fun _ => true), treeK_split r,
      Bool.and_assoc]
    rfl

/-- The test of two lists of columns, one after the other. -/
theorem columns_append (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree Vals) (S₂ : List Col) : ∀ (S₁ : List Col) (j : ℕ),
    columns P T D s s' Y U (S₁ ++ S₂) j =
      (columns P T D s s' Y U S₁ j && columns P T D s s' Y U S₂ (j + S₁.length))
  | [], _ => rfl
  | c :: S₁, j => by
    change and _ (columns P T D s s' Y U (S₁ ++ S₂) (j + 1)) =
      (and _ (columns P T D s s' Y U S₁ (j + 1)) && _)
    rw [columns_append P T D s s' Y U S₂ S₁, Bool.and_assoc, List.length_cons,
      show j + 1 + S₁.length = j + (S₁.length + 1) by omega]

/-- The test of a leg for two lists of columns, one after the other. -/
theorem legPart_append (S₁ S₂ : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ)
    (j : ℕ) (h₁ : legPart S₁ L bp bn T g j = true)
    (h₂ : legPart S₂ L bp bn T g (j + S₁.length) = true) :
    legPart (S₁ ++ S₂) L bp bn T g j = true := by
  rw [legPart_eq] at h₁ h₂ ⊢
  unfold legColumns at h₁ h₂ ⊢
  rw [bindN_eq, bindN_eq, withPieces_eq, withMasks_eq, bindN_eq, Bool.and_eq_true, slopeK_eq,
    withFun_eq, withWide_eq, treeK_split, Bool.and_eq_true] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  rw [columns_append, Bool.and_eq_true]
  exact ⟨h₁.2.2, h₂.2.2⟩

/-- A test of consecutive columns can be split: the columns from the number `a` on, from the next
`b`
of them and the others. -/
theorem drop_of_append {f : List Col → ℕ → Bool} (hf : ∀ S₁ S₂ j, f S₁ j = true →
    f S₂ (j + S₁.length) = true → f (S₁ ++ S₂) j = true) {S : List Col} {n a b : ℕ}
    (hn : S.length = n) (h : a + b ≤ n) (h₁ : f ((S.drop a).take b) a = true)
    (h₂ : f (S.drop (a + b)) (a + b) = true) : f (S.drop a) a = true := by
  have h₃ : ((S.drop a).take b).length = b := by
    rw [List.length_take, List.length_drop]; omega
  rw [← List.take_append_drop b (S.drop a)]
  refine hf _ _ _ h₁ ?_
  rwa [h₃, List.drop_drop]

/-! ### Legs at finite `x` -/

/-- The test of a leg at finite `x` for two lists of columns, one after the other. -/
theorem finPart_append {L : LegData} (S₁ S₂ : List Col) (j : ℕ) (h₁ : finPart S₁ L j = true)
    (h₂ : finPart S₂ L (j + S₁.length) = true) : finPart (S₁ ++ S₂) L j = true := by
  unfold finPart at h₁ h₂ ⊢
  rw [bindN_eq, bindN_eq, bindN_eq] at h₁ h₂ ⊢
  exact legPart_append S₁ S₂ L _ _ _ _ j h₁ h₂

/-- The columns from the number `a` on, from the next `b` of them and the others. -/
theorem finPart_drop {S : List Col} {L : LegData} {n a b : ℕ} (hn : S.length = n) (h : a + b ≤ n)
    (h₁ : finPart ((S.drop a).take b) L a = true) (h₂ : finPart (S.drop (a + b)) L (a + b) = true) :
    finPart (S.drop a) L a = true :=
  drop_of_append (f := fun S j => finPart S L j) finPart_append hn h h₁ h₂

/-- The last columns. -/
theorem finPart_last {S : List Col} {L : LegData} {n a b : ℕ} (hn : S.length = n) (h : n ≤ a + b)
    (h₁ : finPart ((S.drop a).take b) L a = true) : finPart (S.drop a) L a = true := by
  rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at h₁

/-- **The check of a leg from its parts.** -/
theorem finCheck_of_parts {B : Block} {N : ℕ} {os : List ℕ} {S : List Col} {m₁ m₂ : ℕ}
    (h₁ : B.head N os S = true) (h₂ : B.pow 0 = true)
    (h₃ : B.L.U.all (fun r => and (Nat.beq r.a 0) (Nat.beq r.q (Nat.succ B.L.D))) = true)
    (h₄ : finSizes B.L m₁ m₂ = true) (h₅ : finPart S B.L 0 = true) :
    B.finCheck N os S m₁ m₂ = true := by
  unfold Block.finCheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
  unfold finSizes at h₄
  unfold finPart at h₅
  unfold finTest
  rw [bindN_eq, bindN_eq] at h₄
  rw [bindN_eq, bindN_eq, bindN_eq] at h₅ ⊢
  rw [Bool.and_eq_true]
  exact ⟨h₄, by rwa [legPart_eq] at h₅⟩

/-! ### The last leg -/

/-- The test of the last leg for two lists of columns, one after the other. -/
theorem farPart_append {L : LegData} (S₁ S₂ : List Col) (j : ℕ) (h₁ : farPart S₁ L j = true)
    (h₂ : farPart S₂ L (j + S₁.length) = true) : farPart (S₁ ++ S₂) L j = true := by
  unfold farPart at h₁ h₂ ⊢
  rw [bindN_eq] at h₁ h₂ ⊢
  exact legPart_append S₁ S₂ L _ _ _ _ j h₁ h₂

/-- The columns from the number `a` on, from the next `b` of them and the others. -/
theorem farPart_drop {S : List Col} {L : LegData} {n a b : ℕ} (hn : S.length = n) (h : a + b ≤ n)
    (h₁ : farPart ((S.drop a).take b) L a = true) (h₂ : farPart (S.drop (a + b)) L (a + b) = true) :
    farPart (S.drop a) L a = true :=
  drop_of_append (f := fun S j => farPart S L j) farPart_append hn h h₁ h₂

/-- The last columns. -/
theorem farPart_last {S : List Col} {L : LegData} {n a b : ℕ} (hn : S.length = n) (h : n ≤ a + b)
    (h₁ : farPart ((S.drop a).take b) L a = true) : farPart (S.drop a) L a = true := by
  rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at h₁

/-- **The check of the last leg from its parts.** -/
theorem farCheck_of_parts {B : Block} {A N : ℕ} {os : List ℕ} {S : List Col} {m₁ m₂ : ℕ}
    (h₁ : B.head N os S = true) (h₂ : B.pow A = true)
    (h₃ : B.L.U.all (fun r => Nat.ble r.q (Nat.add B.L.D r.a)) = true)
    (h₄ : farSizes B.L m₁ m₂ = true) (h₅ : farPart S B.L 0 = true) :
    B.farCheck A N os S m₁ m₂ = true := by
  unfold Block.farCheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
  unfold farSizes at h₄
  unfold farPart at h₅
  unfold farTest
  rw [bindN_eq] at h₅ ⊢
  rw [Bool.and_eq_true]
  exact ⟨h₄, by rwa [legPart_eq] at h₅⟩

end

end QED.FourLoop.GroupV.Rows
