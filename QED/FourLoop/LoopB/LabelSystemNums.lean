/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelSystemParts

/-!
# The numbers of the blocks of a certificate, with one test for all labels

The test `SysCert.numsOk` looks at the labels of all functions of a certificate, and the time grows
with the square of the number of the functions. The labels depend only on the shared tables. Here
they are tested once, and what remains for a certificate is linear in the number of its functions.

* `labelOk`: the test of the labels of one written block;
* `SysCert.numsShort`: the test of the numbers of a certificate, without labels;
* `SysCert.numsOk_of_short`: **`numsOk` follows from both**;
* `SysCert.ok_of_short`, `SysCert.ok_of_parts_short`: **the certificate passes its tests**, in one
  piece or in parts.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert (Side blocksOf)
open QED.FourLoop.LoopB.Families (labsOk)

namespace QED.FourLoop.LoopB.NumberB

variable {K : ℕ} [NeZero K] (N : ℕ) (label : Fin K → ℕ)

/-- The labels of the written block `i` are accepted. -/
def labelOk (i : ℕ) : Bool := labsOk [(0, written N label i)]

/-- The numbers of the blocks: the own block and the functions are written blocks, and the others
are null combinations. -/
def SysCert.numsShort (K N : ℕ) (t : SysTab) (c : SysCert) : Bool :=
  Nat.blt c.b (firstNull K N) && (c.v.all (fun b => Nat.blt b.1 K) &&
    c.r.w.all (fun b => Nat.ble (firstNull K N) b.1 && Nat.blt b.1 t.nB))

variable {N} {label} {t : SysTab} {u : ℕ → Bool} {c : SysCert}

/-- **The test of the numbers from the short test**, if the labels of all written blocks are
accepted. -/
theorem SysCert.numsOk_of_short (hl : allFrom (labelOk N label) 0 (firstNull K N) = true)
    (h : c.numsShort K N t = true) : c.numsOk N label t = true := by
  simp only [SysCert.numsShort, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hK : K < firstNull K N := by rw [firstNull]; omega
  have hw (i : ℕ) (hi : i < firstNull K N) (g : ℕ) : labsOk [(g, written N label i)] = true :=
    allFrom_get hl i (Nat.zero_le i) (by omega)
  have key : ∀ l : List (ℕ × Side), (∀ b ∈ l, labsOk [b] = true) → labsOk l = true := by
    intro l hl
    rw [labsOk, List.all_eq_true]
    intro b hb
    have := hl b hb
    rwa [labsOk, List.all_cons, List.all_nil, Bool.and_true] at this
  simp only [SysCert.numsOk, Bool.and_eq_true]
  refine ⟨h1, h2, h3, key _ fun b hb => ?_⟩
  rw [Passage.Cert.blocks, blocksOf, List.mem_cons] at hb
  obtain rfl | hb := hb
  · exact hw c.b (Nat.blt_eq.mp h1) _
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hb
    have h4 : (c.v.get j).1 < K :=
      Nat.blt_eq.mp (List.all_eq_true.1 h2 _ (List.get_mem c.v j))
    have h5 := hw (c.v.get j).1 (h4.trans hK) (c.v.get j).2
    rw [written, show Nat.blt (c.v.get j).1 K = true from Nat.blt_eq.mpr h4] at h5
    exact h5

/-- **The certificate passes its tests**, with one test of the labels for all certificates. -/
theorem SysCert.ok_of_short (hl : allFrom (labelOk N label) 0 (firstNull K N) = true)
    (nums : c.numsShort K N t = true) (rows : c.r.Ok t u ((c.b, c.r.g₀) :: (c.v ++ c.r.w))) :
    c.Ok N label t u :=
  ⟨SysCert.numsOk_of_short hl nums, rows⟩

/-- **The certificate passes its tests if all parts pass theirs**, with one test of the labels for
all certificates. -/
theorem SysCert.ok_of_parts_short (hl : allFrom (labelOk N label) 0 (firstNull K N) = true)
    (p : SysRows.Cuts) (nums : c.numsShort K N t = true)
    (blocks : c.r.blocksOk t ((c.b, c.r.g₀) :: (c.v ++ c.r.w)) = true)
    (lists : c.r.ls = p.all) (cuts : c.r.cutsOk t p = true)
    (rows : AllBelow (c.r.RowPart t p) (2 ^ p.e) 0)
    (labels : AllBelow (c.r.LabelPart t u p) p.ls.length 0) : c.Ok N label t u :=
  SysCert.ok_of_parts p (SysCert.numsOk_of_short hl nums) blocks lists cuts rows labels

end QED.FourLoop.LoopB.NumberB

end
