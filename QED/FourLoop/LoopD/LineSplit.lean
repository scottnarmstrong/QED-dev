/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineContext
public import QED.FourLoop.LoopD.Products
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the open line as a sum of convergent products

The identities hold for the open line alone, before any integration. The indices of the photons are
replaced by letters.

* `IsLines`, `Outer`, `termVal`: the lines, the letters and the trace of a product;
* `lineP`, `lineM`, `lineS`: the open line with one insertion along the external momentum, with two
  spatial insertions, and without insertion;
* `split_one`: `lineP` and `lineS` are the sum of `oneTerms` and of the odd products `oddTerms`;
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom Term ix sl el IsForm one countF_site one_idx one_vec trace_prop)

namespace QED.FourLoop.LoopD

variable {F : Type*} [Field F]

/-- The electron lines and the lines `k_j ^ 2 + 1` as functions of the scalar products. -/
structure IsLines (B : Mom → Mom → F) (ℓ : ℕ → F) : Prop where
  electron : ∀ j : Fin 3, ℓ (4 + j.val) = LoopC.lineD B (LoopC.ext + k j)
  low : ∀ j : Fin 3, ℓ (11 + j.val) = LoopC.lineD B (k j)
  ne : ∀ i, ℓ i ≠ 0

/-- The letters in the place of the indices of the photons: the inner indices `4` and `5` stay, and
the other indices are paired. -/
structure Outer (σ : ℕ → Letter Mom) : Prop where
  four : σ 4 = .idx 4
  five : σ 5 = .idx 5
  free : ∀ q, q = 4 ∨ q = 5 → one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3) = 0
  paired : ∀ q, one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3) = 0 ∨
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3) = 2

/-- **The trace of a product** of the open line, divided by its lines. -/
def termVal (d : F) (B : Mom → Mom → F) (ℓ : ℕ → F) (σ : ℕ → Letter Mom) (τ : Term) : F :=
  τ.coef * wordTrace d B 1 (τ.word.map (Factor.sub σ)) * (τ.den.map fun i => (ℓ i)⁻¹).prod

/-- A propagator with an insertion. -/
def insert₁ (j : Fin 3) (z : Factor Mom) : Term :=
  ⟨1, [el (k j), z, el (k j)], [4 + j.val, 4 + j.val]⟩

/-- A propagator with two insertions. -/
def insert₂ (j : Fin 3) (z z' : Factor Mom) : Term :=
  ⟨1, [el (k j), z, el (k j), z', el (k j)], [4 + j.val, 4 + j.val, 4 + j.val]⟩

/-- The open line with one insertion of the external momentum. -/
def lineP : List Term := (List.finRange 3).map fun j =>
  openTerm [.prop LoopC.ext] (Function.update plain j (insert₁ j pp))

/-- The external momentum in front of the open line without insertion. -/
def lineS : Term := openTerm [pp] plain

/-- Two insertions on the open line, `z` to the left of `z'`. -/
def pairPlain (front : List (Factor Mom)) (z z' : Factor Mom) : List Term :=
  (List.finRange 3).flatMap fun i => ((List.finRange 3).filter (i ≤ ·)).map fun j =>
    openTerm front (if i = j then Function.update plain i (insert₂ i z z') else
      Function.update (Function.update plain i (insert₁ i z)) j (insert₁ j z'))

/-- The open line with two spatial insertions. -/
def lineM : List Term :=
  ((spatial 4).flatMap fun z => (spatial 5).flatMap fun z' =>
    pairPlain [.prop LoopC.ext, z, z'] z z') ++
  (spatial 4).flatMap fun z => pairPlain [.prop LoopC.ext] z z

/-- The choices with exactly one factor of the external momentum. -/
def unitChoices : List (Fin 3 → Fin 4) := [![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- **The odd products**: an odd number of factors of the photon momenta. -/
def oddTerms : List Term :=
  join ⟨-1, [], []⟩ (openTerm [pp] fun j => part j 0) ::
    unitChoices.map fun c => join ⟨-1, [], []⟩ (openTerm [] fun j => part j (c j))

variable {d : F} {B : Mom → Mom → F} {ℓ : ℕ → F} {σ : ℕ → Letter Mom}

/-- A product at one line, with the rest of the word around it. -/
def slotVal (d : F) (B : Mom → Mom → F) (ℓ : ℕ → F) (σ : ℕ → Letter Mom)
    (a c : List (Factor Mom)) (t : Term) : F :=
  t.coef * wordTrace d B 1 (a ++ (t.word.map (Factor.sub σ) ++ c)) *
    (t.den.map fun i => (ℓ i)⁻¹).prod

theorem termVal_join (n : ℤ) (τ : Term) :
    termVal d B ℓ σ (join ⟨n, [], []⟩ τ) = n * termVal d B ℓ σ τ := by
  simp only [termVal, join, List.nil_append, Int.cast_mul]
  ring

/-- **The open line** with its three parts. -/
theorem termVal_open (front : List (Factor Mom)) (S : Fin 3 → Term) :
    termVal d B ℓ σ (openTerm front S) = (S 0).coef * (S 1).coef * (S 2).coef *
      wordTrace d B 1 (front.map (Factor.sub σ) ++ .site (σ 0) :: ((S 0).word.map (Factor.sub σ) ++
        .site (σ 1) :: ((S 1).word.map (Factor.sub σ) ++ .site (σ 2) ::
          ((S 2).word.map (Factor.sub σ) ++ [.site (σ 3)])))) *
      (((S 0).den.map fun i => (ℓ i)⁻¹).prod * ((S 1).den.map fun i => (ℓ i)⁻¹).prod *
        ((S 2).den.map fun i => (ℓ i)⁻¹).prod) := by
  have h : openTerm front S = ⟨(S 0).coef * ((S 1).coef * (S 2).coef), front ++ ix 0 ::
      ((S 0).word ++ ix 1 :: ((S 1).word ++ ix 2 :: ((S 2).word ++ [ix 3]))),
      (S 0).den ++ ((S 1).den ++ (S 2).den)⟩ := by
    simp [openTerm, join, List.finRange_succ]
  rw [h, termVal]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, Int.cast_mul,
    show ∀ q, (ix q).sub σ = .site (σ q) from fun _ => rfl]
  ring

/-- **The expansion of one line** at any place. -/
theorem slot_expand (hB : IsForm B) (hℓ : IsLines B ℓ) (j : Fin 3) {a c : List (Factor Mom)}
    (hp : PairedF (a ++ c)) :
    slotVal d B ℓ σ a c (plain j) = slotVal d B ℓ σ a c (part j 0) +
        slotVal d B ℓ σ a c (part j 1) + slotVal d B ℓ σ a c (part j 2) ∧
      slotVal d B ℓ σ a c (insert₁ j pp) = -(slotVal d B ℓ σ a c (part j 1) +
        2 * slotVal d B ℓ σ a c (part j 2) + slotVal d B ℓ σ a c (part j 3)) := by
  have h1 : LoopC.lineD B (LoopC.ext + k j) ≠ 0 := hℓ.electron j ▸ hℓ.ne _
  have h2 : LoopC.lineD B (k j) ≠ 0 := hℓ.low j ▸ hℓ.ne _
  have e1 := expand_plain hB d h1 h2 hp
  have e2 := expand_insert hB d h1 h2 hp
  simp only [← hℓ.electron, ← hℓ.low] at e1 e2
  have s1 (v : Mom) : (Factor.prop v).sub σ = .prop v := rfl
  have s2 : pp.sub σ = .site (.vec LoopC.ext) := rfl
  have s3 : (el (k j)).sub σ = .prop (LoopC.ext + k j) := rfl
  simp only [slotVal, plain, insert₁, part, Matrix.cons_val, List.map_cons, List.map_nil, s1, s2,
    s3, List.cons_append, List.nil_append, List.prod_cons, List.prod_nil, Int.cast_one,
    Int.cast_neg]
  constructor
  · linear_combination e1
  · linear_combination e2

/-! ### One insertion -/

/-- A part of the open line without indices. -/
def NoIdx (t : Term) : Prop := ∀ (σ : ℕ → Letter Mom) (q : ℕ),
  countF q (t.word.map (Factor.sub σ)) = 0

theorem noIdx_prop (σ : ℕ → Letter Mom) (v : Mom) : (Factor.prop v).sub σ = .prop v := rfl
theorem noIdx_sl (σ : ℕ → Letter Mom) (v : Mom) : (sl v).sub σ = .site (.vec v) := rfl

theorem noIdx_part (j : Fin 3) (i : Fin 4) : NoIdx (part j i) := fun σ q => by
  fin_cases i <;> simp [part, el, pp, noIdx_prop, noIdx_sl, countF_site]

theorem noIdx_plain (j : Fin 3) : NoIdx (plain j) := fun σ q => by
  simp [plain, el, noIdx_prop]

theorem outer_pairs (hσ : Outer σ) {w : List (Factor Mom)} (hw : ∀ q, countF q w =
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3)) : PairedF w :=
  fun q => by rw [hw]; exact hσ.paired q

/-- The value of the open line with three parts. -/
def triVal (d : F) (B : Mom → Mom → F) (ℓ : ℕ → F) (σ : ℕ → Letter Mom) (f : List (Factor Mom))
    (s₀ s₁ s₂ : Term) : F := termVal d B ℓ σ (openTerm f ![s₀, s₁, s₂])

/-- The weights of the parts of an insertion. -/
def insWeight : Fin 4 → F := ![0, 1, 2, 1]

section One

variable (hB : IsForm B) (hℓ : IsLines B ℓ) (hσ : Outer σ) {f : List (Factor Mom)}
  (hf : ∀ q, countF q (f.map (Factor.sub σ)) = 0) {s t : Term} (hs : NoIdx s) (ht : NoIdx t)
include hB hℓ hσ hf hs ht

/-- The expansion of the first line. -/
theorem tri_first : triVal d B ℓ σ f (plain 0) s t =
      ∑ i : Fin 3, triVal d B ℓ σ f (part 0 i.castSucc) s t ∧
    triVal d B ℓ σ f (insert₁ 0 pp) s t =
      -∑ i, insWeight i * triVal d B ℓ σ f (part 0 i) s t := by
  have h (u : Term) : triVal d B ℓ σ f u s t = s.coef * t.coef *
      ((s.den.map fun i => (ℓ i)⁻¹).prod * (t.den.map fun i => (ℓ i)⁻¹).prod) *
      slotVal d B ℓ σ (f.map (Factor.sub σ) ++ [.site (σ 0)]) (.site (σ 1) ::
        (s.word.map (Factor.sub σ) ++ .site (σ 2) ::
          (t.word.map (Factor.sub σ) ++ [.site (σ 3)]))) u := by
    rw [triVal, termVal_open, slotVal]
    simp only [Matrix.cons_val, List.append_assoc, List.cons_append, List.nil_append]
    ring
  obtain ⟨e1, e2⟩ := slot_expand (d := d) (σ := σ) hB hℓ 0
    (a := f.map (Factor.sub σ) ++ [.site (σ 0)]) (c := .site (σ 1) ::
      (s.word.map (Factor.sub σ) ++ .site (σ 2) :: (t.word.map (Factor.sub σ) ++ [.site (σ 3)])))
    (outer_pairs hσ fun q => by
      simp only [countF_append, countF_site, countF_nil, hf q, hs σ q, ht σ q]; omega)
  constructor
  · rw [h, e1, Fin.sum_univ_three]
    simp only [h]
    change _ = _ * slotVal d B ℓ σ _ _ (part 0 0) + _ * slotVal d B ℓ σ _ _ (part 0 1) +
      _ * slotVal d B ℓ σ _ _ (part 0 2)
    ring
  · rw [h, e2, Fin.sum_univ_four]
    simp only [h, insWeight, Matrix.cons_val]
    ring

/-- The expansion of the second line. -/
theorem tri_second : triVal d B ℓ σ f s (plain 1) t =
      ∑ i : Fin 3, triVal d B ℓ σ f s (part 1 i.castSucc) t ∧
    triVal d B ℓ σ f s (insert₁ 1 pp) t =
      -∑ i, insWeight i * triVal d B ℓ σ f s (part 1 i) t := by
  have h (u : Term) : triVal d B ℓ σ f s u t = s.coef * t.coef *
      ((s.den.map fun i => (ℓ i)⁻¹).prod * (t.den.map fun i => (ℓ i)⁻¹).prod) *
      slotVal d B ℓ σ (f.map (Factor.sub σ) ++ .site (σ 0) :: (s.word.map (Factor.sub σ) ++
        [.site (σ 1)])) (.site (σ 2) :: (t.word.map (Factor.sub σ) ++ [.site (σ 3)])) u := by
    rw [triVal, termVal_open, slotVal]
    simp only [Matrix.cons_val, List.append_assoc, List.cons_append, List.nil_append]
    ring
  obtain ⟨e1, e2⟩ := slot_expand (d := d) (σ := σ) hB hℓ 1
    (a := f.map (Factor.sub σ) ++ .site (σ 0) :: (s.word.map (Factor.sub σ) ++ [.site (σ 1)]))
    (c := .site (σ 2) :: (t.word.map (Factor.sub σ) ++ [.site (σ 3)]))
    (outer_pairs hσ fun q => by
      simp only [countF_append, countF_site, countF_nil, hf q, hs σ q, ht σ q]; omega)
  constructor
  · rw [h, e1, Fin.sum_univ_three]
    simp only [h]
    change _ = _ * slotVal d B ℓ σ _ _ (part 1 0) + _ * slotVal d B ℓ σ _ _ (part 1 1) +
      _ * slotVal d B ℓ σ _ _ (part 1 2)
    ring
  · rw [h, e2, Fin.sum_univ_four]
    simp only [h, insWeight, Matrix.cons_val]
    ring

/-- The expansion of the third line. -/
theorem tri_third : triVal d B ℓ σ f s t (plain 2) =
      ∑ i : Fin 3, triVal d B ℓ σ f s t (part 2 i.castSucc) ∧
    triVal d B ℓ σ f s t (insert₁ 2 pp) =
      -∑ i, insWeight i * triVal d B ℓ σ f s t (part 2 i) := by
  have h (u : Term) : triVal d B ℓ σ f s t u = s.coef * t.coef *
      ((s.den.map fun i => (ℓ i)⁻¹).prod * (t.den.map fun i => (ℓ i)⁻¹).prod) *
      slotVal d B ℓ σ (f.map (Factor.sub σ) ++ .site (σ 0) :: (s.word.map (Factor.sub σ) ++
        .site (σ 1) :: (t.word.map (Factor.sub σ) ++ [.site (σ 2)]))) [.site (σ 3)] u := by
    rw [triVal, termVal_open, slotVal]
    simp only [Matrix.cons_val, List.append_assoc, List.cons_append, List.nil_append]
    ring
  obtain ⟨e1, e2⟩ := slot_expand (d := d) (σ := σ) hB hℓ 2
    (a := f.map (Factor.sub σ) ++ .site (σ 0) :: (s.word.map (Factor.sub σ) ++
      .site (σ 1) :: (t.word.map (Factor.sub σ) ++ [.site (σ 2)]))) (c := [.site (σ 3)])
    (outer_pairs hσ fun q => by
      simp only [countF_append, countF_site, countF_nil, hf q, hs σ q, ht σ q]; omega)
  constructor
  · rw [h, e1, Fin.sum_univ_three]
    simp only [h]
    change _ = _ * slotVal d B ℓ σ _ _ (part 2 0) + _ * slotVal d B ℓ σ _ _ (part 2 1) +
      _ * slotVal d B ℓ σ _ _ (part 2 2)
    ring
  · rw [h, e2, Fin.sum_univ_four]
    simp only [h, insWeight, Matrix.cons_val]
    ring

end One

theorem powerChoices_eq : powerChoices =
    [![0, 0, 2], ![0, 1, 1], ![0, 1, 2], ![0, 2, 0], ![0, 2, 1], ![0, 2, 2], ![1, 0, 1],
    ![1, 0, 2], ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![1, 2, 0], ![1, 2, 1], ![1, 2, 2],
    ![2, 0, 0], ![2, 0, 1], ![2, 0, 2], ![2, 1, 0], ![2, 1, 1], ![2, 1, 2], ![2, 2, 0],
    ![2, 2, 1], ![2, 2, 2]] := by
  decide +kernel

theorem derivChoices_eq : derivChoices =
    [![0, 0, 3], ![0, 1, 3], ![0, 2, 3], ![0, 3, 0], ![0, 3, 1], ![0, 3, 2], ![1, 0, 3],
    ![1, 1, 3], ![1, 2, 3], ![1, 3, 0], ![1, 3, 1], ![1, 3, 2], ![2, 0, 3], ![2, 1, 3],
    ![2, 2, 3], ![2, 3, 0], ![2, 3, 1], ![2, 3, 2], ![3, 0, 0], ![3, 0, 1], ![3, 0, 2],
    ![3, 1, 0], ![3, 1, 1], ![3, 1, 2], ![3, 2, 0], ![3, 2, 1], ![3, 2, 2]] := by
  decide +kernel

/-- The value for one choice of parts. -/
def partVal (d : F) (B : Mom → Mom → F) (ℓ : ℕ → F) (σ : ℕ → Letter Mom) (f : List (Factor Mom))
    (c : Fin 3 → Fin 4) : F := triVal d B ℓ σ f (part 0 (c 0)) (part 1 (c 1)) (part 2 (c 2))

theorem partVal_eq (f : List (Factor Mom)) (c : Fin 3 → Fin 4) :
    termVal d B ℓ σ (openTerm f fun j => part j (c j)) = partVal d B ℓ σ f c := by
  rw [partVal, triVal]
  congr 2
  funext j
  fin_cases j <;> rfl

section Sum

variable (hB : IsForm B) (hℓ : IsLines B ℓ) (hσ : Outer σ) {f : List (Factor Mom)}
  (hf : ∀ q, countF q (f.map (Factor.sub σ)) = 0)
include hB hℓ hσ hf

/-- **The open line without insertion** as a sum over the parts. -/
theorem plain_sum : termVal d B ℓ σ (openTerm f plain) = partVal d B ℓ σ f ![0, 0, 0] +
    (unitChoices.map (partVal d B ℓ σ f)).sum + (powerChoices.map (partVal d B ℓ σ f)).sum := by
  have h : termVal d B ℓ σ (openTerm f plain) =
      triVal d B ℓ σ f (plain 0) (plain 1) (plain 2) := by
    rw [triVal]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [h, (tri_first hB hℓ hσ hf (noIdx_plain 1) (noIdx_plain 2)).1,
    Finset.sum_congr rfl fun i _ =>
      (tri_second hB hℓ hσ hf (noIdx_part 0 i.castSucc) (noIdx_plain 2)).1,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (tri_third hB hℓ hσ hf (noIdx_part 0 i.castSucc) (noIdx_part 1 j.castSucc)).1,
    powerChoices_eq]
  simp only [Fin.sum_univ_three, unitChoices, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, partVal, Matrix.cons_val]
  simp only [show Fin.castSucc (0 : Fin 3) = 0 from rfl,
    show Fin.castSucc (1 : Fin 3) = 1 from rfl,
    show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  ring

/-- **The open line with one insertion** as a sum over the parts. -/
theorem insert_sum : ((List.finRange 3).map fun j => termVal d B ℓ σ
      (openTerm f (Function.update plain j (insert₁ j pp)))).sum =
    -((unitChoices.map (partVal d B ℓ σ f)).sum +
      (powerChoices.map fun c => ((∑ j, (c j).val : ℕ) : F) * partVal d B ℓ σ f c).sum +
        (derivChoices.map (partVal d B ℓ σ f)).sum) := by
  have h (j : Fin 3) : termVal d B ℓ σ (openTerm f (Function.update plain j (insert₁ j pp))) =
      triVal d B ℓ σ f (Function.update plain j (insert₁ j pp) 0)
        (Function.update plain j (insert₁ j pp) 1) (Function.update plain j (insert₁ j pp) 2) := by
    rw [triVal]
    congr 2
    funext i
    fin_cases i <;> rfl
  have h0 : triVal d B ℓ σ f (insert₁ 0 pp) (plain 1) (plain 2) = _ :=
    (tri_first hB hℓ hσ hf (noIdx_plain 1) (noIdx_plain 2)).2
  rw [Finset.sum_congr rfl fun i _ => congrArg _
      (tri_second hB hℓ hσ hf (noIdx_part 0 i) (noIdx_plain 2)).1,
    Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ =>
      (tri_third hB hℓ hσ hf (noIdx_part 0 i) (noIdx_part 1 j.castSucc)).1)] at h0
  have h1 : triVal d B ℓ σ f (plain 0) (insert₁ 1 pp) (plain 2) = _ :=
    (tri_first hB hℓ hσ hf (t := plain 2) (s := insert₁ 1 pp) (fun σ q => by
      simp [insert₁, el, pp, noIdx_prop, noIdx_sl, countF_site]) (noIdx_plain 2)).1
  rw [Finset.sum_congr rfl fun i _ =>
      (tri_second hB hℓ hσ hf (noIdx_part 0 i.castSucc) (noIdx_plain 2)).2,
    Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _
      (tri_third hB hℓ hσ hf (noIdx_part 0 i.castSucc) (noIdx_part 1 j)).1)] at h1
  have h2 : triVal d B ℓ σ f (plain 0) (plain 1) (insert₁ 2 pp) = _ :=
    (tri_first hB hℓ hσ hf (t := insert₁ 2 pp) (s := plain 1) (noIdx_plain 1) (fun σ q => by
      simp [insert₁, el, pp, noIdx_prop, noIdx_sl, countF_site])).1
  rw [Finset.sum_congr rfl fun i _ =>
      (tri_second hB hℓ hσ hf (t := insert₁ 2 pp) (noIdx_part 0 i.castSucc) (fun σ q => by
        simp [insert₁, el, pp, noIdx_prop, noIdx_sl, countF_site])).1,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (tri_third hB hℓ hσ hf (noIdx_part 0 i.castSucc) (noIdx_part 1 j.castSucc)).2] at h2
  have e : ((List.finRange 3).map fun j => termVal d B ℓ σ
      (openTerm f (Function.update plain j (insert₁ j pp)))).sum =
      triVal d B ℓ σ f (insert₁ 0 pp) (plain 1) (plain 2) +
        (triVal d B ℓ σ f (plain 0) (insert₁ 1 pp) (plain 2) +
          (triVal d B ℓ σ f (plain 0) (plain 1) (insert₁ 2 pp) + 0)) := by
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h]
    rfl
  rw [e, h0, h1, h2, powerChoices_eq, derivChoices_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, unitChoices, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, partVal, Matrix.cons_val, insWeight]
  simp only [show Fin.castSucc (0 : Fin 3) = 0 from rfl,
    show Fin.castSucc (1 : Fin 3) = 1 from rfl,
    show Fin.castSucc (2 : Fin 3) = 2 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

end Sum

/-- The projection in front of the open line. -/
theorem termVal_front (S : Fin 3 → Term) : termVal d B ℓ σ (openTerm [.prop LoopC.ext] S) =
    termVal d B ℓ σ (openTerm [] S) - termVal d B ℓ σ (openTerm [pp] S) := by
  simp only [termVal_open, List.map_cons, List.map_nil, noIdx_prop, pp, noIdx_sl, List.cons_append,
    List.nil_append]
  rw [← sub_mul, ← mul_sub]
  congr 2
  exact trace_prop (B := B) d LoopC.ext [] _

theorem sum_diff {ι : Type*} (g h : ι → F) (L : List ι) :
    (L.map fun b => g b - h b).sum = (L.map g).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_minus {ι : Type*} (g : ι → F) (L : List ι) :
    (L.map fun b => -g b).sum = -(L.map g).sum := by
  simpa using sum_diff (fun _ => (0 : F)) g L

/-- **One insertion**: the open line with one insertion along the external momentum, without its
charge part, is the sum of the convergent products and of the odd products. -/
theorem split_one (hB : IsForm B) (hℓ : IsLines B ℓ) (hσ : Outer σ) :
    (lineP.map (termVal d B ℓ σ)).sum - termVal d B ℓ σ lineS =
      (oneTerms.map (termVal d B ℓ σ)).sum + (oddTerms.map (termVal d B ℓ σ)).sum := by
  have h0 : ∀ q, countF q (([] : List (Factor Mom)).map (Factor.sub σ)) = 0 := fun q => rfl
  have h1 : ∀ q, countF q (([pp] : List (Factor Mom)).map (Factor.sub σ)) = 0 := fun q => by
    simp [pp, noIdx_sl, countF_site]
  have a0 := insert_sum (d := d) hB hℓ hσ h0
  have a1 := insert_sum (d := d) hB hℓ hσ h1
  have b1 := plain_sum (d := d) hB hℓ hσ h1
  have e : (lineP.map (termVal d B ℓ σ)).sum = ((List.finRange 3).map fun j => termVal d B ℓ σ
      (openTerm [] (Function.update plain j (insert₁ j pp)))).sum -
        ((List.finRange 3).map fun j => termVal d B ℓ σ
          (openTerm [pp] (Function.update plain j (insert₁ j pp)))).sum := by
    rw [← sum_diff, lineP, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun j _ => termVal_front _)
  have o : (oneTerms.map (termVal d B ℓ σ)).sum =
      (powerChoices.map fun c => ((∑ j, (c j).val : ℕ) : F) * partVal d B ℓ σ [pp] c).sum -
        (powerChoices.map (partVal d B ℓ σ [pp])).sum +
        (derivChoices.map (partVal d B ℓ σ [pp])).sum -
        (powerChoices.map fun c => ((∑ j, (c j).val : ℕ) : F) * partVal d B ℓ σ [] c).sum -
        (derivChoices.map (partVal d B ℓ σ [])).sum := by
    rw [← sum_diff]
    simp only [oneTerms, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      termVal_join, partVal_eq, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      one_mul, neg_mul, sub_mul, sum_minus]
    ring
  have u : (oddTerms.map (termVal d B ℓ σ)).sum = -partVal d B ℓ σ [pp] ![0, 0, 0] -
      (unitChoices.map (partVal d B ℓ σ [])).sum := by
    have h2 : (openTerm [pp] fun j => part j 0) = openTerm [pp] fun j => part j
        ((![0, 0, 0] : Fin 3 → Fin 4) j) := by
      congr 1
      funext j
      fin_cases j <;> rfl
    simp only [oddTerms, h2, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      termVal_join, partVal_eq, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sum_minus]
    ring
  rw [e, a0, a1, lineS, b1, o, u]
  ring

end QED.FourLoop.LoopD

end
