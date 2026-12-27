/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSplitZero
public import QED.DimReg.GaussSub
import QED.DimReg.GaussVanish

/-!
# Labels of a large set of lines with the value zero

The labels of a reduction are labels of one large set of lines; the powers of the lines that are
missing in a sector are at most `0`. Two kinds of sectors have the value `0`:

* `val_zero_of_dir`: the lines with positive powers do not span the loop momenta;
* `val_zero_of_proj`: they span them, but a set of photons splits off. The certificate is the
  projection on the span of these photons along the span of the other lines.
-/

@[expose] public section

open Matrix QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

variable {L K : ℕ} {E : GaussForm L K} {d s : ℝ} {n : Fin K → ℤ} {v : ℂ}

theorem loopVec_castSucc {w : Fin (L + 1) → ℝ} (hw : w (Fin.last L) = 0) :
    loopVec (fun j : Fin L => w j.castSucc) = w := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [loopVec, Fin.snoc_last, hw]
  · rw [loopVec, Fin.snoc_castSucc]

/-- **Lines with positive powers that do not span the loop momenta**: if a loop momentum `w ≠ 0`
does not occur in the lines with positive powers, then the value is `0`. -/
theorem IsVal.eq_zero_of_dir (hd : Irr d) (hd0 : 0 < d) {w : Fin (L + 1) → ℝ}
    (hw : w (Fin.last L) = 0) (hw0 : w ≠ 0) : ∀ {N : ℕ} {g : Fin N ↪ Fin K}, E.Lines g s →
      Off g n → (∀ i, 0 < n (g i) → (E.B (g i)).mulVec w = 0) → E.IsVal g d s n v → v = 0 := by
  intro N
  induction N with
  | zero =>
    intro g hl _ _ _
    have h1 := hl.eq_zero (v := fun j : Fin L => w j.castSucc) fun i => i.elim0
    exact absurd ((loopVec_castSucc hw).symm.trans (by
      rw [h1]
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [loopVec])) hw0
  | succ N ih =>
    intro g hl hn hj hv
    obtain ⟨i, hi⟩ : ∃ i, (E.B (g i)).mulVec w ≠ 0 := by
      by_contra! h
      have h1 := hl.eq_zero (v := fun j : Fin L => w j.castSucc) fun i => by
        rw [loopVec_castSucc hw]
        exact h i
      exact hw0 ((loopVec_castSucc hw).symm.trans (by
        rw [h1]
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [loopVec]))
    have hni : n (g i) ≤ 0 := not_lt.1 fun h => hi (hj i h)
    let g' : Fin N ↪ Fin K := i.succAboveEmb.trans g
    by_cases hs : ∀ v : Fin L → ℝ, (∀ j, (E.B (g' j)).mulVec (loopVec v) = 0) → v = 0
    · have hl' : E.Lines g' s :=
        lines_of_span hl.symm (fun j => hl.line _) (fun j => hl.mass _) hs
      have hn' : Off g' n := fun b hb => by
        by_cases h : b ∈ Set.range g
        · obtain ⟨j, rfl⟩ := h
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
          · exact hni
          · exact absurd ⟨k, rfl⟩ hb
        · exact hn b h
      refine ih hl' hn' (fun j => hj _) (hv.sub hd0 hl' hn' hl ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · push Not at hs
      obtain ⟨v', h1, h2⟩ := hs
      have h3 : loopVec v' (Fin.last L) = 0 := by rw [loopVec, Fin.snoc_last]
      refine hv.eq_zero hd hl h3 (fun h => h2 (funext fun j => ?_)) (fun j hj' => ?_) hn (.inr hni)
      · have h4 := congrFun h j.castSucc
        rwa [loopVec, Fin.snoc_castSucc] at h4
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj'
        exact h1 k

variable {N M : ℕ} {g : Fin N ↪ Fin K} {u : Fin N → Fin (L + 1) → ℝ}

theorem val_eq_zero (hn : Off g n) (h : ∀ v, E.IsVal g d s n v → v = 0) :
    E.val g d s n = 0 := by
  by_cases h1 : ∃ v, E.IsVal g d s n v
  · obtain ⟨v, hv⟩ := h1
    rw [hv.val_eq hn, h v hv]
  · rw [val, dite_eq_right h1]

/-- The value of a label is `0` if the lines with positive powers do not span the loop momenta. -/
theorem val_zero_of_dir (hd : Irr d) (hd0 : 0 < d) (hl : E.Lines g s) (hn : Off g n)
    {w : Fin (L + 1) → ℝ} (hw : w (Fin.last L) = 0) (hw0 : w ≠ 0)
    (hj : ∀ i, 0 < n (g i) → (E.B (g i)).mulVec w = 0) : E.val g d s n = 0 :=
  val_eq_zero hn fun _ hv => hv.eq_zero_of_dir hd hd0 hw hw0 hl hn hj

/-- With a projection on the vectors of `S` along the others, the number of lines of `S` in a base
is the trace. -/
theorem cnt_eq_trace {p : Fin N → Fin L → ℝ} {S : Finset (Fin N)} {R : Matrix (Fin L) (Fin L) ℝ}
    (hR : ∀ i, p i ᵥ* R = if i ∈ S then p i else 0) {b : Fin L → Fin N} (hb : IsBase p b) :
    (cnt b S : ℝ) = R.trace := by
  let A : Matrix (Fin L) (Fin L) ℝ := of fun k => p (b k)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hb
  let D : Matrix (Fin L) (Fin L) ℝ := diagonal fun k => if b k ∈ S then 1 else 0
  have h1 : A * R = D * A := by
    ext k j
    have h2 := congrFun (hR (b k)) j
    rw [diagonal_mul]
    change (p (b k) ᵥ* R) j = _
    rw [h2]
    by_cases h : b k ∈ S <;> simp [h, A]
  have h2 : R = A⁻¹ * (D * A) := by
    rw [← h1, ← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul]
  rw [h2, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.mul_one, trace_diagonal,
    cnt_eq_sum]
  push_cast
  rfl

/-- **Photons that split off, in a large set of lines**: the lines `f` contain a base and all lines
with positive powers, and `R` is the projection on the vectors of a nonempty set `S` of photons
along the vectors of the other lines of `f`. Then the value is `0`. -/
theorem val_zero_of_proj (hd : Irr d) (hd0 : 0 < d) (h : OnShell u fun i => E.m (g i))
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (f : Fin M ↪ Fin N) (h0 : ∃ b, IsBase (loopPart (u ∘ f)) b)
    (hn : ∀ b ∉ Set.range (f.trans g), n b ≤ 0) {S : Finset (Fin M)} (hne : S.Nonempty)
    (hS : ∀ i ∈ S, u (f i) (Fin.last L) = 0 ∧ E.m (g (f i)) = 0) {R : Matrix (Fin L) (Fin L) ℝ}
    (hR : ∀ i, loopPart (u ∘ f) i ᵥ* R = if i ∈ S then loopPart (u ∘ f) i else 0) :
    E.val g d s n = 0 := by
  have hr : Set.range (f.trans g) ⊆ Set.range g := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  have hB' (i : Fin M) : E.B ((f.trans g) i) = vecMulVec ((u ∘ f) i) ((u ∘ f) i) := hB (f i)
  have hl' : E.Lines (f.trans g) s :=
    OnShell.lines (u := u ∘ f) (g := f.trans g) (h.comp f) hE hB' h0 s
  have h0g : ∃ b, IsBase (loopPart u) b := by
    obtain ⟨b, hb⟩ := h0
    exact ⟨f ∘ b, hb⟩
  refine val_eq_zero (fun b hb => hn b fun h => hb (hr h)) fun v hv => ?_
  have h1 := hv.sub hd0 hl' hn (h.lines hE hB h0g s) hr
  obtain ⟨i, hi⟩ := hne
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (h.loop (f i))
  have hr : 1 ≤ cnt b' S := one_le_cnt (k := k) (by rwa [hk])
  exact h1.unique hn (isVal_zero_of_split (u := u ∘ f) hd hE hB' ⟨b, hb⟩ hS
    (Nat.one_le_iff_ne_zero.1 hr) (fun c hc => by
      exact_mod_cast (cnt_eq_trace hR hc).trans (cnt_eq_trace hR hb').symm) n)

/-- If no loop momentum is without a product with the vectors, then some of them are a base. -/
theorem exists_isBase_of_span {p : Fin N → Fin L → ℝ}
    (h : ∀ v : Fin L → ℝ, (∀ i, p i ⬝ᵥ v = 0) → v = 0) : ∃ b, IsBase p b := by
  by_contra! h1
  have h2 : (∑ i, (1 : ℝ) • vecMulVec (p i) (p i)).det = 0 := by
    have h3 := (factorial_mul_det p fun _ => 1).trans (Finset.sum_eq_zero fun b _ => by
      rw [show (of fun k => p (b k)).det = 0 from not_not.1 (h1 b)]
      simp)
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  obtain ⟨v, hv, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
  refine hv (h v fun i => ?_)
  have h4 : ∑ i, (p i ⬝ᵥ v) ^ 2 = 0 := by
    have h5 := congrArg (v ⬝ᵥ ·) h3
    simp only [Matrix.sum_mulVec, dotProduct_sum, one_smul, vecMulVec_mulVec, dotProduct_smul,
      op_smul_eq_smul, smul_eq_mul, dotProduct_zero] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm v, sq]
  exact (sq_eq_zero_iff).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i
    (Finset.mem_univ i))

/-- **The value `0` from the bases**: the lines outside `p` have powers at most `0`. If there is a
base in `p`, then `S` is a set of photons, and each base in `p` contains the same number `r ≠ 0` of
its lines. -/
theorem val_zero_of_mask (hd : Irr d) (hd0 : 0 < d) (h : OnShell u fun i => E.m (g i))
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b) (p : Finset (Fin N)) (hn : Off g n)
    (hp : ∀ i ∉ p, n (g i) ≤ 0) {S : Finset (Fin N)}
    (hS : (∃ b, IsBase (loopPart u) b ∧ ∀ k, b k ∈ p) → ∃ r ≠ 0,
      (∀ i ∈ S, u i (Fin.last L) = 0 ∧ E.m (g i) = 0) ∧
        ∀ b, IsBase (loopPart u) b → (∀ k, b k ∈ p) → cnt b S = r) : E.val g d s n = 0 := by
  classical
  let f : Fin p.card ↪ Fin N := (p.orderEmbOfFin rfl).toEmbedding
  have hf (i : Fin p.card) : f i ∈ p := p.orderEmbOfFin_mem rfl i
  have hf' (i : Fin N) (hi : i ∈ p) : ∃ j, f j = i := by
    have h1 : i ∈ Set.range (p.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact h1
  by_cases h1 : ∃ b, IsBase (loopPart (u ∘ f)) b
  · obtain ⟨b, hb⟩ := h1
    obtain ⟨r, hr, hph, hc⟩ := hS ⟨f ∘ b, hb, fun k => hf _⟩
    have hB' (i : Fin p.card) : E.B ((f.trans g) i) = vecMulVec ((u ∘ f) i) ((u ∘ f) i) :=
      hB (f i)
    have hn' : ∀ b ∉ Set.range (f.trans g), n b ≤ 0 := fun b hb => by
      by_cases h2 : b ∈ Set.range g
      · obtain ⟨i, rfl⟩ := h2
        refine hp i fun hi => hb ?_
        obtain ⟨j, rfl⟩ := hf' i hi
        exact ⟨j, rfl⟩
      · exact hn b h2
    refine val_eq_zero hn fun v hv => ?_
    have hl' : E.Lines (f.trans g) s :=
      OnShell.lines (u := u ∘ f) (g := f.trans g) (h.comp f) hE hB' ⟨b, hb⟩ s
    have h2 := hv.sub hd0 hl' hn' (h.lines hE hB h0 s) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩)
    refine h2.unique hn' (isVal_zero_of_split (u := u ∘ f) (S := Finset.univ.filter fun i => f i ∈
      S) hd hE hB' ⟨b, hb⟩ (fun i hi => hph _ (Finset.mem_filter.1 hi).2) hr (fun c hc' => ?_) n)
    rw [← hc (f ∘ c) hc' fun k => hf _, cnt_eq_sum, cnt_eq_sum]
    simp
  · obtain ⟨v, h2, h3⟩ : ∃ v : Fin L → ℝ, (∀ i, loopPart (u ∘ f) i ⬝ᵥ v = 0) ∧ v ≠ 0 := by
      by_contra! h2
      exact h1 (exists_isBase_of_span h2)
    refine val_zero_of_dir hd hd0 (h.lines hE hB h0 s) hn (w := loopVec v)
      (by rw [loopVec, Fin.snoc_last]) (fun h4 => h3 (funext fun j => ?_)) fun i hi => ?_
    · have h5 := congrFun h4 j.castSucc
      rwa [loopVec, Fin.snoc_castSucc] at h5
    · obtain ⟨j, rfl⟩ := hf' i (by
        by_contra h5
        exact absurd hi (not_lt.2 (hp i h5)))
      have h4 : u (f j) ⬝ᵥ loopVec v = 0 := (dotProduct_loopVec _ _).trans (h2 j)
      rw [hB, vecMulVec_mulVec, h4]
      simp

end QED.DimReg.GaussForm

end
