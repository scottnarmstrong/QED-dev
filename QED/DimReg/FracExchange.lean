/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracInner

/-!
# Words after an exchange or a shift of the loop momenta

* `wordQ_free`, `wordQ_reg`: where the words over their lines lie;
* `wordTrace_on`: the trace after a map of the vectors;
* `subst_wordQ`: **a permutation of the momenta** in a word over its lines;
* `subst_free`: a shift of the loop momentum `j` does not change the functions without `j`.
-/

@[expose] public section

open Matrix Set QED.DimReg.FormalTrace

namespace QED.DimReg.FormalTrace

variable {V W R : Type*} [CommRing R]

/-- The map `f` is applied to the vectors of a factor. -/
def Factor.on (f : V → W) : Factor V → Factor W
  | .site z => .site (z.on f)
  | .prop v => .prop (f v)

theorem ev_on (f : V → W) (F : List (Letter W) → R) (M : R) (s : List (Factor V)) :
    ev F M (s.map (Factor.on f)) = ev (fun l => F (l.map (Letter.on f))) M s := by
  induction s generalizing F with
  | nil => rw [List.map_nil, ev_nil, ev_nil]; rfl
  | cons z s ih =>
    rcases z with z | v
    · rw [List.map_cons, Factor.on, ev_site, ev_site, ih]; rfl
    · rw [List.map_cons, Factor.on, ev_prop, ev_prop, ih]; rfl

/-- The trace of a word depends only on the scalar products. -/
theorem wordTrace_on (d M : R) {B : V → V → R} {B' : W → W → R} (f : V → W)
    (h : ∀ v w, B v w = B' (f v) (f w)) (s : List (Factor V)) :
    wordTrace d B M s = wordTrace d B' M (s.map (Factor.on f)) := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_on]
  exact ev_congr fun l _ => letterTrace_on d f l fun v w _ _ => h v w

/-- The trace of a word lies in the subring of the scalar products of its vectors. -/
theorem wordTrace_mem {S : Subring R} {d M : R} {B : V → V → R} {P : V → Prop}
    (hS : Closed S d B P) (hM : M ∈ S) {s : List (Factor V)} (hs : HasF P s) :
    wordTrace d B M s ∈ S := by
  have key : ∀ (s : List (Factor V)) (f : List (Letter V) → R), HasF P s →
      (∀ l, Has P l → f l ∈ S) → ev f M s ∈ S := fun s => by
    induction s with
    | nil => exact fun f _ hf => by rw [ev_nil]; exact hf [] fun v hv => by simp at hv
    | cons z s ih =>
      intro f hs hf
      have hs' : HasF P s := ⟨fun v hv => hs.1 v (List.mem_cons_of_mem _ hv),
        fun v hv => hs.2 v (List.mem_cons_of_mem _ hv)⟩
      rcases z with z | v
      · rw [ev_site]
        refine ih _ hs' fun l hl => hf _ ?_
        rcases z with v | q
        · exact has_cons_vec.2 ⟨hs.1 v (by simp), hl⟩
        · exact has_cons_idx.2 hl
      · rw [ev_prop]
        exact ih _ hs' fun l hl => S.sub_mem (S.mul_mem hM (hf l hl))
          (hf _ (has_cons_vec.2 ⟨hs.2 v (by simp), hl⟩))
  exact key s _ hs fun l hl => letterTrace_mem hS l hl

end QED.DimReg.FormalTrace

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {j : Fin L} {d M : ℝ}
  {s : List (Factor (Fin (L + 1) → ℤ))}

/-- A word without the loop momentum `j`. -/
theorem wordQ_free (hs : HasF (Off j) s) (hl : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ Free u m j) :
    wordQ d M s ∈ Free u m j := by
  have hS : Closed (Free u m j).toSubring (algebraMap ℝ (Fld L) d) dotV (Off j) :=
    ⟨(Free u m j).algebraMap_mem d, fun v w hv hw => dotV_free hv hw⟩
  exact mul_mem (denom_free hl) (wordTrace_mem hS ((Free u m j).algebraMap_mem M) hs)

theorem denom_reg {S : Set (Fin N)} (hl : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m S) :
    (denom M s)⁻¹ ∈ reg u m S := by
  induction s with
  | nil => rw [denom_nil, inv_one]; exact one_mem _
  | cons z s ih =>
    have ih := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
    rcases z with z | v
    · rwa [denom_site]
    · rw [denom_prop, mul_inv]
      exact mul_mem (hl v (by simp)) ih

theorem dotV_reg (S : Set (Fin N)) (v w : Fin (L + 1) → ℤ) : dotV v w ∈ reg u m S :=
  sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (mul_mem (intCast_mem _ _) (intCast_mem _ _)) (dot_mem _ _)

/-- A word whose lines are among the lines `S`. -/
theorem wordQ_reg {S : Set (Fin N)} (hl : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m S) :
    wordQ d M s ∈ reg u m S := by
  have hS : Closed (reg u m S).toSubring (algebraMap ℝ (Fld L) d) dotV fun _ => True :=
    ⟨(reg u m S).algebraMap_mem d, fun v w _ _ => dotV_reg S v w⟩
  exact mul_mem (denom_reg hl) (wordTrace_mem hS ((reg u m S).algebraMap_mem M)
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩)

/-! ### A permutation of the momenta -/

/-- The matrix of a permutation. -/
def permM (σ : Equiv.Perm (Fin (L + 1))) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  of fun i j => if j = σ i then 1 else 0

variable {σ : Equiv.Perm (Fin (L + 1))}

theorem fixExt_perm (h : σ (Fin.last L) = Fin.last L) : FixExt (permM σ) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp [permM, h, (Fin.castSucc_lt_last j).ne]
  · simp [permM, h]

theorem vecMul_perm (v : Fin (L + 1) → ℝ) : v ᵥ* permM σ = v ∘ σ.symm := by
  funext j
  simp only [vecMul, dotProduct, permM, of_apply, mul_ite, mul_one, mul_zero, Function.comp_apply]
  rw [Finset.sum_eq_single (σ.symm j) (fun i _ hi => ite_eq_right fun h => hi (by simp [h]))
    (by simp), ite_eq_left (by simp)]

section Perm

variable (h : σ (Fin.last L) = Fin.last L) {hi : Function.Injective (substP (permM σ))}

include h

theorem subst_dot_perm (a b : Fin (L + 1)) : subst (permM σ) hi (dot a b) = dot (σ a) (σ b) := by
  rw [subst_dot (fixExt_perm h), Finset.sum_eq_single (σ a) (fun i _ hi => by simp [permM, hi])
    (by simp), Finset.sum_eq_single (σ b) (fun i _ hi => by simp [permM, hi]) (by simp)]
  simp [permM]

theorem subst_dotV (v w : Fin (L + 1) → ℤ) :
    subst (permM σ) hi (dotV v w) = dotV (v ∘ σ.symm) (w ∘ σ.symm) := by
  simp only [dotV, map_sum, map_mul, map_intCast, subst_dot_perm h]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (Equiv.sum_comp σ _)
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Equiv.sum_comp σ _)
  simp

theorem subst_lineV (v : Fin (L + 1) → ℤ) :
    subst (permM σ) hi (lineV M v) = lineV M (v ∘ σ.symm) := by
  rw [lineV, map_add, subst_dotV h, map_pow, AlgHom.commutes, lineV]

/-- **A permutation of the momenta** in a word over its lines. -/
theorem subst_wordQ (s : List (Factor (Fin (L + 1) → ℤ))) :
    subst (permM σ) hi (wordQ d M s) = wordQ d M (s.map (Factor.on fun v => v ∘ σ.symm)) := by
  have h1 : subst (permM σ) hi (denom M s) = denom M (s.map (Factor.on fun v => v ∘ σ.symm)) := by
    induction s with
    | nil => simp
    | cons z s ih =>
      rcases z with z | v
      · rw [denom_site, ih, List.map_cons, Factor.on, denom_site]
      · rw [denom_prop, map_mul, ih, List.map_cons, Factor.on, denom_prop, subst_lineV h]
  have h2 := map_wordTrace (subst (permM σ) hi).toRingHom (algebraMap ℝ (Fld L) d)
    (algebraMap ℝ (Fld L) M) dotV s
  rw [wordQ, map_mul, map_inv₀, h1, wordQ]
  refine congrArg _ (h2.trans ?_)
  change wordTrace (subst (permM σ) hi (algebraMap ℝ (Fld L) d))
    (fun v w => subst (permM σ) hi (dotV v w)) (subst (permM σ) hi (algebraMap ℝ (Fld L) M)) s = _
  rw [AlgHom.commutes, AlgHom.commutes]
  exact wordTrace_on _ _ _ (subst_dotV h) s

end Perm

/-! ### A shift of one momentum -/

/-- **A shift of the loop momentum `j`** does not change the functions without `j`. -/
theorem subst_free {R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hR : FixExt R)
    {hi : Function.Injective (substP R)}
    (hj : ∀ a ≠ j.castSucc, ∀ b, R a b = if b = a then 1 else 0)
    {x : Fld L} (hx : x ∈ Free u m j) : subst R hi x = x := by
  have hd {a b : Fin (L + 1)} (ha : a ≠ j.castSucc) (hb : b ≠ j.castSucc) :
      subst R hi (dot a b) = dot a b := by
    rw [subst_dot hR, Finset.sum_eq_single a (fun i _ hi => by simp [hj a ha, hi]) (by simp),
      Finset.sum_eq_single b (fun i _ hi => by simp [hj b hb, hi]) (by simp)]
    simp [hj a ha, hj b hb]
  refine Algebra.adjoin_induction (p := fun x _ => subst R hi x = x) ?_ (fun r => ?_)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy]) (fun x y _ _ hx hy => by rw [map_mul, hx, hy]) hx
  · rintro x (⟨a, b, ha, hb, rfl⟩ | ⟨i, hi', rfl⟩)
    · exact hd ha hb
    · rw [map_inv₀, line_eq, map_add, AlgHom.commutes, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a = j.castSucc
      · simp [ha, hi']
      by_cases hb : b = j.castSucc
      · simp [hb, hi']
      · rw [map_mul, AlgHom.commutes, hd ha hb]
  · exact AlgHom.commutes _ r

end QED.DimReg.Frac

end
