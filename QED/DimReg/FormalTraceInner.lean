/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceSlot
public import QED.DimReg.FormalTraceMatrix

/-!
# Words with propagators: rotation, Ward identity, and an inner photon

* `wordTrace_append_comm`: the trace is cyclic; `wordTrace_neg`: the sign of a vector;
* `wordTrace_ward`: `S(v) slash(v) S(v) = S(v) - M S(v) S(v)` for the numerators;
* `Mean`: the rules for the mean over the directions of a momentum `k`;
* `Mean.inner_one`, `Mean.inner_two`: **the inner photon** around one propagator `S(k)`, and
  around `S(k) z S(k)`, where the rest of the word does not contain `k`.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

universe u v

variable {V : Type u} {R : Type v} [CommRing R] {d M : R} {B : V → V → R}

/-- Each index occurs twice or not at all. -/
def PairedF (w : List (Factor V)) : Prop := ∀ q, countF q w = 0 ∨ countF q w = 2

theorem countF_append (q : ℕ) (a c : List (Factor V)) :
    countF q (a ++ c) = countF q a + countF q c := List.countP_append

@[simp] theorem countF_nil (q : ℕ) : countF q ([] : List (Factor V)) = 0 := rfl

@[simp] theorem countF_prop (q : ℕ) (v : V) (w : List (Factor V)) :
    countF q (.prop v :: w) = countF q w := by simp [countF]

@[simp] theorem countF_vec (q : ℕ) (v : V) (w : List (Factor V)) :
    countF q (.site (.vec v) :: w) = countF q w := by simp [countF]

@[simp] theorem countF_idx (q r : ℕ) (w : List (Factor V)) :
    countF q (.site (.idx r) :: w) = countF q w + if r = q then 1 else 0 := by
  simp [countF, List.countP_cons]

theorem PairedF.perm {a c : List (Factor V)} (h : PairedF a) (e : a.Perm c) : PairedF c :=
  fun q => by
  rw [countF, ← e.countP_eq]; exact h q

theorem PairedF.letters {a c : List (Factor V)} (h : PairedF (a ++ c)) {l k : List (Letter V)}
    (hl : ∀ q, count q l = countF q a) (hk : ∀ q, count q k = countF q c) : Paired (l ++ k) :=
  fun q => by rw [count_append, hl, hk, ← countF_append]; exact h q

/-! ### Rotation and signs -/

theorem ev_comm (F : List (Letter V) → List (Letter V) → R) (a c : List (Factor V)) :
    ev (fun l => ev (F l) M c) M a = ev (fun m => ev (fun l => F l m) M a) M c := by
  induction a generalizing F with
  | nil => simp only [ev_nil]
  | cons z a ih =>
    rcases z with z | v
    · simp only [ev_site]
      exact ih fun l m => F (z :: l) m
    · simp only [ev_prop]
      have h := ih fun l m => M * F l m + -1 * F (.vec v :: l) m
      have h1 (l : List (Letter V)) : ev (fun m => M * F l m + -1 * F (.vec v :: l) m) M c =
          M * ev (F l) M c - ev (F (.vec v :: l)) M c := by rw [ev_add, ev_mul, ev_mul]; ring
      simp only [h1] at h
      rw [h]
      refine ev_congr fun m _ => ?_
      congr 1
      funext l
      ring

/-- **The trace is cyclic.** -/
theorem wordTrace_append_comm (hB : ∀ v w, B v w = B w v) {a c : List (Factor V)}
    (h : PairedF (a ++ c)) : wordTrace d B M (a ++ c) = wordTrace d B M (c ++ a) := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_append, ev_append, ev_comm]
  exact ev_congr fun m hm => ev_congr fun l hl => letterTrace_append_comm hB _ _ (h.letters hl hm)

theorem wordTrace_neg (hB : ∀ v w, B v w = B w v) {v w : V} (hv : ∀ y, B v y = -B w y)
    {a c : List (Factor V)} (h : PairedF (a ++ c)) :
    wordTrace d B M (a ++ .site (.vec v) :: c) = -wordTrace d B M (a ++ .site (.vec w) :: c) := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_append, ev_append, ← neg_one_mul, ← ev_mul]
  refine ev_congr fun l hl => ?_
  rw [ev_site, ev_site, ← ev_mul]
  refine ev_congr fun k hk => ?_
  rw [letterTrace_add d hB l k (v₁ := w) (v₂ := w) (x := -1) (y := 0)
    (fun y => by rw [hv]; ring) (h.letters hl hk)]
  ring

/-- **The Ward identity** for the numerators. -/
theorem wordTrace_ward (hB : ∀ v w, B v w = B w v) (v : V) {a c : List (Factor V)}
    (h : PairedF (a ++ c)) : wordTrace d B M (a ++ .prop v :: .site (.vec v) :: .prop v :: c) =
      (B v v + M ^ 2) * wordTrace d B M (a ++ .prop v :: c) -
        M * wordTrace d B M (a ++ .prop v :: .prop v :: c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_prop, ev_site]
  rw [sub_eq_add_neg, ← neg_mul, ← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ?_
  rw [← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun k hk => ?_
  have h0 : Paired (l ++ k) := h.letters hl hk
  have h1 := letterTrace_vec_vec d hB l k v h0
  have h2 := letterTrace_vec_vec d hB l (.vec v :: k) v ((paired_vec.2 h0).perm
    List.perm_middle.symm)
  rw [h1, h2]
  ring

/-! ### Additive maps -/

section Rel

variable {W : Type*} [AddCommGroup W] {S : Subring R} {P : V → Prop} {Φ Ψ : R →+ W}

/-- The vectors of a word with propagators have the property `P`. -/
def HasF (P : V → Prop) (w : List (Factor V)) : Prop :=
  (∀ v, .site (.vec v) ∈ w → P v) ∧ ∀ v, .prop v ∈ w → P v

/-- Additive maps of words that are multiplied out. -/
theorem ev_rel {f g : List (Letter V) → R} (hM : M ∈ S) {w : List (Factor V)} (hw : HasF P w)
    (h : ∀ l, (∀ q, count q l = countF q w) → Has P l → ∀ c ∈ S, Φ (c * f l) = Ψ (c * g l)) :
    ∀ c ∈ S, Φ (c * ev f M w) = Ψ (c * ev g M w) := by
  induction w generalizing f g with
  | nil =>
    intro c hc
    rw [ev_nil, ev_nil]
    exact h [] (fun _ => rfl) (fun v hv => by simp at hv) c hc
  | cons z w ih =>
    have hw' : HasF P w := ⟨fun v hv => hw.1 v (List.mem_cons_of_mem _ hv),
      fun v hv => hw.2 v (List.mem_cons_of_mem _ hv)⟩
    rcases z with z | v
    · rw [ev_site, ev_site]
      refine ih hw' fun l hl hP => h _ (fun q => ?_) ?_
      · rcases z with v | r
        · simpa using hl q
        · simp [hl q]
      · rcases z with v | r
        · exact has_cons_vec.2 ⟨hw.1 v (by simp), hP⟩
        · exact has_cons_idx.2 hP
    · rw [ev_prop, ev_prop]
      refine ih hw' fun l hl hP c hc => ?_
      have h1 := h l (fun q => by rw [hl, countF_prop]) hP (c * M) (S.mul_mem hc hM)
      have h2 := h (.vec v :: l) (fun q => by rw [count_vec, hl, countF_prop])
        (has_cons_vec.2 ⟨hw.2 v (by simp), hP⟩) c hc
      rw [mul_sub, mul_sub, map_sub, map_sub, h2, ← mul_assoc, ← mul_assoc, h1]

/-- **The mean over the directions of the momentum `k`**: `Φ` contains the integral over `k`, and
`Ψ` contains also the factor `k·k / d`. -/
structure Mean (S : Subring R) (d : R) (B : V → V → R) (P : V → Prop) (k : V) (Φ Ψ : R →+ W) :
    Prop where
  closed : Closed S d B P
  comm : ∀ v w, B v w = B w v
  one : ∀ v, P v → ∀ c ∈ S, Φ (B k v * c) = 0
  two : ∀ v w, P v → P w → ∀ c ∈ S, Φ (B k v * (B k w * c)) = Ψ (B v w * c)
  sq : ∀ c ∈ S, Φ (B k k * c) = Ψ (d * c)

variable {k : V}

theorem Mean.mul (h : Mean S d B P k Φ Ψ) {c : R} (hc : c ∈ S) :
    Mean S d B P k (Φ.comp (AddMonoidHom.mulLeft c)) (Ψ.comp (AddMonoidHom.mulLeft c)) where
  closed := h.closed
  comm := h.comm
  one v hv c' hc' := by
    have := h.one v hv (c * c') (S.mul_mem hc hc')
    rwa [mul_left_comm] at this
  two v w hv hw c' hc' := by
    have := h.two v w hv hw (c * c') (S.mul_mem hc hc')
    rwa [mul_left_comm (B k w), mul_left_comm (B k v), mul_left_comm (B v w)] at this
  sq c' hc' := by
    have := h.sq (c * c') (S.mul_mem hc hc')
    rwa [mul_left_comm (B k k), mul_left_comm d] at this

theorem Mean.odd (h : Mean S d B P k Φ Ψ) {l m : List (Letter V)} (hP : Has P (l ++ m))
    (hp : Paired (l ++ m)) : Φ (letterTrace d B (l ++ .vec k :: m)) = 0 := by
  have h1 := slot_one (Φ := Φ) (Ψ := 0) (u := k) h.comm h.closed
    (fun v hv c hc => by rw [h.one v hv c hc]; rfl) (m ++ l) (hP.sub fun z hz => by
      rcases List.mem_append.1 hz with h | h <;> simp [h]) (hp.perm List.perm_append_comm)
  rw [letterTrace_append_comm h.comm _ _ ((paired_vec.2 hp).perm List.perm_middle.symm)]
  exact h1

theorem Mean.pair (h : Mean S d B P k Φ Ψ) {l m n : List (Letter V)} (hP : Has P (l ++ m ++ n))
    (hp : Paired (l ++ m ++ n)) {q : ℕ} (hq : count q (l ++ m ++ n) = 0) :
    Φ (letterTrace d B (l ++ .vec k :: (m ++ .vec k :: n))) =
      Ψ (letterTrace d B (l ++ .idx q :: (m ++ .idx q :: n))) := by
  have e : (l ++ m ++ n).Perm (m ++ (n ++ l)) := by
    rw [List.append_assoc]
    exact List.perm_append_comm.trans (by rw [List.append_assoc])
  have e' (z : Letter V) : (z :: z :: (m ++ (n ++ l))).Perm (l ++ z :: (m ++ z :: n)) := by
    refine List.Perm.trans ?_ List.perm_append_comm
    rw [List.cons_append, List.append_assoc, List.cons_append]
    exact .cons _ List.perm_middle.symm
  have hp' := hp.perm e
  have hq' : count q (m ++ (n ++ l)) = 0 := by rw [← count_perm e, hq]
  have hr (z : Letter V) (hz : Paired (z :: z :: (m ++ (n ++ l)))) :
      letterTrace d B (l ++ z :: (m ++ z :: n)) =
        letterTrace d B (z :: (m ++ z :: (n ++ l))) := by
    rw [letterTrace_append_comm h.comm _ _ (hz.perm (e' z))]
    simp
  rw [hr _ (paired_vec.2 (paired_vec.2 hp')), hr _ fun r => ?_]
  · exact slot_two h.comm h.closed h.two h.sq m (n ++ l) (hP.sub fun z hz => e.symm.subset hz) hp'
      hq'
  · by_cases hr : q = r
    · subst hr; right; simp [hq']
    · simpa [hr] using hp' r

variable {a c : List (Factor V)} {q : ℕ}

/-- **The inner photon around one propagator.** -/
theorem Mean.inner_one (h : Mean S d B P k Φ Ψ) (hM : M ∈ S) (ha : HasF P a) (hc : HasF P c)
    (hp : PairedF (a ++ c)) (hq : countF q (a ++ c) = 0) :
    Φ (wordTrace d B M (a ++ .site (.idx q) :: .prop k :: .site (.idx q) :: c)) =
      Φ (-(d * M) * wordTrace d B M (a ++ c)) := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_append, ev_append, ← ev_mul]
  have key := ev_rel (Φ := Φ) (Ψ := Φ) (S := S) hM ha (f := fun l => ev (fun m => letterTrace d B
    (l ++ m)) M (.site (.idx q) :: .prop k :: .site (.idx q) :: c)) (g := fun l => -(d * M) *
      ev (fun m => letterTrace d B (l ++ m)) M c) (fun l hl hlP x hx => ?_) 1 S.one_mem
  · simpa only [one_mul] using key
  rw [ev_site, ev_prop, ev_site, ← ev_mul (fun m => letterTrace d B (l ++ m))]
  refine ev_rel (Φ := Φ) (Ψ := Φ) hM hc (fun m hm hmP x hx => ?_) x hx
  have h0 : Paired (l ++ m) := hp.letters hl hm
  have h1 : count q (l ++ m) = 0 := by rw [count_append, hl, hm, ← countF_append, hq]
  have h2 := letterTrace_idx_idx d h.comm l m q h0 h1
  have h3 : Paired (l ++ [.idx q] ++ .idx q :: m) := fun r => by
    have := h0 r
    by_cases hr : q = r
    · subst hr
      rw [count_append] at h1
      right; simp only [count_append, count_idx, count_nil, ite_true]; omega
    · simpa [count_append, hr] using this
  have h4 := (h.mul hx).odd (l := l ++ [.idx q]) (m := .idx q :: m) (by
    rw [has_append, has_append]
    exact ⟨⟨hlP, has_cons_idx.2 fun v hv => by simp at hv⟩, has_cons_idx.2 hmP⟩) h3
  have h5 : l ++ [.idx q] ++ .vec k :: .idx q :: m = l ++ .idx q :: .vec k :: .idx q :: m := by simp
  rw [h5] at h4
  change Φ (x * letterTrace d B (l ++ .idx q :: .vec k :: .idx q :: m)) = 0 at h4
  rw [h2, mul_sub, map_sub, h4, sub_zero]
  congr 1
  ring

/-- **The inner photon around two propagators** with a letter `z` between them. -/
theorem Mean.inner_two (h : Mean S d B P k Φ Ψ) (hM : M ∈ S) (ha : HasF P a) (hc : HasF P c)
    {z : Letter V} (hz : Has P [z]) (hp : PairedF (a ++ .site z :: c))
    (hq : countF q (a ++ .site z :: c) = 0) :
    Φ (wordTrace d B M (a ++ .site (.idx q) :: .prop k :: .site z :: .prop k ::
        .site (.idx q) :: c)) =
      Φ ((d - 2) * M ^ 2 * wordTrace d B M (a ++ .site z :: c)) +
        Ψ ((d - 2) ^ 2 * wordTrace d B M (a ++ .site z :: c)) := by
  let χ : R →+ W := Φ.comp (AddMonoidHom.mulLeft ((d - 2) * M ^ 2)) +
    Ψ.comp (AddMonoidHom.mulLeft ((d - 2) ^ 2))
  change _ = χ _
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_append, ev_append]
  have key := ev_rel (Φ := Φ) (Ψ := χ) (S := S) hM ha (f := fun l => ev (fun m => letterTrace d B
    (l ++ m)) M (.site (.idx q) :: .prop k :: .site z :: .prop k :: .site (.idx q) :: c))
      (g := fun l => ev (fun m => letterTrace d B (l ++ m)) M (.site z :: c))
        (fun l hl hlP x hx => ?_) 1 S.one_mem
  · simpa only [one_mul] using key
  rw [ev_site, ev_prop, ev_site, ev_prop, ev_site, ev_site]
  refine ev_rel (Φ := Φ) (Ψ := χ) hM hc (fun m hm hmP x hx => ?_) x hx
  have h0 : Paired (l ++ z :: m) := fun r => by
    have h1 := hp r
    rw [countF_append] at h1
    rcases z with v | s
    · simpa [count_append, hl, hm] using h1
    · simpa [count_append, hl, hm] using h1
  have h1 : count q (l ++ z :: m) = 0 := by
    rw [countF_append] at hq
    rcases z with v | s
    · simpa [count_append, hl, hm] using hq
    · simpa [count_append, hl, hm] using hq
  have hP : Has P (l ++ [.idx q] ++ [z] ++ .idx q :: m) :=
    has_append.2 ⟨has_append.2 ⟨has_append.2 ⟨hlP, has_cons_idx.2 fun v hv => by simp at hv⟩, hz⟩,
      has_cons_idx.2 hmP⟩
  have hpq : Paired (l ++ [.idx q] ++ [z] ++ .idx q :: m) := by
    have h2 : Paired (.idx q :: .idx q :: (l ++ z :: m)) := fun r => by
      by_cases hr : q = r
      · subst hr; right; simp [h1]
      · simpa [hr] using h0 r
    refine h2.perm ?_
    have e : (l ++ [.idx q] ++ [z] ++ .idx q :: m) = l ++ .idx q :: ([z] ++ .idx q :: m) := by simp
    rw [e]
    refine (List.Perm.cons _ ?_).trans List.perm_middle.symm
    refine List.perm_middle.symm.trans (List.Perm.append_left l ?_)
    exact List.Perm.swap _ _ _
  obtain ⟨r, hr⟩ := exists_unused (l ++ [.idx q] ++ [z] ++ .idx q :: m)
  have e1 := letterTrace_contract (d := d) h.comm l m z h0 h1
  have e4 := (h.mul hx).pair (l := l ++ [.idx q]) (m := [z]) (n := .idx q :: m) hP hpq hr
  have e5 := letterTrace_contract (d := d) h.comm (l ++ [.idx q]) (.idx q :: m) z (q := r)
    (by simpa using hpq) (by simpa using hr)
  simp only [List.append_assoc, List.cons_append, List.nil_append, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft] at e4 e5
  rw [e5, e1] at e4
  rw [e1]
  have e6 : x * (M * (M * ((d - 2) * letterTrace d B (l ++ z :: m)) -
        letterTrace d B (l ++ .idx q :: .vec k :: z :: .idx q :: m)) -
      (M * letterTrace d B (l ++ .idx q :: z :: .vec k :: .idx q :: m) -
        letterTrace d B (l ++ .idx q :: .vec k :: z :: .vec k :: .idx q :: m))) =
      (d - 2) * M ^ 2 * (x * letterTrace d B (l ++ z :: m)) -
        x * (M * letterTrace d B (l ++ .idx q :: .vec k :: z :: .idx q :: m)) -
          x * (M * letterTrace d B (l ++ .idx q :: z :: .vec k :: .idx q :: m)) +
            x * letterTrace d B (l ++ .idx q :: .vec k :: z :: .vec k :: .idx q :: m) := by ring
  have hxM := S.mul_mem hx hM
  have e2' := (h.mul hxM).odd (l := l ++ [.idx q]) (m := [z] ++ .idx q :: m) (by simpa using hP)
    (by simpa using hpq)
  have e3' := (h.mul hxM).odd (l := l ++ [.idx q] ++ [z]) (m := .idx q :: m) hP hpq
  simp only [List.append_assoc, List.cons_append, List.nil_append, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, mul_assoc x M] at e2' e3'
  rw [e6, map_add, map_sub, map_sub, e2', e3', e4, sub_zero, sub_zero]
  change _ = Φ _ + Ψ _
  congr 2
  simp only [AddMonoidHom.coe_mulLeft]
  ring

end Rel

end QED.DimReg.FormalTrace

end
