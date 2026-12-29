/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.WideFiles
public import QED.FourLoop.GroupV.Relations.TargetLimit
public import QED.FourLoop.GroupV.Relations.LaurentExpansionCheck

/-!
# Wide Laurent Limits

The certificate identity, limits of checked files and joins, and expansion checks.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Wide

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert
open Finset Filter Topology Polynomial Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)
open scoped Asymptotics

/-- **The identity.** For any values `V` whatever: the sum of all rows times their multipliers is
the part that was cut off above the order 4. -/
theorem cert_eq {T : Tr} (hR : Right T) (V : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) :
    ∑ c ∈ range NC, ∑ r ∈ range 32, mu T c r e * rowSum T V e c r =
      -e ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true), (p.sc T : ℂ) * zd ((dat T
          p.c).v.sel p.r) 16 * V (p.lab T) := by
  have he0 : ∀ v : ℕ, -e * lam v e = (∑ k ∈ range 17, (zE true v k : ℂ) * e ^ ((k : ℤ) - 12)) - e ^
      5 * zd v 16 := by
    intro v
    rw [sum_range_succ', zE_0, Int.cast_zero, zero_mul, add_zero, lam, sum_range_succ, mul_add,
        mul_sum]
    have h1 : -e * ((zd v 16 : ℂ) * e ^ (((16 : ℕ) : ℤ) - 12)) = - (e ^ 5 * zd v 16) := by
      have : e ^ (((16 : ℕ) : ℤ) - 12) = e ^ 4 := by
        rw [show (((16 : ℕ) : ℤ) - 12) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
      rw [this]; ring
    rw [h1, sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [zE_s, show ((k + 1 : ℕ) : ℤ) - 12 = 1 + ((k : ℤ) - 12) by push_cast; ring, zpow_add₀ he,
        zpow_one]; push_cast; ring
  have hp : ∀ p : Pl, mu T p.c p.r e * ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V
      (p.lab T)) =
      (∑ k ∈ range 17, ((p.sc T * (QED.FourLoop.GroupV.Relations.Wide.Pl.z T p k) : ℤ) : ℂ)
          * e ^ ((k : ℤ) - 12) * V (p.lab T)) -
        if segE T p.c p.g = true then e ^ 5 * ((p.sc T : ℂ) * zd ((dat T p.c).v.sel p.r) 16 * V
            (p.lab T)) else 0 := by
    intro p
    have h2 : ∑ k ∈ range 17, ((p.sc T * (QED.FourLoop.GroupV.Relations.Wide.Pl.z T p k) : ℤ) : ℂ)
        * e ^ ((k : ℤ) - 12) * V (p.lab
      T) =
        (p.sc T : ℂ) * V (p.lab T) *
          ∑ k ∈ range 17, ((QED.FourLoop.GroupV.Relations.Wide.Pl.z T p k) : ℂ)
            * e ^ ((k : ℤ) - 12) :=
          by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [h2]
    unfold Pl.z mu
    generalize (dat T p.c).v.sel p.r = v
    by_cases hE : segE T p.c p.g = true
    · rw [hE, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination (p.sc T : ℂ) * V (p.lab T) * he0 v
    · rw [ite_eq_right hE, ite_eq_right hE, Bool.not_eq_true] at *
      rw [hE, sum_congr rfl fun k _ => by rw [zE_f], lam]; ring
  have h3 : ∑ c ∈ range NC, ∑ r ∈ range 32, mu T c r e * rowSum T V e c r =
      ∑ p ∈ allPl T, mu T p.c p.r e * ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V
          (p.lab T)) := by
    rw [← sum_product', ← sum_fiberwise_of_maps_to (s := allPl T) (t := range NC ×ˢ range 32) (g :=
        fun p => (p.c, p.r))]
    · refine sum_congr rfl fun x _ => ?_
      unfold QED.FourLoop.GroupV.Relations.rowSum
      rw [mul_sum]
      have : (allPl T).filter (fun p => p.c = x.1 ∧ p.r = x.2) = (allPl T).filter (fun p => (p.c,
          p.r) = x) :=
        filter_congr fun p _ => by rw [Prod.ext_iff]
      rw [this]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨-, rfl⟩ := mem_filter.1 hp; rfl
    · intro p hp
      have := mem_allPl.1 hp
      exact mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2.2.1⟩
  rw [h3, sum_congr rfl fun p _ => hp p, sum_sub_distrib, ← sum_filter, neg_mul, ← mul_sum]
  rw [sub_eq_neg_self.2 ?_]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [← sum_fiberwise_of_maps_to (s := allPl T) (t := (allPl T).image (Pl.lab T)) (g := Pl.lab T)
      fun p hp => mem_image_of_mem _ hp]
  refine sum_eq_zero fun L _ => ?_
  have h4 := hR L k (mem_range.1 hk)
  have h5 : ∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
      ((p.sc T * (QED.FourLoop.GroupV.Relations.Wide.Pl.z T p k) : ℤ) : ℂ) *
        e ^ ((k : ℤ) - 12) * V (p.lab T) =
      ((∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
        p.sc T * (QED.FourLoop.GroupV.Relations.Wide.Pl.z T p k) : ℤ) : ℂ) *
          (e ^ ((k : ℤ) - 12) * V L) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2]; ring
  rw [h5, h4, Int.cast_zero, zero_mul]

/-- **The limit.** Let `l` be a filter along which `d → 4`, `d ≠ 4`. If all values are
`O((d-4)^(-4))`, and all rows outside
of the finite set `C` have the value zero, then the sum of the rows in `C` times their
multipliers tends to zero. -/
theorem cert_tendsto {T : Tr} (hR : Right T) {l : Filter ℝ} (hl : Tendsto (fun d : ℝ => d) l (𝓝[≠]
    4)) (V : ℝ → ℕ → ℂ)
    (hV : ∀ p ∈ allPl T, (fun d => V d (p.lab T)) =O[l] fun d => ((d : ℂ) - 4) ^ (-4 : ℤ))
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < NC ∧ x.2 < 32)
    (h0 : ∀ c < NC, ∀ r < 32, (c, r) ∉ C → ∀ᶠ d in l, rowSum T (V d) ((d : ℂ) - 4) c r = 0) :
    Tendsto (fun d : ℝ => ∑ x ∈ C, mu T x.1 x.2 ((d : ℂ) - 4) * rowSum T (V d) ((d : ℂ) - 4) x.1
        x.2) l (𝓝 0) := by
  have hne : ∀ᶠ d in l, d ≠ 4 := (tendsto_nhdsWithin_iff.1 hl).2
  have h4 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 4).comp (tendsto_nhdsWithin_iff.1 hl).1
    simpa using this.sub_const (4 : ℂ)
  have hall : ∀ᶠ d in l, ∀ x ∈ range NC ×ˢ range 32, x ∉ C → rowSum T (V d) ((d : ℂ) - 4) x.1 x.2 =
      0 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    by_cases hxC : x ∈ C
    · exact Eventually.of_forall fun d h => absurd hxC h
    · exact (h0 x.1 (mem_range.1 h1) x.2 (mem_range.1 h2) hxC).mono fun d hd _ => hd
  have heq : (fun d : ℝ => ∑ x ∈ C, mu T x.1 x.2 ((d : ℂ) - 4) * rowSum T (V d) ((d : ℂ) - 4) x.1
      x.2) =ᶠ[l]
      fun d => -((d : ℂ) - 4) ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true), (p.sc T
          : ℂ) * zd ((dat T p.c).v.sel p.r) 16 * V d (p.lab T) := by
    filter_upwards [hne, hall] with d hd hd2
    have he : (d : ℂ) - 4 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hd
    rw [← cert_eq hR (V d) he, ← sum_product']
    refine sum_subset (fun x hx => mem_product.2 ⟨mem_range.2 (hC x hx).1, mem_range.2 (hC x hx).2⟩)
        fun x hx hxC => ?_
    rw [hd2 x hx hxC, mul_zero]
  refine Tendsto.congr' heq.symm ?_
  have hO : (fun d : ℝ => -((d : ℂ) - 4) ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g =
      true), (p.sc T : ℂ) * zd ((dat T p.c).v.sel p.r) 16 * V d (p.lab T)) =O[l]
      fun d => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ) := by
    refine ((Asymptotics.isBigO_refl _ _).neg_left).mul (Asymptotics.IsBigO.fun_sum fun p hp => ?_)
    exact (hV p (mem_filter.1 hp).1).const_mul_left _
  have hO2 : (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ)) =ᶠ[l] fun d => (d : ℂ) - 4
      := by
    filter_upwards [hne] with d hd
    have he : (d : ℂ) - 4 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hd
    rw [← zpow_natCast, ← zpow_add₀ he]; norm_num
  exact (hO.congr' (EventuallyEq.refl _ _) hO2).trans_tendsto h4

namespace TermLimit

/-- `cert_tendsto` with the bound only for the labels which occur with a coefficient different from
0. It follows from the statement in Mean.lean. -/
theorem cert_tendsto_used {T : Tr} (hR : Right T) {l : Filter ℝ} (hl : Tendsto (fun d : ℝ => d) l
    (𝓝[≠] 4)) (V : ℝ → ℕ → ℂ)
    (hV : ∀ p ∈ allPl T, p.co T ≠ 0 → (fun d => V d (p.lab T)) =O[l] fun d => ((d : ℂ) - 4) ^ (-4 :
        ℤ))
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < NC ∧ x.2 < 32)
    (h0 : ∀ c < NC, ∀ r < 32, (c, r) ∉ C → ∀ᶠ d in l, rowSum T (V d) ((d : ℂ) - 4) c r = 0) :
    Tendsto (fun d : ℝ => ∑ x ∈ C, mu T x.1 x.2 ((d : ℂ) - 4) * rowSum T (V d) ((d : ℂ) - 4) x.1
        x.2) l (𝓝 0) := by
  classical
  let W : ℝ → ℕ → ℂ := fun d L => if ∃ p ∈ allPl T, p.co T ≠ 0 ∧ p.lab T = L then V d L else 0
  have hVW : ∀ d c r, rowSum T (V d) ((d : ℂ) - 4) c r = rowSum T (W d) ((d : ℂ) - 4) c r := fun d c
      r =>
    QED.FourLoop.GroupV.Relations.TermLimit.rowSum_congr fun p hp _ _ h =>
        (ite_eq_left ⟨p, hp, h, rfl⟩).symm
  simp only [hVW] at h0 ⊢
  refine cert_tendsto hR hl W (fun p _ => ?_) C hC h0
  by_cases h : ∃ q ∈ allPl T, q.co T ≠ 0 ∧ q.lab T = p.lab T
  · obtain ⟨q, hq, h1, h2⟩ := h
    have h3 : (fun d => W d (p.lab T)) = fun d => V d (q.lab T) := funext fun d => by
      show (if _ then _ else _) = _
      rw [ite_eq_left ⟨q, hq, h1, h2⟩, h2]
    rw [h3]; exact hV q hq h1
  · have h3 : (fun d => W d (p.lab T)) = fun _ => 0 := funext fun d => ite_eq_right h
    rw [h3]; exact Asymptotics.isBigO_zero _ _

end TermLimit

/-- The sum of the closing rows of a checked file tends to zero near dimension four. -/
theorem File.Good.tendsto' {F : File} (h : QED.FourLoop.GroupV.Relations.Wide.File.Good F)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => QED.FourLoop.GroupV.Relations.Wide.File.closing F (val d)
        ((d : ℂ) - 4)) l (𝓝 0) := by
  classical
  let U := range NC ×ˢ range 32
  let C := U.filter fun x => F.labs x.1 ≠ []
  have hC (x) (hx : x ∈ C) : x.1 < NC ∧ x.2 < 32 := by
    obtain ⟨hc, hr⟩ := mem_product.mp (mem_filter.mp hx).1
    exact ⟨mem_range.mp hc, mem_range.mp hr⟩
  have hLab (p) (hp : p ∈ allPl F.T) (hp0 : p.co F.T ≠ 0) :
      LabOk (unp F.fam (p.lab F.T)) := by
    obtain ⟨hc, hg, _, _⟩ := mem_allPl.mp hp
    have hk := h.chunk p.c hc
    cases he : F.info p.c with
    | none =>
      rw [he] at hk
      rw [hk] at hg
      exact (Nat.not_lt_zero _ hg).elim
    | some info =>
      rw [he] at hk
      cases info with
      | rel k i j A B s cE f gs =>
        obtain ⟨⟨_, _, hf⟩, h1, h3, h2⟩ := hk
        exact rel_labOk hc hf h1 h3 h2 p hp rfl hp0
      | move m w A B f1 f0 gb grp gs =>
        obtain ⟨⟨hmk, hmk', hm, hf, hf'⟩, him, h1, h2⟩ := hk
        exact move_labOk hc hm hmk hmk' hf hf' him h1 h2 p hp rfl hp0
      | close Ls =>
        exact close_labOk hc h.fam_lt hk p hp rfl hp0
  have h0 (c) (hc : c < NC) (r) (hr : r < 32) (hx : (c,r) ∉ C) :
      ∀ᶠ d in l, rowSum F.T (labVal prob F.fam d) ((d : ℂ) - 4) c r = 0 := by
    have hls : F.labs c = [] := by
      by_contra hn
      exact hx (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hc, mem_range.mpr hr⟩, hn⟩)
    have hk := h.chunk c hc
    filter_upwards [hi, QED.FourLoop.GroupV.Relations.TermLimit.eventually_pos hl] with d hd hdpos
    cases he : F.info c with
    | none =>
      rw [he] at hk
      exact none_row hk _ _ _
    | some info =>
      rw [he] at hk
      cases info with
      | rel k i j A B s cE f gs =>
        obtain ⟨⟨hki, hkj, hf⟩, h1, _, h2⟩ := hk
        exact rel_row hc hr (scalOk k) (QED.FourLoop.GroupV.Relations.TermLimit.fine k hd)
            (sec_K k) hki hkj hf h1 h2
      | move m w A B f1 f0 gb grp gs =>
        obtain ⟨⟨hmk, hmk', hm, hf, hf'⟩, him, h1, h2⟩ := hk
        exact move_row hc hr hdpos hm (QED.FourLoop.GroupV.Relations.TermLimit.fine ⟨m.k, hmk⟩ hd)
          (QED.FourLoop.GroupV.Relations.TermLimit.fine ⟨m.k', hmk'⟩ hd)
              (sec_K ⟨m.k, hmk⟩) (sec_K ⟨m.k', hmk'⟩) hf hf' him h1 h2
      | close Ls =>
        have hLs : Ls = [] := by
          simpa only [File.labs, he, Option.map_some, Info.labs, Option.getD_some] using hls
        rw [close_row hc hr hk, hLs]
        rfl
  have ht := TermLimit.cert_tendsto_used h.right
    (tendsto_nhdsWithin_iff.mpr ⟨hl, QED.FourLoop.GroupV.Relations.TermLimit.eventually_ne_four hi⟩)
        (labVal prob F.fam)
    (fun p hp hp0 => QED.FourLoop.GroupV.Relations.TermLimit.pole (hLab p hp hp0) hl hi) C hC h0
  refine ht.congr fun d => ?_
  unfold File.closing
  rw [← sum_product']
  calc
    _ = ∑ x ∈ C, mu F.T x.1 x.2 ((d : ℂ) - 4) *
        ((F.labs x.1)[x.2]?).elim 0 (fun L => val d (unp F.fam L)) := by
      refine sum_congr rfl fun x hx => congrArg (fun z => mu F.T x.1 x.2 ((d : ℂ) - 4) * z) ?_
      obtain ⟨hc, hr⟩ := hC x hx
      have hn := (mem_filter.mp hx).2
      have hk := h.chunk x.1 hc
      cases he : F.info x.1 with
      | none => exact (hn (by simp [File.labs, he])).elim
      | some info =>
        rw [he] at hk
        cases info with
        | rel => exact (hn (by simp [File.labs, he, Info.labs])).elim
        | move => exact (hn (by simp [File.labs, he, Info.labs])).elim
        | close Ls =>
          have hv : labVal prob F.fam d = fun L => val d (unp F.fam L) := by
            funext L
            rfl
          rw [File.labs, he, Option.map_some, Info.labs, Option.getD_some, ← hv]
          exact close_row hc hr hk (labVal prob F.fam d) _
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun x hx hxC => ?_
      have hn : F.labs x.1 = [] := by
        by_contra hn
        exact hxC (mem_filter.mpr ⟨hx, hn⟩)
      simp [hn]

/-- The contribution of all closing rows in a single chunk. -/
private noncomputable def closeChunk (F : File) (c : ℕ) (v : ℕ → ℂ) (e : ℂ) : ℂ :=
  ∑ r ∈ range 32, mu F.T c r e * ((F.labs c)[r]?).elim 0 fun L => v (unp F.fam L)

private theorem closeChunk_map (F : File) (c : ℕ) (v : ℕ → ℂ) (e : ℂ) :
    closeChunk F c v e =
      ∑ r ∈ range 32, lam ((dat F.T c).v.sel r) e *
        ((F.labs c).map (unp F.fam))[r]?.elim 0 v := by
  refine sum_congr rfl fun r _ => ?_
  rw [List.getElem?_map, Option.elim_map]
  rfl

private theorem closeChunk_same {F J : File} {c c' : ℕ} (h : Same F J c c')
    (v : ℕ → ℂ) (e : ℂ) : closeChunk F c v e = closeChunk J c' v e := by
  rw [closeChunk_map F c, closeChunk_map J c', h.2.1, h.2.2]

private theorem closing_eq_zero {J : File} (h : QED.FourLoop.GroupV.Relations.Wide.File.Good J)
    (ho : ∀ c < NC, ∀ y, J.info c = some y → ∃ Ls, y = .close Ls)
    (v : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) :
        QED.FourLoop.GroupV.Relations.Wide.File.closing J v e = 0 := by
  have hs (c : ℕ) (hc : c < NC) :=
    h.chunk c hc
  have hrows (c : ℕ) (hc : c < NC) (r : ℕ) (hr : r < 32) :
      rowSum J.T (fun L => v (unp J.fam L)) e c r =
        ((J.labs c)[r]?).elim 0 (fun L => v (unp J.fam L)) := by
    have hh := hs c hc
    cases hi : J.info c with
    | none =>
      rw [hi] at hh
      rw [none_row hh]
      simp [File.labs, hi]
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho c hc y hi
      rw [hi] at hh
      simpa only [File.labs, hi, Option.map_some, Info.labs, Option.getD_some] using
        close_row hc hr hh (fun L => v (unp J.fam L)) e
  have hplaces : (allPl J.T).filter (fun p => segE J.T p.c p.g = true) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hE⟩ := mem_filter.mp hp
    obtain ⟨hc, hg, _, _⟩ := mem_allPl.mp hm
    have hh := hs p.c hc
    cases hi : J.info p.c with
    | none =>
      rw [hi] at hh
      rw [hh] at hg
      exact Nat.not_lt_zero _ hg
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho p.c hc y hi
      rw [hi] at hh
      change closeOk 11 J.fam p.c (dat J.T p.c) Ls = true at hh
      simp only [closeOk, Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨⟨⟨⟨⟨⟨hseg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hh
      rw [hseg] at hg
      have hg0 : p.g = 0 := Nat.lt_one_iff.mp hg
      rw [segE, hseg, hg0] at hE
      exact Bool.false_ne_true hE
  calc
    QED.FourLoop.GroupV.Relations.Wide.File.closing J v e =
        ∑ c ∈ range NC, ∑ r ∈ range 32, mu J.T c r e *
          rowSum J.T (fun L => v (unp J.fam L)) e c r := by
      exact sum_congr rfl fun c hc => sum_congr rfl fun r hr =>
        congrArg (_ * ·) (hrows c (mem_range.mp hc) r (mem_range.mp hr)).symm
    _ = 0 := by rw [cert_eq h.right _ he, hplaces, sum_empty, mul_zero]

/-- The sum of the files' closing rows and the remaining rows is zero. -/
theorem Joined.sum' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File}
    {φ : ι → ℕ → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R)
    (v : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) :
    (∑ i, QED.FourLoop.GroupV.Relations.Wide.File.closing (F i) v e) + restSum J R v e = 0 := by
  classical
  let D : Finset (ι × ℕ) := (univ ×ˢ range NC).filter fun x => (F x.1).labs x.2 ≠ []
  let U : Finset (κ × ℕ) := univ ×ˢ range NC
  let f : ι × ℕ → κ × ℕ := fun x => φ x.1 x.2
  have hD (x : ι × ℕ) : x ∈ D ↔ x.2 < NC ∧ (F x.1).labs x.2 ≠ [] := by
    simp only [D, mem_filter, mem_product, mem_univ, true_and, mem_range]
  have him : D.image f ⊆ U := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hc, hl⟩ := (hD x).mp hx
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.same x.1 x.2 hc hl).1⟩
  have hR : R ⊆ U := fun y hy =>
    mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.small y hy)⟩
  have hrest (y : κ × ℕ) (hy : y ∈ U) : y ∈ R ↔ y ∉ D.image f := by
    rw [h.rest y.1 y.2 (mem_range.mp (mem_product.mp hy).2)]
    constructor
    · intro hne hmem
      obtain ⟨x, hx, heq⟩ := mem_image.mp hmem
      exact hne x.1 x.2 ((hD x).mp hx).1 ((hD x).mp hx).2 heq
    · intro hne i c hc hl heq
      exact hne (mem_image.mpr ⟨(i,c), (hD (i,c)).mpr ⟨hc, hl⟩, heq⟩)
  have hd : Disjoint (D.image f) R :=
    disjoint_left.mpr fun y hy hr => (hrest y (him hy)).mp hr hy
  have hu : D.image f ∪ R = U := by
    apply Subset.antisymm (union_subset him hR)
    intro y hy
    by_cases hh : y ∈ D.image f
    · exact mem_union_left _ hh
    · exact mem_union_right _ ((hrest y hy).mpr hh)
  have hsum : ∑ i, QED.FourLoop.GroupV.Relations.Wide.File.closing (F i) v e =
      ∑ y ∈ D.image f, closeChunk (J y.1) y.2 v e := by
    have hinj : Set.InjOn f D := by
      intro x hx y hy heq
      obtain ⟨hxc, hxl⟩ := (hD x).mp hx
      obtain ⟨hyc, hyl⟩ := (hD y).mp hy
      obtain ⟨h1, h2⟩ := h.inj x.1 x.2 hxc y.1 y.2 hyc hxl hyl heq
      exact Prod.ext h1 h2
    rw [sum_image hinj]
    calc
      ∑ i, QED.FourLoop.GroupV.Relations.Wide.File.closing (F i) v e =
          ∑ x ∈ univ ×ˢ range NC, closeChunk (F x.1) x.2 v e :=
        (sum_product' univ (range NC) (fun i c => closeChunk (F i) c v e)).symm
      _ = ∑ x ∈ D, closeChunk (F x.1) x.2 v e := by
        symm
        refine sum_subset (filter_subset _ _) fun x hx hnx => ?_
        have hx' : (F x.1).labs x.2 = [] := by
          by_contra hne
          exact hnx (mem_filter.mpr ⟨hx, hne⟩)
        simp [closeChunk, hx']
      _ = _ := sum_congr rfl fun x hx =>
        closeChunk_same (h.same x.1 x.2 ((hD x).mp hx).1 ((hD x).mp hx).2) v e
  change (∑ i, QED.FourLoop.GroupV.Relations.Wide.File.closing (F i) v e)
      + ∑ y ∈ R, closeChunk (J y.1) y.2 v e = 0
  rw [hsum, ← sum_union hd, hu]
  dsimp only [U]
  rw [sum_product' univ (range NC) (fun x c => closeChunk (J x) c v e)]
  exact sum_eq_zero fun x _ => closing_eq_zero (h.good x) (h.only x) v he

/-- The sum of the remaining closing rows tends to zero near dimension four. -/
theorem Joined.tendsto' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File} {φ : ι →
    ℕ → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R)
        (hF : ∀ i, QED.FourLoop.GroupV.Relations.Wide.File.Good (F i))
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => restSum J R (val d) ((d : ℂ) - 4)) l (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => ∑ i, QED.FourLoop.GroupV.Relations.Wide.File.closing (F i) (val d)
      ((d : ℂ) - 4)) l (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ =>
      QED.FourLoop.GroupV.Relations.Wide.File.Good.tendsto'
      (hF i) hl hi
  have h2 := h1.neg
  rw [neg_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hi] with d hd
  have he : (d : ℂ) - 4 ≠ 0 := by
    rw [sub_ne_zero]; intro h4; exact hd 4 (by rw [h4]; norm_num)
  linear_combination -(h.sum' (val d) he)

/-- Reads the packed host label at a remaining closing-row index, if present. -/
private def restKey {κ : Type} (J : κ → File) (x : (κ × ℕ) × ℕ) : Option ℕ :=
  (((J x.1.1).labs x.1.2)[x.2]?).map (unp (J x.1.1).fam)

/-- The sum of the remaining closing-row multipliers for one host label. -/
private noncomputable def restWeight {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (y : ℕ) (e : ℂ) : ℂ :=
  ∑ x ∈ R ×ˢ range 32, if restKey J x = some y then mu (J x.1.1).T x.1.2 x.2 e else 0

private theorem sum_label (K : Finset ℕ) (o : Option ℕ) (f : ℕ → ℕ) (v : ℕ → ℂ)
    (m : ℂ) (h : ∀ L, o = some L → f L ∈ K) :
    m * o.elim 0 (fun L => v (f L)) =
      ∑ y ∈ K, (if o.map f = some y then m else 0) * v y := by
  cases o with
  | none => simp
  | some L =>
    symm
    rw [sum_eq_single (f L)]
    · simp
    · intro y _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn (h L rfl)).elim

private theorem restSum_by_label {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (K : Finset ℕ) (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (v : ℕ → ℂ) (e : ℂ) : restSum J R v e = ∑ y ∈ K, restWeight J R y e * v y := by
  rw [restSum, ← sum_product']
  simp only [restWeight, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  exact sum_label K _ _ v _ fun L he =>
    hR x.1 (mem_product.mp hx).1 L (List.mem_of_getElem? he)

private theorem restWeight_eq {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (y : ℕ) (g : List ℤ) (e : ℂ)
    (hg : ∀ k < 17, ∑ x ∈ R, ∑ r ∈ range 32,
      (if restKey J (x,r) = some y then zd ((dat (J x.1).T x.2).v.sel r) k else 0) =
      -g.getD k 0) :
    restWeight J R y e = -(∑ k ∈ range 17, (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - 12)) := by
  have hf (x : (κ × ℕ) × ℕ) :
      (if restKey J x = some y then mu (J x.1.1).T x.1.2 x.2 e else 0) =
      ∑ k ∈ range 17,
        ((if restKey J x = some y then zd ((dat (J x.1.1).T x.1.2).v.sel x.2) k else 0 : ℤ) : ℂ) *
          e ^ ((k : ℤ) - 12) := by
    by_cases hx : restKey J x = some y <;> simp [hx, mu, lam]
  rw [restWeight, sum_congr rfl (fun x _ => hf x), sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_product R (range 32)]
  rw [hg k (mem_range.mp hk), Int.cast_neg, neg_mul]

/-- The target combination of integrals tends to zero when the checked Laurent coefficients cancel.
-/
theorem Joined.target' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File} {φ : ι → ℕ
    → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R)
        (hF : ∀ i, QED.FourLoop.GroupV.Relations.Wide.File.Good (F i))
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (K : Finset ℕ) (hK : ∀ y ∈ K, LabOk y)
        (t : ℕ → ℝ → ℂ) {Den : ℤ} (hD : Den ≠ 0) (g : ℕ → List ℤ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (ht : ∀ y ∈ K, QED.FourLoop.GroupV.Relations.zeroLab y = false →
        (fun d : ℝ => (Den : ℂ) * t y d - ∑ k ∈ range 17, ((g
      y).getD
        k 0 : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 12)) =O[l] fun d => ((d : ℂ) - 4) ^ 5)
    (hg : ∀ y ∈ K, QED.FourLoop.GroupV.Relations.zeroLab y = false → ∀ k < 17,
        ∑ x ∈ R, ∑ r ∈ range 32, (if (((J x.1).labs
        x.2)[r]?).map (unp (J x.1).fam) = some y then zd ((dat (J x.1).T x.2).v.sel r) k else 0) =
        -(g y).getD k 0) :
    Tendsto (fun d : ℝ => ∑ y ∈ K, t y d * val d y) l (𝓝 0) := by
  have he0 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
    have he := (Complex.continuous_ofReal.tendsto 4).comp
      (show Tendsto (fun d : ℝ => d) l (𝓝 4) from hl)
    simpa using he.sub_const (4 : ℂ)
  have hprod : (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ)) =ᶠ[l]
      fun d => (d : ℂ) - 4 := by
    filter_upwards [QED.FourLoop.GroupV.Relations.TermLimit.eventually_ne_four hi] with d hd
    have he : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
    rw [← zpow_natCast, ← zpow_add₀ he]
    norm_num
  have hterm (y : ℕ) (hy : y ∈ K) :
      Tendsto (fun d : ℝ => ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y)
        l (𝓝 0) := by
    cases hz : QED.FourLoop.GroupV.Relations.zeroLab y with
    | true =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hi, QED.FourLoop.GroupV.Relations.TermLimit.eventually_pos hl] with d hd hdpos
      rw [zero_val' hz hd hdpos, mul_zero]
    | false =>
      have hO := (ht y hy hz).mul (QED.FourLoop.GroupV.Relations.TermLimit.pole (hK y hy) hl hi)
      refine ((hO.congr' (EventuallyEq.rfl) hprod).trans_tendsto he0).congr fun d => ?_
      change (_ - _) * val d y = _
      rw [restWeight_eq J R y (g y) _ (hg y hy hz), sub_eq_add_neg]
  have hsum : Tendsto
      (fun d : ℝ => ∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y)
      l (𝓝 0) := by
    simpa using tendsto_finsetSum K hterm
  have htotal := (hsum.sub (h.tendsto' hF hl hi)).const_mul ((Den : ℂ)⁻¹)
  simp only [sub_zero, mul_zero] at htotal
  refine htotal.congr fun d => ?_
  have hDen : (Den : ℂ) ≠ 0 := by exact_mod_cast hD
  have hsplit :
      (∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y) =
        (Den : ℂ) * (∑ y ∈ K, t y d * val d y) + restSum J R (val d) ((d : ℂ) - 4) := by
    rw [restSum_by_label J R K hR, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [add_mul, mul_assoc]
  change (Den : ℂ)⁻¹ *
    ((∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y) -
      restSum J R (val d) ((d : ℂ) - 4)) = _
  rw [hsplit, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hDen, one_mul]

/-- The polynomial with the given list of coefficients in ascending order. -/
private noncomputable def listPoly (P : List ℤ) : ℂ[X] :=
  ∑ k ∈ range P.length, monomial k (P.getD k 0 : ℂ)

private theorem listPoly_coeff (P : List ℤ) (i : ℕ) :
    (listPoly P).coeff i = (P.getD i 0 : ℂ) := by
  rw [listPoly, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  by_cases hi : i < P.length
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      Option.getD_none, Int.cast_zero]

private theorem listPoly_eval_sum (P : List ℤ) (z : ℂ) :
    (listPoly P).eval z = ∑ k ∈ range P.length, (P.getD k 0 : ℂ) * z ^ k := by
  simp only [listPoly, eval_finsetSum, eval_monomial]

private theorem ev_eq_sum (P : List ℤ) (z : ℂ) :
    ev P z = ∑ k ∈ range P.length, (P.getD k 0 : ℂ) * z ^ k := by
  induction P with
  | nil => simp [ev]
  | cons x P ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    change (x : ℂ) + z * ev P z = _ + x
    rw [ih, mul_sum, add_comm (x : ℂ)]
    refine congrArg (· + (x : ℂ)) (sum_congr rfl fun k _ => ?_)
    rw [pow_succ]
    ring

private theorem listPoly_eval (P : List ℤ) (z : ℂ) : (listPoly P).eval z = ev P z :=
  (listPoly_eval_sum P z).trans (ev_eq_sum P z).symm

private theorem listPoly_mul_coeff (P Q : List ℤ) (i : ℕ) :
    (listPoly P * listPoly Q).coeff i = (mulC P Q i : ℂ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mulC, RelationRowProof.list_range_sum]
  simp only [listPoly_coeff, Int.cast_sum, Int.cast_mul]

private theorem laurent_eq {g : List ℤ} (hg : g.length = 17) {z : ℂ} (hz : z ≠ 0) :
    (∑ k ∈ range 17, (g.getD k 0 : ℂ) * z ^ ((k : ℤ) - 12)) = ev g z / z ^ 12 := by
  rw [ev_eq_sum, hg, sum_div]
  apply sum_congr rfl
  intro k _
  rw [zpow_sub₀ hz, zpow_natCast, show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast, mul_div_assoc]

/-- A successful coefficient check bounds the remainder of the Laurent expansion by order five. -/
theorem exp_ok' {Den : ℤ} {num den : List ℤ} {v : ℕ} {g : List ℤ}
    (h : expOk Den num den v g = true) {l : Filter ℝ}
    (hl : Tendsto (fun d : ℝ => d) l (𝓝[≠] 4)) :
    (fun d : ℝ => (Den : ℂ) * (ev num ((d : ℂ) - 4) / ev den ((d : ℂ) - 4)) -
      ∑ k ∈ range 17, (g.getD k 0 : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 12)) =O[l]
        fun d => ((d : ℂ) - 4) ^ 5 := by
  simp only [expOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hg, hv⟩, hlead⟩, hr⟩ := h
  let P : ℂ[X] := C (Den : ℂ) * (X ^ 12 * listPoly num) - listPoly den * listPoly g
  obtain ⟨W, hW⟩ : X ^ v ∣ listPoly den := X_pow_dvd_iff.mpr (by
    intro i hi
    rw [listPoly_coeff, hv i hi, Int.cast_zero])
  obtain ⟨R, hR⟩ : X ^ (17 + v) ∣ P := X_pow_dvd_iff.mpr (by
    intro i hi
    have he := hr i hi
    simp only [P, coeff_sub, coeff_C_mul, coeff_X_pow_mul', listPoly_coeff, listPoly_mul_coeff]
    apply sub_eq_zero.mpr
    by_cases hi' : 12 ≤ i
    · rw [ite_eq_left hi'] at he ⊢
      exact_mod_cast he
    · rw [ite_eq_right hi'] at he ⊢
      simpa only [mul_zero, Int.cast_zero] using congrArg (fun n : ℤ => (n : ℂ)) he)
  have hW0 : W.eval 0 ≠ 0 := by
    have he := congrArg (fun Q : ℂ[X] => Q.coeff v) hW
    rw [listPoly_coeff, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at he
    rw [← coeff_zero_eq_eval_zero, ← he]
    exact_mod_cast hlead
  let e := fun d : ℝ => (d : ℂ) - 4
  have he : Tendsto e l (𝓝 0) := by
    have hd : Tendsto (fun d : ℝ => d) l (𝓝 4) := hl.mono_right nhdsWithin_le_nhds
    have hc : Tendsto (fun d : ℝ => (d : ℂ)) l (𝓝 (4 : ℂ)) := by
      have hc' := Complex.continuous_ofReal.continuousAt.tendsto.comp hd
      change Tendsto (fun d : ℝ => (d : ℂ)) l (𝓝 ((4 : ℝ) : ℂ)) at hc'
      convert hc' using 1
    simpa only [e, sub_self] using hc.sub (tendsto_const_nhds (x := (4 : ℂ)))
  have hWlim : Tendsto (fun d => W.eval (e d)) l (𝓝 (W.eval 0)) :=
    W.continuousAt.tendsto.comp he
  have hRlim : Tendsto (fun d => R.eval (e d)) l (𝓝 (R.eval 0)) :=
    R.continuousAt.tendsto.comp he
  have hb : (fun d => e d ^ 5 * (R.eval (e d) / W.eval (e d))) =O[l] (fun d => e d ^ 5) := by
    simpa only [Pi.mul_apply, Pi.div_apply, mul_one] using
      (isBigO_refl (fun d => e d ^ 5) l).mul ((hRlim.div hWlim hW0).isBigO_one ℂ)
  have hne : ∀ᶠ d in l, d ≠ (4 : ℝ) := hl.eventually self_mem_nhdsWithin
  refine hb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne, hWlim.eventually_ne hW0] with d hd hw
  let z := e d
  have hz : z ≠ 0 := by
    change (d : ℂ) - 4 ≠ 0
    rw [sub_ne_zero]
    exact_mod_cast hd
  change z ^ 5 * (R.eval z / W.eval z) =
    (Den : ℂ) * (ev num z / ev den z) - ∑ k ∈ range 17, (g.getD k 0 : ℂ) * z ^ ((k : ℤ) - 12)
  have hden : ev den z = z ^ v * W.eval z := by
    simpa only [listPoly_eval, eval_mul, eval_pow, eval_X] using congrArg (fun Q : ℂ[X] => Q.eval z)
        hW
  have hnum : (Den : ℂ) * (z ^ 12 * ev num z) - ev den z * ev g z = z ^ (17 + v) * R.eval z := by
    simpa only [P, eval_sub, eval_mul, eval_pow, eval_C, eval_X, listPoly_eval] using
      congrArg (fun Q : ℂ[X] => Q.eval z) hR
  have hB : ev den z ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (pow_ne_zero _ hz) hw
  symm
  rw [laurent_eq hg hz]
  calc
    _ = ((Den : ℂ) * (z ^ 12 * ev num z) - ev den z * ev g z) / (z ^ 12 * ev den z) := by
      field_simp [hz, hB]
    _ = z ^ 5 * (R.eval z / W.eval z) := by
      rw [hnum, hden, show 17 + v = 5 + (12 + v) by omega, pow_add z 5, pow_add z 12]
      field_simp [hz, hw]

end QED.FourLoop.GroupV.Relations.Wide
