/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateIdentity
public import QED.FourLoop.GroupV.Relations.MoveLabelBounds
public import QED.FourLoop.GroupV.Relations.ClosingRows
public import QED.FourLoop.GroupV.Relations.RelationLabelBounds

/-!
# Closing File Limit

Why the closing rows of a checked file tend to zero near dimension four.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV Finset Filter Topology QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
open scoped Asymptotics

namespace QED.FourLoop.GroupV.Relations
namespace TermLimit

private theorem sc_zero {T : Tr} {p : Pl} (h : p.co T = 0) : p.sc T = 0 := by
  unfold Pl.sc; rw [h]; simp
/-- The sum of a row does not change if the values agree at the labels of its terms with nonzero
coefficient. -/
theorem rowSum_congr {T : Tr} {V W : ℕ → ℂ} {e : ℂ} {c r : ℕ}
    (h : ∀ p ∈ allPl T, p.c = c → p.r = r → p.co T ≠ 0 → V (p.lab T) = W (p.lab T)) : rowSum T V e c
        r = rowSum T W e c r := by
  unfold rowSum
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
  by_cases h0 : p.co T = 0
  · rw [sc_zero h0]; simp
  · rw [h p h1 h2 h3 h0]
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
    rowSum_congr fun p hp _ _ h => (ite_eq_left ⟨p, hp, h, rfl⟩).symm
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

/-- For an irregular dimension `d` every sector is fine. -/
theorem fine (k : Fin 17) {d : ℝ} (hd : Irr d) : prob.Fine d 1 k := by
  have h : probShell.Fine d 1 k := (shell k).fine hd (by norm_num)
  unfold Prob.Fine at h ⊢
  rw [sq_probShell] at h
  rw [sq_prob]
  exact h
private theorem packVal_one {κ : ℕ} (h : κ / 16 ^ 14 < 17) (d : ℝ) : prob.packVal 14 d 1 κ =
    probShell.packVal 14 d 1 κ := by
  let k : Fin 17 := ⟨κ / 16 ^ 14, h⟩
  have hk : κ / 16 ^ 14 = (k : ℕ) := rfl
  rw [Prob.packVal_eq (P := prob) (sec_K k) hk, Prob.packVal_eq (P := probShell) (sec_K k) hk]
  exact val_one d 1 k _ h
/-- The value of the integral of a valid label is of order at most `(d - 4) ^ (-4)` near
dimension four. -/
theorem pole {κ : ℕ} (h : LabOk κ) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    (fun d : ℝ => prob.packVal 14 d 1 κ) =O[l] fun d => ((d : ℂ) - 4) ^ (-4 : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 17, κ / 16 ^ 14 = k := ⟨⟨_, h.1⟩, rfl⟩
  have h1 := ((shell k).packPole (sec_K k) hk (fun a ha h2 => h.2 a ha (by
    have : (probShell.sec k).N = 11 := sec_N k
    omega)) hl hi (t₀ := 1) (by norm_num)).at_const
  simp only [packVal_one h.1]
  refine h1.congr_right fun d => ?_
  show (((d : ℂ) - 4)⁻¹) ^ 4 = _
  rw [zpow_neg, inv_pow]; rfl

/-- Irregular dimensions are eventually different from `4`. -/
theorem eventually_ne_four {l : Filter ℝ} (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∀ᶠ d : ℝ in l, d ≠ 4 :=
  hi.mono fun d hd h4 => hd 4 (by rw [h4]; norm_num)

/-- Dimensions near `4` are eventually positive. -/
theorem eventually_pos {l : Filter ℝ} (hl : l ≤ 𝓝 (4 : ℝ)) :
    ∀ᶠ d : ℝ in l, 0 < d :=
  hl (lt_mem_nhds (by norm_num))

end TermLimit

/-- The sum of the closing rows of a checked file tends to zero near dimension four. -/
theorem File.Good.tendsto' {F : File} (h : F.Good) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => F.closing (val d) ((d : ℂ) - 4)) l (𝓝 0) := by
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
    filter_upwards [hi, TermLimit.eventually_pos hl] with d hd hdpos
    cases he : F.info c with
    | none =>
      rw [he] at hk
      exact none_row hk _ _ _
    | some info =>
      rw [he] at hk
      cases info with
      | rel k i j A B s cE f gs =>
        obtain ⟨⟨hki, hkj, hf⟩, h1, _, h2⟩ := hk
        exact rel_row hc hr (scalOk k) (TermLimit.fine k hd) (sec_K k) hki hkj hf h1 h2
      | move m w A B f1 f0 gb grp gs =>
        obtain ⟨⟨hmk, hmk', hm, hf, hf'⟩, him, h1, h2⟩ := hk
        exact move_row hc hr hdpos hm (TermLimit.fine ⟨m.k, hmk⟩ hd)
          (TermLimit.fine ⟨m.k', hmk'⟩ hd) (sec_K ⟨m.k, hmk⟩) (sec_K ⟨m.k', hmk'⟩) hf hf' him h1 h2
      | close Ls =>
        have hLs : Ls = [] := by
          simpa only [File.labs, he, Option.map_some, Info.labs, Option.getD_some] using hls
        rw [close_row hc hr hk, hLs]
        rfl
  have ht := TermLimit.cert_tendsto_used h.right
    (tendsto_nhdsWithin_iff.mpr ⟨hl, TermLimit.eventually_ne_four hi⟩) (labVal prob F.fam)
    (fun p hp hp0 => TermLimit.pole (hLab p hp hp0) hl hi) C hC h0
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


end QED.FourLoop.GroupV.Relations
