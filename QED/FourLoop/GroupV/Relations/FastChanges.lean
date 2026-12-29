/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PreparedChanges
public import QED.FourLoop.GroupV.Relations.ChangeFormSoundness

/-!
# Fast Changes

Soundness of the fast change-of-variables check for packed certificates.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations
open ChangeProof

private theorem line_recover {x : List ℕ} (hx : rowsOk x = true) {k k' a b : ℕ}
    (hk : k < 17) (hk' : k' < 17) (ha : a < 14) (hb : b < 14)
    (h : Nat.land (pull (hvOf ((prob.sec k).var a)) x) lineMask = at8 (hdOf k').q (b + 2)) :
    pullCoeff x ((prob.sec k).var a) = varCoeff ((prob.sec k').var b) := by
  have hm := low_eq (pull (hvOf ((prob.sec k).var a)) x) 800
  have hmask : lineMask = 2 ^ 800 - 1 := by
    unfold lineMask
    generalize (800 : ℕ) = n
    rfl
  rw [← hmask] at hm
  rw [h, at8_q _ _ (by omega)] at hm
  change (qOf ((prob.sec k').var b) : ℤ) ≡ _ [ZMOD _] at hm
  have he := ((qOf_mod _).symm.trans hm).trans (pull_mod hx _)
  refine encode_inj (B := LBase) (by positivity) _ _ (fun l => ?_)
    (by simpa only [LBase, ← pow_mul] using he.symm)
  have h₁ := host_pull_bound hx hk ha l
  have h₂ := host_coeff_bound hk' hb l
  have ht :=
    abs_sub_triangle (pullCoeff x ((prob.sec k).var a) l) (varCoeff ((prob.sec k').var b) l)
  change |_| < (4294967296 : ℤ)
  omega

private theorem line_recover_entries {x : List ℕ} {v w : Var}
    (h : pullCoeff x v = varCoeff w) :
    v.a = w.a ∧ v.b = w.b ∧ ∀ i j : Fin 5,
      pullX 4 (matX x) v.u i * pullX 4 (matX x) v.v j +
      pullX 4 (matX x) v.v i * pullX 4 (matX x) v.u j = w.mat i j := by
  refine ⟨congrFun h 23, congrFun h 24, fun i j => ?_⟩
  let l : Fin 25 := ⟨eL i + eL j, (big_lanes i j).trans (by decide)⟩
  have he := congrArg ((if i = j then 2 else 1 : ℤ) * ·) (congrFun h l)
  change (if i = j then 2 else 1 : ℤ) *
      quadAt (fun r => pullX 4 (matX x) v.u r) (fun r => pullX 4 (matX x) v.v r) v.a v.b
        (eL i + eL j) =
    (if i = j then 2 else 1 : ℤ) * quadAt (fun r => w.u.getD r 0) (fun r => w.v.getD r 0) w.a w.b
      (eL i + eL j) at he
  rw [quad_hit, quad_hit] at he
  exact he

private theorem ext_matrix_lane (e : ℤ) (i j : Fin 5) :
    (if i = j then 2 else 1) * externalLanes e ⟨eL i + eL j, (big_lanes i j).trans (by decide)⟩ =
      -(if i.val = 4 ∧ j.val = 4 then 2 * e else 0) := by
  have hh : ∀ i j : Fin 5, eL i + eL j = 22 ↔ i.val = 4 ∧ j.val = 4 := by decide
  have hb := big_lanes i j
  have h₂₄ : eL i + eL j ≠ 24 := by omega
  simp only [externalLanes, oneLane, Fin.ext_iff]
  change (if i.val = j.val then 2 else 1 : ℤ) *
      ((if eL i + eL j = 22 then -e else 0) + if eL i + eL j = 24 then -e else 0) = _
  rw [ite_eq_right h₂₄, add_zero]
  simp only [hh i j]
  by_cases h : i.val = 4 ∧ j.val = 4
  · have he : i.val = j.val := h.1.trans h.2.symm
    simp only [ite_eq_left h, ite_eq_left he]
    ring
  · simp only [ite_eq_right h, mul_zero, neg_zero]

private theorem form_recover_entries {p : PC} {a : ℕ} (ha : a < 14) (hk' : p.k' < 17)
    (hv : ValidForm 0 40 (p.fs.getD a []))
    (he : (fun l => lsum (formTerms (p.ec.getD a (128, 128)) (p.fs.getD a []))
        (fun i => qCoeff p.k' i l)) =
      (fun l => pullCoeff p.x ((prob.sec p.k).var a) l +
        externalLanes (((p.ec.getD a (128,128)).1 : ℤ) - 128) l)) :
    (∀ u ∈ (p.chg.form a).2, u.1 < (prob.sec p.chg.k').K + 2) ∧
    fcoef (p.chg.form a).2 0 +
        ∑ c : Fin (prob.sec p.chg.k').K, p.chg.chA a c * ((prob.sec p.chg.k').var c).a =
      p.chg.D * ((prob.sec p.chg.k).var a).a + (p.chg.form a).1 * prob.s₀ ∧
    fcoef (p.chg.form a).2 1 +
        ∑ c : Fin (prob.sec p.chg.k').K, p.chg.chA a c * ((prob.sec p.chg.k').var c).b =
      p.chg.D * ((prob.sec p.chg.k).var a).b + (p.chg.form a).1 * prob.s₁ ∧
    ∀ i ≤ prob.L, ∀ j ≤ prob.L,
      ∑ c : Fin (prob.sec p.chg.k').K, p.chg.chA a c * ((prob.sec p.chg.k').var c).mat i j +
        (if i = prob.L ∧ j = prob.L then 2 * (p.chg.form a).1 else 0) =
      p.chg.D * (pullX prob.L p.chg.X ((prob.sec p.chg.k).var a).u i *
        pullX prob.L p.chg.X ((prob.sec p.chg.k).var a).v j +
        pullX prob.L p.chg.X ((prob.sec p.chg.k).var a).v i *
        pullX prob.L p.chg.X ((prob.sec p.chg.k).var a).u j) := by
  let F := (p.chg.form a).2
  let e := (p.chg.form a).1
  let w := (prob.sec p.k).var a
  have hF : F = formTerms (p.ec.getD a (128, 128)) (p.fs.getD a []) :=
    congrArg Prod.snd (chg_form ha)
  have he' : e = ((p.ec.getD a (128, 128)).1 : ℤ) - 128 :=
    congrArg Prod.fst (chg_form ha)
  have hK : (prob.sec p.chg.k').K = 14 := sec_length hk'
  have hb : ∀ u ∈ F, u.1 < (prob.sec p.chg.k').K + 2 := by
    rw [hK, hF]
    exact formTerm_index hv _
  have hh (l : Fin 25) := congrFun he l
  have hc (l : Fin 25) : fcoef F 0 * oneLane 23 1 l + fcoef F 1 * oneLane 24 1 l +
      ∑ c : Fin (prob.sec p.chg.k').K, fcoef F (c + 2) * varCoeff ((prob.sec p.k').var c) l =
        pullCoeff p.x w l + externalLanes e l := by
    have h := hh l
    change lsum (formTerms ..) (fun i => qCoeff p.k' i l) = _ at h
    rw [← hF, ← he'] at h
    unfold qCoeff at h
    rw [lsum_eq _ hb] at h
    exact h
  refine ⟨hb, ?_, ?_, ?_⟩
  · change fcoef F 0 +
        (∑ c : Fin (prob.sec p.chg.k').K, fcoef F (c + 2) * ((prob.sec p.k').var c).a) =
      (1 : ℤ) * w.a + e * 0
    simpa [oneLane, externalLanes, varCoeff, quad, quadAt, pullCoeff] using hc 23
  · change fcoef F 1 +
        (∑ c : Fin (prob.sec p.chg.k').K, fcoef F (c + 2) * ((prob.sec p.k').var c).b) =
      (1 : ℤ) * w.b + e * (-1)
    simpa [oneLane, externalLanes, varCoeff, quad, quadAt, pullCoeff] using hc 24
  · intro i hi j hj
    change i ≤ 4 at hi
    change j ≤ 4 at hj
    let i₀ : Fin 5 := ⟨i, by omega⟩
    let j₀ : Fin 5 := ⟨j, by omega⟩
    let l : Fin 25 := ⟨eL i₀ + eL j₀, (big_lanes i₀ j₀).trans (by decide)⟩
    have hl₁ : l ≠ 23 := fun h => by
      have hh := congrArg Fin.val h
      have hb := big_lanes i₀ j₀
      change eL i₀ + eL j₀ = 23 at hh
      omega
    have hl₂ : l ≠ 24 := fun h => by
      have hh := congrArg Fin.val h
      have hb := big_lanes i₀ j₀
      change eL i₀ + eL j₀ = 24 at hh
      omega
    have h := hc l
    simp only [oneLane, ite_eq_right hl₁, ite_eq_right hl₂, mul_zero, zero_add] at h
    let d : ℤ := if i₀ = j₀ then 2 else 1
    have hmul := congrArg (d * ·) h
    rw [mul_add] at hmul
    simp only [Finset.mul_sum] at hmul
    have hterm (b : Fin (prob.sec p.chg.k').K) :
        d * (fcoef F (b + 2) * varCoeff ((prob.sec p.k').var b) l) =
          fcoef F (b + 2) * ((prob.sec p.k').var b).mat i j := by
      rw [mul_left_comm]
      congr 1
      let v := (prob.sec p.k').var b
      exact quad_hit (fun r => v.u.getD r 0) (fun r => v.v.getD r 0) v.a v.b i₀ j₀
    simp_rw [hterm] at hmul
    have hp : d * pullCoeff p.x w l =
        pullX 4 (matX p.x) w.u i * pullX 4 (matX p.x) w.v j +
        pullX 4 (matX p.x) w.v i * pullX 4 (matX p.x) w.u j :=
      quad_hit (fun r => pullX 4 (matX p.x) w.u r)
        (fun r => pullX 4 (matX p.x) w.v r) w.a w.b i₀ j₀
    rw [hp, ext_matrix_lane e i₀ j₀] at hmul
    change _ = _ + -(if i = 4 ∧ j = 4 then 2 * e else 0) at hmul
    change (∑ c : Fin (prob.sec p.chg.k').K, fcoef F (c + 2) * ((prob.sec p.k').var c).mat i j) +
      (if i = 4 ∧ j = 4 then 2 * e else 0) =
        (1 : ℤ) * (pullX 4 (matX p.x) w.u i * pullX 4 (matX p.x) w.v j +
          pullX 4 (matX p.x) w.v i * pullX 4 (matX p.x) w.u j)
    rw [one_mul, hmul]
    ring

/-- The packed checker implies both of the original checks. -/
theorem PC.good {p : PC} {H H' : HD} {f0 : ℕ} (h : H = hdOf p.k) (h' : H' = hdOf p.k')
    (hk : p.k < 17) (hk' : p.k' < 17) (ht : p.okF H H' f0 = true) :
    p.mv.ok f0 = true ∧ prob.ChgOk p.mv.m := by
  subst H H'
  obtain ⟨hf0, hx, hy, hi, hl, hsp, hl1, hform, hgb, hg, hgl, hs⟩ := okF_spec ht
  have hls := lines_spec hl
  obtain ⟨_, _, hfs, hfields⟩ := formsOk_spec hform
  rw [hd_length hk] at hfs
  have hfield a (ha : a < 14) := hfields a (by simpa only [hd_length hk] using ha)
  have hv a (ha : a < 14) := (hfield a ha).1
  refine ⟨mv_sound hf0 hfs hv hls hl1 hgb hg hgl hs, ?_⟩
  change prob.ChgOk p.chg
  refine ⟨?_, ?_, hls.fst, hls.snd, ?_, ?_, by change (1 : ℕ) ≠ 0; decide, ?_, ?_⟩
  · intro j hj
    have h : j < 5 := by have : j ≤ 4 := hj; omega
    exact ⟨row_last hx ⟨j, h⟩, row_last hy ⟨j, h⟩⟩
  · intro i hi' j hj
    have ha : i < 5 := by have : i ≤ 4 := hi'; omega
    have hb : j < 5 := by have : j ≤ 4 := hj; omega
    change sumR (4 + 1) (fun a => ent (matX p.x) i a * ent (matX p.y) a j) =
      if i = j then 1 else 0
    simpa only [pullX, ent, Fin.ext_iff] using inv_spec hx hy hi ⟨i, ha⟩ ⟨j, hb⟩
  · intro w hw
    obtain ⟨ha, hb, hline, hq⟩ := hls.pair w hw
    obtain ⟨hb', hl'⟩ := (hostLine_spec p.k' w.2 hb).1 hline
    rw [hd_var hk ha] at hq
    have he := line_recover hx hk hk' ha hb hq
    have hfirst := pull_eq_line hx hy hi hk ha _ hl' he
    obtain ⟨ha', hb'', hmat⟩ := line_recover_entries he
    refine ⟨hfirst, hb', hl', ha', hb'', fun i hi j hj => ?_⟩
    exact hmat ⟨i, by have : i ≤ 4 := hi; omega⟩ ⟨j, by have : j ≤ 4 := hj; omega⟩
  · exact span_eq hk' hls.snd (fun w hw => (hls.pair w hw).2.1) hsp
  · simp [PC.chg, sec_length hk]
  · intro a ha hna
    change a ∉ p.ls.map Prod.fst at hna
    have ha' : a < 14 := ha.trans_eq (sec_length hk)
    have hd : lineBit p.l1 (0 + a) ≠ 1 := by
      rw [hl1, lsumN_mask, Nat.zero_add, mask_lineBit hls.fst (line_map_bound hls).1 ha']
      simpa [memberBit] using hna
    obtain ⟨hc₁, hc₂, he⟩ := (hfield a ha').2 hd
    rw [hd_var hk ha'] at he
    exact form_recover_entries ha' hk' (hv a ha') (form_recover hx hk hk' ha' hc₁ hc₂ (hv a ha') he)

/-- An accepted packed change gives a checked move between the indicated families. -/
theorem PC.mvOk {p : PC} {H H' : HD} {k k' f1 f0 : ℕ} {fam : List ℕ}
    (h : H = hdOf k) (h' : H' = hdOf k') (h1 : Nat.beq p.k k = true) (h2 : Nat.beq p.k' k' = true)
    (h3 : Nat.beq (fam.getD f1 0) k = true) (h4 : Nat.beq (fam.getD f0 0) k' = true)
    (ht : andB (Nat.ble k 16) (andB (Nat.ble k' 16) (p.okF H H' f0)) = true) :
    MvOk fam p.mv f1 f0 := by
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := Nat.eq_of_beq_eq_true h4
  subst e1 e2
  obtain ⟨h₁, h₂, h₃⟩ := by simpa only [andB_true, Nat.ble_eq] using ht
  have hk : p.k < 17 := by omega
  have hk' : p.k' < 17 := by omega
  obtain ⟨hm, hc⟩ := PC.good h h' hk hk' h₃
  exact ⟨hm, hc, hk, hk', e3, e4⟩

end QED.FourLoop.GroupV.Relations
