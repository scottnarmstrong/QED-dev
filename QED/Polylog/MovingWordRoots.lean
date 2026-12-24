/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWordFib

/-!
# Fibration across several roots

`mwordGlues o rs`: words continued through the roots `rs`, in increasing order, measured from `o`.
`fib_roots`: a function of a word with the derivative rule of the words at infinity, which matches
at every root and equals the fibration near `0`, equals the glued fibration at every point that is
not a root. The roots may lie in any order relative to each other.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog.MwordTable QED.Polylog.MwordSum QED.Polylog.MwordFamily

namespace QED.Polylog

/-- Words continued through the roots `rs`, given in increasing order, measured from `o`. -/
noncomputable def mwordGlues (o : ℝ) : List ℝ → List ℝ → ℝ → ℝ
  | [] => mword
  | a :: rs => mwordGlue (a - o) (mwordGlues a rs)

/-- The letters allowed in `mwordGlues`. -/
def GluesP (o : ℝ) : List ℝ → ℝ → Prop
  | [] => (0 ≤ ·)
  | a :: rs => fun c => (0 ≤ c ∨ c ≤ -(a - o)) ∧ GluesP a rs (c + (a - o))

/-- The roots, measured from `o`. -/
def gluesE (o : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | a :: rs => insert (a - o) ((· + (a - o)) '' gluesE a rs)

/-- The values at infinity. -/
noncomputable def gluesV (o : ℝ) : List ℝ → List ℝ → ℝ
  | [] => mwordInf
  | a :: rs => mwordGlueInf (a - o) (gluesV a rs)

theorem gluesCont : ∀ {o : ℝ} {rs : List ℝ}, (o :: rs).Pairwise (· < ·) →
    MwordCont (GluesP o rs) (gluesE o rs) (mwordGlues o rs) (gluesV o rs)
  | _, [], _ => mwordCont_mword
  | _, _ :: _, h => (gluesCont h.of_cons).glue (sub_pos.2 (List.rel_of_pairwise_cons h
      List.mem_cons_self))

theorem gluesP_of : ∀ {o : ℝ} {rs : List ℝ}, (o :: rs).Pairwise (· < ·) → ∀ {c : ℝ},
    (0 ≤ c ∨ ∃ r ∈ rs, c = o - r) → GluesP o rs c
  | _, [], _, _, h => h.resolve_right (by simp)
  | o, a :: rs, h, c, hc => by
    have ha : o < a := List.rel_of_pairwise_cons h List.mem_cons_self
    have hr (r) (hr : r ∈ a :: rs) : a ≤ r := (List.mem_cons.1 hr).elim (·.ge)
      fun hr => (List.rel_of_pairwise_cons h.of_cons hr).le
    refine ⟨?_, gluesP_of h.of_cons ?_⟩ <;> rcases hc with hc | ⟨r, hr', rfl⟩
    · exact .inl hc
    · exact .inr (by linarith [hr r hr'])
    · exact .inl (by linarith)
    · rcases List.mem_cons.1 hr' with rfl | hr'
      · exact .inl (by simp)
      · exact .inr ⟨r, hr', by ring⟩

theorem gluesE_sub : ∀ {o : ℝ} {rs : List ℝ} {x : ℝ}, x ∈ gluesE o rs → o + x ∈ rs
  | _, [], _, h => h.elim
  | o, a :: rs, x, h => by
    rcases Set.mem_insert_iff.1 h with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (by convert gluesE_sub hy using 1; ring)

theorem MwordMatch.congr {b : ℝ} {f g : ℝ → ℝ} (h : MwordMatch b f) (e : ∀ᶠ y in 𝓝 b, f y = g y) :
    MwordMatch b g := by
  obtain ⟨A, h1, h2⟩ := h
  have t (σ : ℝ) : Tendsto (fun ε => b + σ * ε) (𝓝[>] 0) (𝓝 b) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 b
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ⟨A, h1.congr (by simpa [EventuallyEq] using (t 1).eventually e),
    h2.congr (by simpa [EventuallyEq, ← sub_eq_add_neg] using (t (-1)).eventually e)⟩

theorem mwordMatch_conv {b : ℝ} {g : List ℝ → ℝ} : ∀ {w : List ℝ} {F : List ℝ → ℝ → ℝ},
    (∀ u v, u ++ v = w → MwordMatch b (F u)) → MwordMatch b fun y => mwordConv (F · y) g w
  | [], _, h => (h [] [] rfl).mul (mwordMatch_const b _)
  | a :: w, F, h => ((h [] _ rfl).mul (mwordMatch_const b _)).add
      (mwordMatch_conv (F := fun u => F (a :: u)) fun u v huv => h _ v (by simp [huv]))

theorem gluesMatch : ∀ {o : ℝ} {rs : List ℝ}, (o :: rs).Pairwise (· < ·) → ∀ r ∈ rs, ∀ w,
    (∀ c ∈ w, GluesP o rs c) → MwordMatch (r - o) (mwordGlues o rs w)
  | _, [], _, _, h, _, _ => (List.not_mem_nil h).elim
  | o, a :: rs, h, r, hr, w, hw => by
    have ha : o < a := List.rel_of_pairwise_cons h List.mem_cons_self
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (gluesCont h.of_cons).glue_match (sub_pos.2 ha) hw
    have har : a < r := List.rel_of_pairwise_cons h.of_cons hr
    refine (mwordMatch_conv (b := r - o) (g := mwordAt (a - o)) (w := w)
      (F := fun x u => mwordGlues a rs (x.map (· + (a - o))) (u - (a - o))) fun x v hxv => ?_).congr
        ?_
    · obtain ⟨A, h1, h2⟩ := gluesMatch h.of_cons r hr _ (map_letters hxv fun c hc => (hw c hc).2)
      exact ⟨A, h1.congr (.of_forall fun ε => by simp only; ring_nf),
        h2.congr (.of_forall fun ε => by simp only; ring_nf)⟩
    · filter_upwards [lt_mem_nhds (show a - o < r - o by linarith)] with u hu
      simp [mwordGlues, mwordGlue, not_lt.2 hu.le]

/-- **Fibration across several roots.** `H` has the derivative rule of the words at infinity
outside the finite set `Z` of roots, matches at every root, and equals the fibration on `(0, B₀)`,
`B₀ = min Z`. Then `H` is the glued fibration at every point outside `Z`. -/
theorem fib_roots {T : MwordTable} {Z : Finset ℝ} {B₀ s : ℝ} {c c' : ℕ → ℝ → ℝ} {R Λ : ℕ → ℝ}
    (hZ : ∀ r ∈ Z, B₀ ≤ r) (hB : B₀ ∈ Z) (hB₀ : 0 < B₀) (hR0 : R 0 = 0)
    (hR : ∀ k, 0 < k → 0 < R k ∨ -R k ∈ Z) (hT : T.ok = true)
    (h₀ : MwordFamily T B₀ s c c' (fun k y => (y + R k)⁻¹) Λ)
    (hg : ∀ p ∈ T.gaps, ∀ y > 0, y ∉ Z → (p.2.2.map fun k => (k.2 : ℝ) * (y + R k.1)⁻¹).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y)
    {H : List ℕ → ℝ → ℝ} {P : List ℕ → Prop}
    (hP : ∀ w, P w → (∀ i ∈ w, i < T.lead.length) ∧ ∀ u, u.Sublist w → P u)
    (h1 : ∀ y > 0, H [] y = 1) (hm : ∀ w, P w → ∀ r ∈ Z, MwordMatch r (H w))
    (hd : ∀ w, P w → ∀ y > 0, y ∉ Z → HasDerivAt (H w)
      (mwordVar (fun i j => gapValue T (fun k y => (y + R k)⁻¹) i j y) 0 (H · y) w) y)
    (hl : ∀ n w, w.length ≤ n → P w → ∀ y ∈ Ioo 0 B₀,
      H w y = (fib T n w).value s Λ fun v => mwordK (fun k y => (y + R k)⁻¹) 0 v y)
    {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) {n : ℕ} {w : List ℕ} (hn : w.length ≤ n) (hw : P w) :
    H w y = (fib T n w).value s Λ fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y := by
  set L := Z.sort (· ≤ ·) with hL
  set G : List ℕ → ℝ → ℝ := fun v y => mwordGlues 0 L (v.map R) y with hG
  have hmem (r : ℝ) : r ∈ L ↔ r ∈ Z := Finset.mem_sort _
  have hpw : (0 :: L).Pairwise (· < ·) := List.pairwise_cons.2 ⟨fun r hr =>
    hB₀.trans_le (hZ r ((hmem r).1 hr)), ((Finset.pairwise_sort Z _).and
      (Finset.sort_nodup Z _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩
  have hlet (v : List ℕ) : ∀ c ∈ v.map R, GluesP 0 L c := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k _
    refine gluesP_of hpw ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · exact .inl hR0.ge
    · exact (hR k hk).imp le_of_lt fun h => ⟨_, (hmem _).2 h, by ring⟩
  have hC := gluesCont hpw
  have hK (k : ℕ) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) : y + R k ≠ 0 := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hR0, hy.ne']
    rcases hR k hk with h | h
    · linarith
    · intro e; exact hyZ (by convert h using 1; linarith)
  have behind (b B : ℝ) (hb : b ∈ Z) (hB : ∀ r ∈ Z, r ∉ Ioo b B) :
      MwordBehind T b B c c' (fun k y => (y + R k)⁻¹) G := by
    have hb0 : 0 < b := hB₀.trans_le (hZ b hb)
    have hy (y) (hy : y ∈ Ioo b B) : 0 < y ∧ y ∉ Z := ⟨hb0.trans hy.1, fun h => hB y h hy⟩
    exact { ker := fun k => ContinuousOn.inv₀ (by fun_prop) fun y h => hK k (hy y h).1 (hy y h).2
            gap := fun p hp y h => hg p hp y (hy y h).1 (hy y h).2
            nil := fun y => hC.nil y
            word := fun k v y h => hC.deriv _ _ (hlet (k :: v)) y (hy y h).1 fun e =>
              (hy y h).2 ((hmem _).1 (by simpa using gluesE_sub e))
            glue := fun v => by simpa using gluesMatch hpw b ((hmem b).2 hb) _ (hlet v) }
  have hleft (v : List ℕ) {y : ℝ} (hy : y ∈ Ioo 0 B₀) :
      mwordK (fun k y => (y + R k)⁻¹) 0 v y = G v y := by
    obtain ⟨a, L', e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hmem B₀).2 hB))
    have ha : B₀ ≤ a := hZ a ((hmem a).1 (by rw [e]; exact List.mem_cons_self))
    rw [show G v y = mwordGlues 0 L (v.map R) y from rfl, e, mwordGlues, mwordGlue,
      ite_eq_left_of_eq_true _ _ (eq_true (by linarith [hy.2] : y < a - 0))]
    refine mwordK_eq_mword (c := R) (fun k _ => ⟨fun h => h ▸ hR0, fun h => ?_⟩) (fun _ _ _ => rfl)
      y
    by_contra h0
    rcases hR k (Nat.pos_of_ne_zero h0) with h1 | h1
    · linarith
    · linarith [hZ _ h1]
  suffices key : ∀ N : ℕ, ∀ y > 0, y ∉ Z → (Z.filter (· < y)).card ≤ N → Mult (G · y) ∧
      ∀ n w, w.length ≤ n → P w → H w y = (fib T n w).value s Λ (G · y) from
    (key _ y hy hyZ le_rfl).2 n w hn hw
  intro N
  induction N with
  | zero =>
    intro y hy hyZ hN
    have hyB : y < B₀ := by
      by_contra h
      have : B₀ ∈ Z.filter (· < y) :=
        Finset.mem_filter.2 ⟨hB, lt_of_le_of_ne (not_lt.1 h) fun e => hyZ (e ▸ hB)⟩
      exact absurd (Finset.card_pos.2 ⟨_, this⟩) (by omega)
    have e := fun v => hleft v ⟨hy, hyB⟩
    refine ⟨?_, fun n w hn hw => (hl n w hn hw y ⟨hy, hyB⟩).trans (by simp only [e])⟩
    simpa only [e] using mwordK_mult h₀.good ⟨hy, hyB⟩
  | succ N ih =>
    intro y hy hyZ hN
    by_cases hN' : (Z.filter (· < y)).card ≤ N
    · exact ih y hy hyZ hN'
    have hne : (Z.filter (· < y)).Nonempty := Finset.card_pos.1 (by omega)
    set b := (Z.filter (· < y)).max' hne
    have hb := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hb0 : 0 < b := hB₀.trans_le (hZ b hb.1)
    set A := Z.filter (y < ·)
    set B := if h : A.Nonempty then A.min' h else y + 1
    have hyB : y < B := by
      simp only [B]; split_ifs with h
      · exact (Finset.mem_filter.1 (Finset.min'_mem A h)).2
      · linarith
    have hfree : ∀ r ∈ Z, r ∉ Ioo b B := fun r hr ⟨h1, h2⟩ => by
      rcases lt_trichotomy r y with h | rfl | h
      · exact absurd (Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, h⟩)) (not_le.2 h1)
      · exact hyZ hr
      · have hA : A.Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, h⟩⟩
        rw [show B = A.min' hA from dite_eq_left_of_eq_true (eq_true hA)] at h2
        exact absurd (Finset.min'_le A r (Finset.mem_filter.2 ⟨hr, h⟩)) (not_le.2 h2)
    have hbeh := behind b B hb.1 hfree
    have hev : ∀ᶠ y' in 𝓝[<] b, 0 < y' ∧ y' ∉ Z ∧ (Z.filter (· < y')).card ≤ N := by
      have h1 : ∀ᶠ y' in 𝓝 b, y' ∉ (Z.erase b : Set ℝ) :=
        (Z.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds hb0)] with y' h1 (h2 : y' < b) h3
      refine ⟨h3, fun h => h1 (Finset.mem_erase.2 ⟨h2.ne, h⟩), ?_⟩
      have : Z.filter (· < y') ⊂ Z.filter (· < y) := (Finset.ssubset_iff_of_subset fun r hr =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2.trans
          (h2.trans hb.2)⟩).2 ⟨b, Finset.mem_filter.2 hb, by simp [h2.le]⟩
      have := Finset.card_lt_card this
      omega
    have hG' : ∀ᶠ y' in 𝓝[<] b, Mult (G · y') := hev.mono fun y' h => (ih y' h.1 h.2.1 h.2.2).1
    have hyI : y ∈ Ioo b B := ⟨hb.2, hyB⟩
    exact ⟨⟨hbeh.nil y, (hbeh.mul_eq hG' · · y hyI)⟩, fun n w hn hw => hbeh.fib_eq_of h₀ hB₀ hT
      hG' (H := H) (P := P) hP (fun y h => h1 y (hb0.trans h.1)) (fun w hw => hm w hw b hb.1)
      (fun w hw y h => hd w hw y (hb0.trans h.1) fun e => hfree y e h) n
      (fun m _ w hw' hPw => hev.mono fun y' h => (ih y' h.1 h.2.1 h.2.2).2 m w hw' hPw)
      w hn hw y hyI⟩

/-! ### Principal values at the other roots -/

theorem MwordMatch.sub {b : ℝ} {f g : ℝ → ℝ} (hf : MwordMatch b f) (hg : MwordMatch b g) :
    MwordMatch b fun y => f y - g y := by
  simpa [sub_eq_add_neg] using hf.add ((mwordMatch_const b (-1)).mul hg)

theorem mwordMatch_diff {b : ℝ} {f : ℝ → ℝ} (h : DifferentiableAt ℝ f b) : MwordMatch b f := by
  have key (σ : ℝ) : MwordReg (𝓝[>] 0) (fun ε => f (b + σ * ε)) (f b) := by
    simpa [Function.comp_def] using mwordReg_of_hasDerivAt (DifferentiableAt.comp (g := f)
      (f := fun ε : ℝ => b + σ * ε) 0 (by simpa using h) (by fun_prop)).hasDerivAt
  exact ⟨_, by simpa using key 1, by simpa [← sub_eq_add_neg] using key (-1)⟩

theorem mwordInf_match_of {ι : Type*} [DecidableEq ι] {o : ι} {e : ι → ℝ → ℝ} {w : List ι} {b : ℝ}
    (h0 : ∀ y, e o y = 0) (h : ∀ i ∈ w, i ≠ o → 0 < e i b ∧ DifferentiableAt ℝ (e i) b) :
    MwordMatch b fun y => mwordInf (w.map (e · y)) := by
  have key (σ : ℝ) := mwordInf_reg (o := o) (e := fun i ε => e i (b + σ * ε)) (k := (e · b))
    (w := w) (fun _ => h0 _) (h0 b) (fun i hi h1 => (h i hi h1).1) fun i hi h1 =>
      mword_rate (F := fun ε => e i (b + σ * ε)) (DifferentiableAt.comp (0 : ℝ)
        (by simpa using (h i hi h1).2) (by fun_prop)) (by simp) fun _ _ => rfl
  exact ⟨_, by simpa using key 1, by simpa [← sub_eq_add_neg] using key (-1)⟩

/-- **Principal values match at every point behind the pole**, also where two letters of the word
coincide and the derivative rule fails. -/
theorem pvWords_match_of {c : ℕ → ℝ → ℝ} {d : ℕ} {S w : List ℕ} {b : ℝ} (h0 : ∀ y, c 0 y = 0)
    (ha : c d b < 0) (hd : DifferentiableAt ℝ (c d) b) (hdS : d ∉ S)
    (hS : ∀ i ∈ S, i ≠ 0 → 0 < c i b) (hSd : ∀ i ∈ S, DifferentiableAt ℝ (c i) b)
    (hw : PvShape d S w) : MwordMatch b (pvWords c d w) := by
  rcases hw with hw | ⟨v, rfl, hl, hv⟩
  · exact (mwordInf_match_of h0 fun i hi h1 => ⟨hS i (hw i hi) h1, hSd i (hw i hi)⟩).congr
      (.of_forall fun y => (pvWords_of_mem hdS hw y).symm)
  have ha' : ∀ᶠ y in 𝓝 b, 0 < -c d y := hd.neg.continuousAt.eventually_const_lt (neg_pos.2 ha)
  have hn (i) (hi : i ∈ S) : ∀ᶠ y in 𝓝 b, 0 ≤ c i y ∧ (i ≠ 0 → c i y ≠ 0) := by
    by_cases e : i = 0
    · simp [e, h0]
    · filter_upwards [(hSd i hi).continuousAt.eventually_const_lt (hS i hi e)] with y hy
      exact ⟨hy.le, fun _ => hy.ne'⟩
  have hp (i) (hi : i ∈ S) : 0 < -c d b + c i b := by linarith [(hn i hi).self_of_nhds.1]
  have L : MwordMatch b fun y => log (-c d y) := mwordMatch_diff (hd.neg.log (by simpa using ha.ne))
  have Sh (w : List (Option ℕ)) (hw : ∀ i, some i ∈ w → i ∈ S) :=
    mwordInf_match_of (o := none) (e := pvShift c fun y => -c d y) (w := w) (b := b) (fun _ => rfl)
      (by rintro (_ | i) hi h1
          exacts [absurd rfl h1, ⟨by simpa [pvShift, add_comm] using hp i (hw i hi),
            (hSd i (hw i hi)).add hd.neg⟩])
  have Be (w : List (Option ℕ)) (hw : ∀ i, some i ∈ w → i ∈ S) :=
    mwordInf_match_of (o := some 0) (e := pvBelow c fun y => -c d y) (w := w) (b := b)
      (fun y => by simp [pvBelow, h0])
      (by rintro (_ | i) hi h1
          exacts [⟨one_pos, differentiableAt_const _⟩, ⟨div_pos (hS i (hw i hi) (by simpa using h1))
            (hp i (hw i hi)), (hSd i (hw i hi)).div (hd.neg.add (hSd i (hw i hi)))
              (hp i (hw i hi)).ne'⟩])
  have Ta (i) (hi : i ∈ S) : MwordMatch b fun y => pvTau (-c d y) (c i y) := by
    by_cases e : i = 0
    · simpa [e, h0, pvTau] using L
    · exact (mwordMatch_const b 0).congr ((hn i hi).mono fun y hy => by simp [pvTau, hy.2 e])
  have e (v : List ℕ) : ∀ᶠ y in 𝓝 b, pvWords c d (d :: v) y = mwordInfPV (- -c d y)
      (v.map (c · y)) - π ^ 2 / 2 * pvCorr (-c d y) (v.map (c · y)) :=
    ha'.mono fun y hy => by simp [pvWords, neg_pos.1 hy]
  match v, hl, hv with
  | [], _, _ =>
    refine ((mwordMatch_const b (-1)).mul L).congr ?_
    filter_upwards [e [], ha'] with y h1 h2
    rw [h1, List.map_nil, mwordInfPV_neg_nil h2]; simp [pvCorr]
  | [i], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    refine ((((Sh [none, some i] (by simpa)).sub (Be [none, some i] (by simpa))).sub (L.mul
      ((Be [some i] (by simpa)).add (Ta i hi)))).sub (mwordMatch_const b (π ^ 2 / 2))).congr ?_
    filter_upwards [e [i], ha', hn i hi] with y h1 h2 h3
    rw [h1, show [i].map (c · y) = [c i y] from rfl, mwordInfPV_neg_one h2 h3.1]
    simp [pvCorr, pvShift, pvBelow]
  | [i, j], _, hv =>
    have hi : i ∈ S := hv i (by simp)
    have hj : j ∈ S := hv j (by simp)
    have B1 := Be [some j] (by simpa)
    have B2 := Be [none, some i] (by simpa)
    refine (((((Sh [none, some i, some j] (by simp [hi, hj])).add ((Sh [none, some i]
      (by simpa)).mul (B1.add (Ta j hj)))).add (((Be [none, none, some j] (by simpa)).add
      (Be [none, some i, none] (by simpa))).sub (Be [none, some i, some j] (by simp [hi, hj])))).sub
      (B2.mul (Ta j hj))).sub (L.mul (((((Be [some i, some j] (by simp [hi, hj])).sub
      (Be [none, some j] (by simpa))).sub (Be [some i, none] (by simpa))).add ((Be [some i]
      (by simpa)).mul (Ta j hj))).add (((Ta i hi).mul (Ta j hj)).mul (mwordMatch_const b (1 / 2)))))
      |>.sub ((mwordMatch_const b (π ^ 2 / 2)).mul ((mwordMatch_diff ((hd.neg.add (hSd i hi)).log
        (hp i hi).ne')).add (mwordInf_match_of (w := [j]) h0 (by simpa using fun h => ⟨hS j hj h,
          hSd j hj⟩))))).congr ?_
    filter_upwards [e [i, j], ha', hn i hi, hn j hj] with y h1 h2 h3 h4
    rw [h1, show [i, j].map (c · y) = [c i y, c j y] from rfl, mwordInfPV_neg_two h2 h3.1 h4.1]
    simp only [pvCorr, List.map_cons, List.map_nil, pvShift, pvBelow, Pi.add_apply, Pi.neg_apply]
    ring

end QED.Polylog
