/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopCheck

/-!
# Group IV(c): a trace in several runs

The words of the closed loop are divided into parts, by a number `c r` for the code `r` of a word.
Each part has its own run, so a run needs less memory. A run starts from the lists of the parts
before it and ends with the lists of these parts and its own.

* `partCol`: the words of one part;
* `readVal`: the packed value of lists;
* `Upto`: the lists contain the parts before the part `i`;
* `partCheck`, `Upto.succ`: **the check of a run adds one part**;
* `placePass_of_upto`: **lists with all parts are those of the trace `k`**, for every real
  dimension.
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceKernel (Vec Col Pol Steps Read Tabs)

namespace QED.FourLoop.LoopC

/-! ### The parts of the start -/

/-- The words `r` of a start with `c r = i`. -/
noncomputable def partCol (c : ℕ → ℕ) (i : ℕ) (a : Col) : Col :=
  Col.rec (motive := fun _ => Col) .nil (fun r x _ ih =>
    Bool.rec (motive := fun _ => Col) ih (.cons r x ih) (Nat.beq (c r) i)) a

theorem colRel_part {A : Type*} [CommRing A] {R : ℕ → A → Prop} (c : ℕ → ℕ) (i : ℕ) {a : Col}
    {X : Cols (AddMonoidAlgebra A ℕ)} (h : ColRel R a X) :
    ColRel R (partCol c i a) (X.filter fun r => c r = i) := by
  induction h with
  | nil => rw [Finsupp.filter_zero]; exact .nil
  | @cons r a t S X hr ha _ ih =>
    have e : partCol c i (.cons r a t) = Bool.rec (motive := fun _ => Col) (partCol c i t)
      (.cons r a (partCol c i t)) (Nat.beq (c r) i) := rfl
    rw [e, Finsupp.filter_add]
    by_cases hc : c r = i
    · rw [show Nat.beq (c r) i = true from hc ▸ Nat.beq_refl _,
        Finsupp.filter_single_of_pos (fun r => c r = i) hc]
      exact .cons hr ha ih
    · rw [show Nat.beq (c r) i = false from beq_false hc,
        Finsupp.filter_single_of_neg (fun r => c r = i) hc, zero_add]
      exact ih

/-- The start with the words of one part. -/
theorem filter_startL {C : Type*} [CommRing C] (c : ℕ → ℕ) (i : ℕ) (a : CoefWord → C) :
    ((startL a).s3.filter fun r => c r = i) =
      (startL fun w => if c (codeP w.1) = i then a w else 0).s3 := by
  have h : ∀ l : List CoefWord,
      ((l.map fun w => .single (codeP w.1) (.single 0 (4 * a w))).sum : Cols C).filter
        (fun r => c r = i) = (l.map fun w => .single (codeP w.1)
          (.single 0 (4 * if c (codeP w.1) = i then a w else 0))).sum := by
    intro l
    change Finsupp.filterAddHom _ _ = _
    rw [map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    change Finsupp.filter _ (Finsupp.single _ _) = _
    by_cases hc : c (codeP w.1) = i
    · rw [Finsupp.filter_single_of_pos (fun r => c r = i) hc, ite_eq_left hc]
    · rw [Finsupp.filter_single_of_neg (fun r => c r = i) hc, ite_eq_right hc, mul_zero,
        Finsupp.single_zero, Finsupp.single_zero]
  rw [startL, startL]
  exact h _

/-- **The polynomial of a trace is additive** in the coefficients of the words. -/
theorem placePoly_add (k : Fin 8) (a b : CoefWord → PolyZ) :
    placePoly k (fun w => a w + b w) = placePoly k a + placePoly k b := by
  rw [placePoly_eq, placePoly_eq, placePoly_eq, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun w _ => add_mul _ _ _)

/-! ### The runs -/

/-- **The packed value of lists**, times `u`, with fields of `48` bits. -/
noncomputable def readVal {M : ℕ} (u : ZMod M) (r : Read) (t : Tabs) :
    AddMonoidAlgebra (ZMod M) ℕ :=
  (((tabs t).flatMap entries).map fun e => AddMonoidAlgebra.single (r.key e.1)
    (u * 2 ^ r.pos e.1 * (((poly e.2).eval ((2 ^ 48 : ℕ) : ℤ) : ℤ) : ZMod M))).sum

/-- The coefficients of the words in the parts before the part `i`. -/
noncomputable def before (c : ℕ → ℕ) (i : ℕ) (w : CoefWord) : PolyZ :=
  if c (codeP w.1) < i then startP w.1 else 0

/-- **The lists `t` contain the parts before the part `i`** of the trace `k`. -/
def Upto (k : Fin 8) (N e : ℕ) (c : ℕ → ℕ) (i : ℕ) (r : Read) (t : Tabs) : Prop :=
  AddMonoidAlgebra.single 0 ((3 : ZMod (2 ^ N - 1)) ^ e) * placePack N (placePoly k (before c i)) =
    readVal (3 ^ e) r t

theorem Upto.zero (k : Fin 8) (N e : ℕ) (c : ℕ → ℕ) (r : Read) : Upto k N e c 0 r .nil := by
  have h : placePoly k (before c 0) = 0 := by
    rw [placePoly_eq]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    rw [before, ite_eq_right (Nat.not_lt_zero _), zero_mul]
  rw [Upto, h, map_zero, mul_zero]
  rfl

/-- **The check of one run**, modulo `2 ^ N - 1`: the lists `t₀`, read by `r₀`, and the part `i` of
the words give the lists `t`. At most `2 ^ n₀` and `2 ^ n` lists are added. -/
noncomputable def partCheck (N e n : ℕ) (r : Read) (l : Steps) (basis : ℕ → Vec) (k1 k3 pv : Vec)
    (lineV : ℕ → Vec) (start : Col) (c : ℕ → ℕ) (i n₀ : ℕ) (r₀ : Read) (t₀ t : Tabs) : Bool :=
  TraceKernel.force (Nat.sub (Nat.pow (nat_lit 2) N) (nat_lit 1)) fun M =>
  TraceKernel.force (Nat.mod (Nat.pow (nat_lit 3) e) M) fun u =>
  TraceKernel.forceC (partCol c i (scaleCol M u start)) fun S =>
  TraceKernel.checkRun M (nat_lit 281474976710656) u r n (fun f =>
    TraceKernel.run (TraceKernel.adM M) (TraceKernel.scM M) (TraceKernel.dmM M (nat_lit 48)) basis
      k1 k3 pv (nat_lit 0) (nat_lit 0) lineV (fun _ _ => .nil) (fun _ => nat_lit 0)
      (fun _ => nat_lit 0) l (.mk .nil .nil .nil S) fun p =>
        TraceKernel.sumTabs (TraceKernel.readTab M (nat_lit 281474976710656) u r₀)
          (TraceKernel.adM M) n₀ t₀ fun q l => Bool.rec (motive := fun _ => Bool) false
            (TraceKernel.forceP (TraceKernel.merge (TraceKernel.adM M) q p) f) l.none) t

/-- The sum of lists in the program. -/
theorem readVal_of_sum {M u n : ℕ} (hM : 0 < M) {r : Read} {t : Tabs} {f : Pol → Bool}
    (h : TraceKernel.sumTabs (TraceKernel.readTab M (2 ^ 48) u r) (TraceKernel.adM M) n t
      (fun p l => Bool.rec (motive := fun _ => Bool) false (f p) l.none) = true) :
    ∃ p, f p = true ∧ PolRel (RepMod M) p (readVal (u : ZMod M) r t) := by
  have hv : ∀ k c, ((((c <<< r.pos k) % M) * u : ℕ) : ZMod M) =
      (u : ZMod M) * 2 ^ r.pos k * c := fun k c => by
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  obtain ⟨p, h2, h3⟩ := sumTabs_rel hM (f := f)
    (W := fun t => value (2 ^ 48) r.key (fun k => (u : ZMod M) * 2 ^ r.pos k) (entries t))
    (fun t => evalTab_rel hM hv t) h
  rw [value_flatMap] at h3
  exact ⟨p, h2, h3⟩

/-- **The run of a start with the coefficients `a`** computes the packed polynomial. -/
theorem run_place {k : Fin 8} {N : ℕ} (hM : 0 < 2 ^ N - 1) {basis : ℕ → Vec} {k1 k3 pv : Vec}
    {lineV : ℕ → Vec} (h1 : argsOkP (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) k basis k1 k3 pv
      lineV = true) {u : ZMod (2 ^ N - 1)} {S : Col} {a : CoefWord → PolyZ}
    (hq : QuadRel (RepMod (2 ^ N - 1)) (.mk .nil .nil .nil S)
      (startL fun v => .single 0 u * placePack N (a v))) {f : Pol → Bool}
    (hf : TraceKernel.run (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
      (TraceKernel.dmM (2 ^ N - 1) 48) basis k1 k3 pv 0 0 lineV (fun _ _ => .nil) (fun _ => 0)
      (fun _ => 0) (stepsP k) (.mk .nil .nil .nil S) f = true) :
    ∃ p, PolRel (RepMod (2 ^ N - 1)) p (.single 0 u * placePack N (placePoly k a)) ∧
      f p = true := by
  obtain ⟨p, Q, h2, h3, h4⟩ := runC_rel (arith_mod hM 48) (hasTwo_mod _)
    (shareRel_place h1 (dim := (2 : ZMod (2 ^ N - 1)) ^ 48)) (ok_stepsP k) hq hf
  have h5 : _ = Q := s3_val h4
  refine ⟨p, ?_, h3⟩
  rw [← single_mul_placePoly N k a u (fun _ => .single 0 2) fun _ _ => 0]
  exact h5 ▸ h2

/-- **The check of a run adds one part to the lists.** -/
theorem Upto.succ {k : Fin 8} {N e n n₀ i : ℕ} {r r₀ : Read} {l : Steps} {basis : ℕ → Vec}
    {k1 k3 pv : Vec} {lineV : ℕ → Vec} {start : Col} {c : ℕ → ℕ} {t₀ t : Tabs}
    (h0 : Upto k N e c i r₀ t₀) (hN : 4608 < N) (hl : l = stepsP k)
    (h1 : argsOkP (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) k basis k1 k3 pv lineV = true)
    (h2 : startOkP (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) start = true)
    (h : partCheck N e n r l basis k1 k3 pv lineV start c i n₀ r₀ t₀ t = true) :
    Upto k N e c (i + 1) r t := by
  subst hl
  have hM : 0 < 2 ^ N - 1 := by
    have := Nat.one_lt_two_pow (n := N) (by omega)
    omega
  rw [partCheck, force_eq, force_eq, forceC_eq] at h
  set u : ℕ := Nat.mod (Nat.pow 3 e) (Nat.sub (Nat.pow 2 N) 1) with hu
  have hu' : (u : ZMod (2 ^ N - 1)) = 3 ^ e := by
    rw [hu]
    change ((3 ^ e % (2 ^ N - 1) : ℕ) : ZMod (2 ^ N - 1)) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  let a (v : CoefWord) : PolyZ := if c (codeP v.1) = i then startP v.1 else 0
  have hq : QuadRel (RepMod (2 ^ N - 1)) (.mk .nil .nil .nil
      (partCol c i (scaleCol (2 ^ N - 1) u start)))
      (startL fun v => .single 0 (u : ZMod (2 ^ N - 1)) * placePack N (a v)) := by
    obtain ⟨_, _, _, S, e1, -, -, -, h3⟩ := quadRel_place hM u h2
    injection e1 with _ _ _ e1
    subst e1
    refine ⟨_, _, _, _, rfl, .nil, .nil, .nil, ?_⟩
    have h4 := colRel_part c i h3
    rw [filter_startL] at h4
    have e2 : (fun v : CoefWord => .single 0 (u : ZMod (2 ^ N - 1)) * placePack N (a v)) =
        fun v => if c (codeP v.1) = i then .single 0 (u : ZMod (2 ^ N - 1)) *
          packHom (2 ^ N - 1) placeKey placeWidth (startP v.1) else 0 := by
      funext v
      simp only [a]
      split_ifs
      · rfl
      · rw [map_zero, mul_zero]
    rw [e2]
    exact h4
  have h5 := checkRun_eq (P₀ := readVal (u : ZMod (2 ^ N - 1)) r₀ t₀ +
      .single 0 (u : ZMod (2 ^ N - 1)) * placePack N (placePoly k a)) hM (fun f hf => by
    obtain ⟨p, h6, h7⟩ := run_place hM h1 hq hf
    obtain ⟨q, h8, h9⟩ := readVal_of_sum hM h7
    rw [forceP_eq] at h8
    exact ⟨_, merge_rel (arith_mod hM 48) h9 h6, h8⟩) h
  have h6 : before c (i + 1) = fun v => before c i v + a v := by
    funext v
    simp only [before, a]
    split_ifs <;> first | omega | simp
  rw [Upto] at h0 ⊢
  rw [h6, placePoly_add, map_add, mul_add, h0, ← hu']
  exact h5

/-- **Lists with all parts are those of the trace `k`**, for every real dimension. -/
theorem placePass_of_upto {k : Fin 8} {N e m lo up b : ℕ} {r : Read} {c : ℕ → ℕ} {t : Tabs}
    (h : Upto k N e c m r t) (hN : 4608 < N) (ho : Odd N) (hr : r = placeReader k)
    (hc : ∀ w ∈ loopWords, c (codeP w.1) < m)
    (hlo : 3 ≤ lo / 16 ^ 8 % 16 ∧ 5 ≤ lo / 16 ^ 10 % 16)
    (hup : ∀ h : Fin 14, up / 16 ^ h.val % 16 ≤ placeC k h) (hb : b ≤ 2 ^ 47)
    (h3 : TraceKernel.checkFits r lo up 3 b t = true) : PlacePass k (tabs t) := by
  subst hr
  have hfit : PlaceFits k ((tabs t).flatMap entries) := by
    obtain ⟨h5, h6⟩ := fits h3
    exact placeFits_of_entries hlo hup hb h5 h6
  refine ⟨fun d => ?_, fun s hs a ha h => ?_⟩
  · have hu : ((3 ^ e : ℕ) : ZMod (2 ^ N - 1)) = 3 ^ e := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have h8 := isPlace_of_run hN ho (placePoly_mul k (c := before c m) fun v hv => by
      rw [before, ite_eq_left (hc v hv)]
      exact startP_mul _ hv) hfit hu (by rw [hu]; exact h) d
    have h9 : ((tabs t).map labels).sum = oneEntries ((tabs t).flatMap entries) :=
      sumLabels_eq t
    rwa [h9]
  · have h10 : ∀ k h, placeC k h ≤ placeTop k h + 6 := by decide +kernel
    exact (hfit.digit a (List.mem_flatMap.2 ⟨s, hs, ha⟩) h).trans (h10 k h)

end QED.FourLoop.LoopC

end
