/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordListSound
public import QED.FourLoop.SetOneD.Num.WordValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The checks with numbers for the monomials are correct

`numEq`, `zeroEq` and `slopeEq`: if the checks `numP`, `zeroP` and `slopeP` of `WordPack` succeed,
then the identities between values hold that `WordData.expands_of_eq` needs. `sizeOK` bounds the
numbers of variables of the monomials, so that a monomial can be recovered from its number.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR (Data)
open QED.FourLoop.QuenchedLoop.Electron
open QED.ThreeLoopE.ThmR.Fast (ns is ns_eq is_eq)

namespace QED.FourLoop.QuenchedLoop.Num.WordData

open Sparse Cod

noncomputable section

/-! ### The value of a monomial from its number -/

/-- The value of the monomial with a given number at the point `x`. -/
def mon (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  open Classical in
  if h : ∃ l : List ℕ, l.length < 65536 ∧ cod l = k then (h.choose.map x).prod else 0

theorem mon_cod (x : ℕ → ℝ) {l : List ℕ} (h : l.length < 65536) :
    mon x (cod l) = (l.map x).prod := by
  have h1 : ∃ l' : List ℕ, l'.length < 65536 ∧ cod l' = cod l := ⟨l, h, rfl⟩
  rw [mon, dite_eq_left h1]
  exact ((cod_inj h1.choose_spec.1 h h1.choose_spec.2).map x).prod_eq

theorem V_mon {p : Sparse} (h : Len 65535 p) (x : ℕ → ℝ) : V (mon x) (enc p) = val x p := by
  rw [V_enc, val_lin]
  exact lin_congr fun m hm => mon_cod x (Nat.lt_succ_of_le (h m hm))

variable {W : WordData} {S : Data}

/-! ### The bounds -/

variable (W S) in
/-- Bounds for the numbers of variables, and the variables of `envR`. -/
def sizeOK : Bool :=
  (W.H.all fun t => t.2.all fun m => decide (m.2.length ≤ 1000)) &&
    ((W.H₀ ++ W.H₁).all fun t => decide ((raise t.1).length ≤ 1000) &&
      t.2.2.all fun m => decide (m.2.length ≤ 1000)) &&
    ((S.tm 0).num.all fun m => decide (m.1.length ≤ 1000) &&
      decide ((m.2.map Prod.snd).sum ≤ 1000)) &&
    (W.atom.all fun a => a.all fun m => decide (m.2.length ≤ 1)) &&
    [6, 7, 8, 11].all fun i => (W.envR i).all fun m => decide (m.2.length ≤ 3) &&
      m.2.all fun j => !([6, 7, 8, 11].contains j)

theorem labelPoly_len (h : W.shapeOK = true) (hZ : W.sizeOK S = true) {t : List ℕ × Sparse}
    (ht : t ∈ W.H) : Len 1012 (W.labelPoly t) := by
  simp only [sizeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hZ
  have h1 : Len 1000 t.2 := fun m hm => hZ.1.1.1.1 t ht m hm
  have h2 := (shape_H h ht).2.1
  exact ((h1.scale _ []).mul (wick_len (loops_le h) _)).mono (by
    simp only [List.length_nil]
    omega)

theorem total_len (h : W.shapeOK = true) (hZ : W.sizeOK S = true) :
    Len 1012 (total W.H W.labelPoly) := Len.total fun _ ht => labelPoly_len h hZ ht

theorem slope_len {n : ℕ} {p : Sparse} (h : Len n p) : Len (n + 1) (slope p) := by
  refine Len.append ((h.diffS (n' := 0) fun i => ?_).mono (by omega))
    ((h.scale _ [11]).mono (by simp only [List.length_cons, List.length_nil]; omega))
  split
  · exact fun m hm => by rw [List.mem_singleton.1 hm]; exact Nat.zero_le _
  · exact .nil

/-! ### The sum of the labels -/

/-- The value of `slope`. -/
theorem V_slope {p : Sparse} (h : Len 65535 p) (w : ℕ → ℝ) : V w (enc (slope p)) =
    V (fun k => diffV [(hi 9, pw 9, [(1, 0)])] k w - w (k + pw 11)) (enc p) := by
  have e : (fun k => diffV [(hi 9, pw 9, [(1, 0)])] k w - w (k + pw 11)) = fun k =>
      diffV [(hi 9, pw 9, [(1, 0)])] k w + (-1) * w (k + pw 11) := by
    funext k
    ring
  rw [e, V_add, V_mul, slope, enc_append, V_append, V_enc_scale,
    V_diffS (I := [9]) (by decide) h fun m _ i _ hi => ite_eq_right fun h => hi (by simp [h])]
  congr 1
  push_cast
  congr 2
  funext k
  rw [add_comm k]
  rfl

theorem labelsT_eq (h : W.shapeOK = true) : ∀ (l : List (List ℕ × Sparse)) (t : Sparse.Tree),
    (∀ a ∈ l, a ∈ W.H) →
    Adds (W.labelsT (prods.map fun p => stepG W.loop.loops p.1 p.2) l t) t fun w =>
      V w (enc (total l W.labelPoly))
  | [], t, _ => (Adds.refl t).congr fun w => rfl
  | a :: l, t, hl => by
    have h1 := (shape_H h (hl a List.mem_cons_self)).2.1
    refine (Gives.wick (loops_le h) (l := W.loop.pairs a.1) (by omega)).adds fun q hq => ?_
    refine ((bindT_eq (mulS_op q) _ t).comp fun t => labelsT_eq h l t fun a ha =>
      hl a (List.mem_cons_of_mem _ ha)).congr fun w => ?_
    have e : total (a :: l) W.labelPoly = W.labelPoly a ++ total l W.labelPoly := rfl
    rw [e, enc_append, V_append, labelPoly, V_enc_mul]
    simp only [hq]

theorem sumP_eq (h : W.shapeOK = true) :
    Gives W.sumP fun w => V w (enc (total W.H W.labelPoly)) := by
  have e : W.sumP = fun f => W.labelsT (prods.map fun p => stepG W.loop.loops p.1 p.2) W.H .leaf
      fun t => flat t [] f := by
    funext f
    rw [sumP, evT_eq]
  rw [e]
  exact (labelsT_eq h W.H .leaf fun _ h => h).flat

/-! ### The terms at rest -/

theorem restRow_eq {a : List ℕ} {q : Cod}
    (hq : ∀ w, V w q = V w (enc (atZero (wick W.rest.loops (W.rest.pairs a))))) :
    ∀ (l : List (List ℕ × Sparse)) (t : Sparse.Tree),
    Adds (restRow (-(2 ^ (4 - (W.rest.pairs a).length))) q l t) t fun w =>
      -(l.map fun r => V w (enc (W.restMon (r.1, a, r.2)))).sum
  | [], t => (Adds.refl t).congr fun w => by simp
  | r :: l, t => by
    have e : restRow (-(2 ^ (4 - (W.rest.pairs a).length))) q (r :: l) t = fun f =>
        bindT (fun c j => addQ c (cod (raise r.1) + j) q)
          (enc (scale (-(2 ^ (4 - (W.rest.pairs a).length))) [] r.2)) t fun t =>
            restRow (-(2 ^ (4 - (W.rest.pairs a).length))) q l t f := by
      funext f
      rw [restRow, ns_eq]
      rfl
    rw [e]
    have h1 : IsOp (fun c j => addQ c (cod (raise r.1) + j) q) fun j w =>
      V (fun i => w (cod (raise r.1) + j + i)) q := fun c j t => addQ_eq c _ q t
    refine ((bindT_eq h1 _ t).comp fun t => restRow_eq hq l t).congr fun w => ?_
    rw [V_enc_scale, List.map_cons, List.sum_cons, restMon, V_enc_mul, V_enc_scale]
    simp only [hq, cod, Nat.zero_add]
    push_cast
    ring

theorem restT_eq (hL : W.rest.loops ≤ 3) : ∀ (G : List (List ℕ × List (List ℕ × Sparse)))
    (t : Sparse.Tree), (∀ g ∈ G, (W.rest.pairs g.1).length ≤ 1000) →
    Adds (W.restT (prods.map fun p => stepR W.rest.loops p.1 p.2) G t) t fun w =>
      -((ungroup G).map fun r => V w (enc (W.restMon r))).sum
  | [], t, _ => (Adds.refl t).congr fun w => by simp [ungroup]
  | g :: G, t, hG => by
    refine (Gives.wickR hL (hG g List.mem_cons_self)).adds fun q hq => ?_
    have e : (fun f => is (-(2 ^ (4 - (W.rest.pairs g.1).length))) fun e =>
        restRow e q g.2 t fun t =>
          W.restT (prods.map fun p => stepR W.rest.loops p.1 p.2) G t f) = fun f =>
        restRow (-(2 ^ (4 - (W.rest.pairs g.1).length))) q g.2 t fun t =>
          W.restT (prods.map fun p => stepR W.rest.loops p.1 p.2) G t f := by
      funext f
      rw [is_eq]
    rw [e]
    refine ((restRow_eq hq g.2 t).comp fun t => restT_eq hL G t fun g hg =>
      hG g (List.mem_cons_of_mem _ hg)).congr fun w => ?_
    have e1 : ungroup (g :: G) = (g.2.map fun t => (t.1, g.1, t.2)) ++ ungroup G := rfl
    rw [e1, List.map_append, List.sum_append, List.map_map, neg_add]
    rfl

theorem restMon_len (hL : W.rest.loops ≤ 3) {t : List ℕ × List ℕ × Sparse}
    (h1 : (raise t.1).length ≤ 1000) (h2 : ∀ m ∈ t.2.2, m.2.length ≤ 1000)
    (h3 : (W.rest.pairs t.2.1).length ≤ 4) : Len 65535 (W.restMon t) :=
  ((Len.scale (n := 1000) h2 _ (raise t.1)).mul (wick_len hL _).atZero).mono (by omega)

/-- The two bounds of a term at rest. -/
theorem size_rest (hZ : W.sizeOK S = true) {t : List ℕ × List ℕ × Sparse}
    (ht : t ∈ W.H₀ ∨ t ∈ W.H₁) :
    (raise t.1).length ≤ 1000 ∧ ∀ m ∈ t.2.2, m.2.length ≤ 1000 := by
  simp only [sizeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hZ
  exact hZ.1.1.1.2 t (List.mem_append.2 ht)

theorem rest_loops (h : W.shapeOK = true) (hR : W.restOK = true) : W.rest.loops ≤ 3 := by
  have := (rest_split hR).1
  simp only [linesOK, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [this.1.1]
  exact loops_le h

theorem term_pairs {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) :
    (W.rest.pairs t.2.1).length ≤ 4 := by
  simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.1.1.1.2

theorem group_pairs {G : List (List ℕ × List (List ℕ × Sparse))}
    (hG : (G.all fun g => !g.2.isEmpty) = true) (h : ∀ t ∈ ungroup G, W.termOK t = true) :
    ∀ g ∈ G, (W.rest.pairs g.1).length ≤ 1000 := fun g hg => by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil g.2 fun h => by
    have := List.all_eq_true.1 hG g hg
    simp [h] at this
  have := term_pairs (h (r.1, g.1, r.2) (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨r, hr, rfl⟩⟩))
  exact this.trans (by norm_num)

/-! ### The value at rest -/

/-- **The value at rest.** -/
theorem zeroEq (h : W.shapeOK = true) (hR : W.restOK = true) (hZ : W.sizeOK S = true)
    {G : List (List ℕ × List (List ℕ × Sparse))} (hG : W.H₀ = ungroup G)
    (hG' : (G.all fun g => !g.2.isEmpty) = true)
    (h0 : W.zeroP G = true) : W.ZeroEq := by
  intro e
  obtain ⟨-, hR1, -⟩ := rest_split hR
  have hL := rest_loops h hR
  obtain ⟨p, a1, a2⟩ := sumP_eq h
  rw [zeroP, a1] at h0
  simp only [evT_eq] at h0
  have h2 := ((bindT_eq (zeroS_op [(1, 0)]) p .leaf).comp fun t =>
    restT_eq hL G t (group_pairs hG' (hG ▸ hR1))).zero h0 (mon e)
  have hP := (total_len h hZ).mono (n' := 65535) (by norm_num)
  have e1 : V (fun k => if dig k 9 = 0 then V (fun j => mon e (k + j)) [(1, 0)] else 0) p =
      val e (atZero (total W.H W.labelPoly)) := by
    rw [a2, ← V_mon hP.atZero, V_atZero hP]
    simp
  have e2 : ∀ l : List (List ℕ × Sparse), val e (atZero (total l W.labelPoly)) =
      (l.map fun t => val e (atZero (W.labelPoly t))).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      have e1 : total (t :: l) W.labelPoly = W.labelPoly t ++ total l W.labelPoly := rfl
      rw [e1, atZero_append, val_append, ih, List.map_cons, List.sum_cons]
  rw [e1, e2, ← hG] at h2
  have e3 : (W.H₀.map fun r => V (mon e) (enc (W.restMon r))) =
      W.H₀.map fun r => val e (W.restMon r) := List.map_congr_left fun r hr =>
    V_mon (restMon_len hL (size_rest hZ (.inl hr)).1 (size_rest hZ (.inl hr)).2
      (term_pairs (hR1 r hr))) e
  rw [e3] at h2
  linarith

/-! ### The numerator -/

theorem V_mul_assoc (p q r : Sparse) (w : ℕ → ℝ) :
    V w (enc (mul (mul p q) r)) = V w (enc (mul p (mul q r))) := by
  simp only [V_enc, lin_mul, List.append_assoc]

theorem V_mul_comm (p q : Sparse) (w : ℕ → ℝ) : V w (enc (mul p q)) = V w (enc (mul q p)) := by
  rw [V_enc_mul, V_enc_mul']

theorem powC_eq {A : Sparse} {q : Cod} (hq : ∀ w, V w q = V w (enc A)) : ∀ (n : ℕ) (r : Sparse)
    (p : Cod), (∀ w, V w p = V w (enc r)) → Gives (powC q n p) fun w =>
      V w (enc (mul (substMon (fun _ => A) (List.replicate n 0)) r))
  | 0, r, p, hp => ⟨p, fun _ => rfl, fun w => by
      dsimp only
      rw [hp, List.replicate_zero, substMon, V_enc_mul]
      simp [enc, cod]⟩
  | n + 1, r, p, hp => by
    refine ((bindF_eq (mulS_op q) p).comp fun p' hp' =>
      powC_eq hq n (mul A r) p' fun w => ?_).congr fun w => ?_
    · rw [hp', hp, V_enc_mul']
      simp only [hq]
    · rw [List.replicate_succ, substMon, ← V_mul_assoc, V_enc_mul, V_enc_mul]
      rw [V_enc_mul, V_enc_mul']

/-- The product of the powers of the atoms of a monomial. -/
def atomsX (W : WordData) (l : List (ℕ × ℕ)) : Sparse :=
  l.foldr (fun p r => mul (W.atomPow p) r) [(1, [])]

theorem prod_nines (n : ℕ) (r : Sparse) (w : ℕ → ℝ) :
    V w (enc (mul (substMon (fun _ => [(1, [9])]) (List.replicate n 0)) r)) =
      V w (enc (mul [(1, List.replicate n 9)] r)) := by
  have e : ∀ n, substMon (fun _ => [(1, [9])]) (List.replicate n 0) =
      [((1 : ℤ), List.replicate n 9)] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, substMon, ih]; rfl
  rw [e]

theorem atomsC_eq (W : WordData) : ∀ l : List (ℕ × ℕ),
    Gives (W.atomsC l) fun w => V w (enc (W.atomsX l))
  | [] => ⟨[(1, 0)], fun _ => rfl, fun _ => rfl⟩
  | p :: l => by
    refine (atomsC_eq W l).comp fun q hq => ?_
    have e : W.atomsX (p :: l) = mul (W.atomPow p) (W.atomsX l) := rfl
    by_cases h : p.1 = W.y
    · simp only [ite_eq_left h]
      refine (powC_eq (A := [(1, [9])]) (fun w => rfl) (p.2 / 2) _ q hq).congr fun w => ?_
      rw [prod_nines, e, atomPow, ite_eq_left h]
    · simp only [ite_eq_right h, evC_eq]
      refine (powC_eq (fun w => rfl) p.2 _ q hq).congr fun w => ?_
      rw [e, atomPow, ite_eq_right h]

theorem numT_eq (W : WordData) : ∀ (l : List (List ℤ × List (ℕ × ℕ))) (t : Sparse.Tree),
    Adds (W.numT l t) t fun w => (l.map fun m => V w (enc (scale (-2) [] (W.numMon m)))).sum
  | [], t => (Adds.refl t).congr fun w => rfl
  | m :: l, t => by
    refine (atomsC_eq W m.2).adds fun q hq => ?_
    refine ((bindT_eq (mulS_op q) _ t).comp fun t => numT_eq W l t).congr fun w => ?_
    have e : W.numMon m = mul (coeffD m.1 0) (W.atomsX m.2) := rfl
    rw [List.map_cons, List.sum_cons, e, V_enc_scale, V_enc_scale, V_enc_mul]
    simp only [hq, cod, Nat.zero_add]

theorem coeffD_len : ∀ (c : List ℤ) (k : ℕ), Len (k + c.length) (coeffD c k)
  | [], _ => .nil
  | a :: c, k => fun m hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have := coeffD_len c (k + 1) m hm
      rw [List.length_cons]
      omega

theorem numMon_len (hZ : W.sizeOK S = true) {m : List ℤ × List (ℕ × ℕ)}
    (hm : m ∈ (S.tm 0).num) : Len 2000 (W.numMon m) := by
  simp only [sizeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hZ
  have h1 := hZ.1.1.2 m hm
  have h2 : ∀ p, Len p.2 (W.atomPow p) := by
    intro p
    unfold atomPow
    split
    · intro m hm
      rw [List.mem_singleton.1 hm, List.length_replicate]
      exact Nat.div_le_self _ _
    · have h3 : Len 1 (W.atom.getD p.1 []) := by
        by_cases h4 : p.1 < W.atom.length
        · rw [List.getD, List.getElem?_eq_getElem h4]
          exact fun m hm => hZ.1.2 _ (List.getElem_mem h4) m hm
        · rw [List.getD, List.getElem?_eq_none (not_lt.1 h4)]
          exact .nil
      have h5 : ∀ n, Len n (substMon (fun _ => W.atom.getD p.1 []) (List.replicate n 0)) := by
        intro n
        induction n with
        | zero => exact fun m hm => by rw [List.mem_singleton.1 hm]; exact le_rfl
        | succ n ih => exact (h3.mul ih).mono (by omega)
      exact h5 _
  have h3 : ∀ l : List (ℕ × ℕ), Len (l.map Prod.snd).sum (W.atomsX l) := by
    intro l
    induction l with
    | nil => exact fun m hm => by rw [List.mem_singleton.1 hm]; exact le_rfl
    | cons p l ih => rw [List.map_cons, List.sum_cons]; exact (h2 p).mul ih
  exact ((coeffD_len m.1 0).mul (h3 m.2)).mono (by omega)

/-- **The numerator.** -/
theorem numEq (h : W.shapeOK = true) (hZ : W.sizeOK S = true) (hN : W.numP S = true) :
    W.NumEq S := by
  intro e
  obtain ⟨p, a1, a2⟩ := sumP_eq h
  obtain ⟨q, b1, b2⟩ := bindF_eq slopeS_op p
  simp only at a2 b2
  rw [numP, a1, b1] at hN
  have h2 := ((bindT_eq slopeS_op q .leaf).comp fun t => numT_eq W (S.tm 0).num t).zero hN (mon e)
  have hP := total_len h hZ
  have e1 : V (fun k => diffV [(hi 9, pw 9, [(1, 0)])] k (mon e) - mon e (k + pw 11)) q =
      val e (slope (slope (total W.H W.labelPoly))) := by
    rw [b2, a2, ← V_slope (hP.mono (by norm_num)), ← V_slope ((slope_len hP).mono (by norm_num)),
      V_mon ((slope_len (slope_len hP)).mono (by norm_num))]
  have e2 : ((S.tm 0).num.map fun m => V (mon e) (enc (scale (-2) [] (W.numMon m)))) =
      (S.tm 0).num.map fun m => (-2) * val e (W.numMon m) := by
    refine List.map_congr_left fun m hm => ?_
    rw [V_mon (((numMon_len hZ hm).scale _ []).mono (by simp)), val_scale]
    simp
  rw [e1, e2, List.sum_map_mul_left, slope_slope_total] at h2
  linarith

/-! ### The derivative at rest -/

/-- The list of replacements belongs to the polynomials `T i`. -/
def Repl (T : ℕ → Cod) (I : List ℕ) (R : List (ℕ × ℕ × Cod)) : Prop :=
  List.Forall₂ (fun i r => r.1 = hi i ∧ r.2.1 = pw i ∧ ∀ w, V w r.2.2 = V w (T i)) I R

theorem evR_eq (T : ℕ → Cod) : ∀ I : List ℕ, ∃ R, (∀ f, evR T I f = f R) ∧ Repl T I R
  | [] => ⟨[], fun _ => rfl, .nil⟩
  | i :: I => by
    obtain ⟨R, h1, h2⟩ := evR_eq T I
    obtain ⟨p, h3, h4⟩ := bindF_eq (mulS_op [(1, 0)]) (T i)
    refine ⟨(hi i, pw i, p) :: R, fun f => ?_, .cons ⟨rfl, rfl, fun w => ?_⟩ h2⟩
    · rw [evR, ns_eq, ns_eq, h3, h1]
    · rw [h4]
      simp

/-- **Replacement of variables.** The value does not change, if a variable has the value of the
polynomial that replaces it. -/
theorem substV_eq {T : ℕ → Sparse} {y : ℕ → ℝ} : ∀ {I : List ℕ} {R : List (ℕ × ℕ × Cod)},
    Repl (fun i => enc (T i)) I R → (∀ i ∈ I, val y (T i) = y i ∧ Len 3 (T i)) →
      ∀ v : List ℕ, v.length + 3 * I.length ≤ 65535 → substV R (cod v) (mon y) = (v.map y).prod
  | [], _, .nil, _, v, hv => mon_cod y (by simp only [List.length_nil] at hv; omega)
  | i :: I, r :: R, .cons ⟨h1, h2, h3⟩ hR, hT, v, hv => by
    rw [List.length_cons] at hv
    have ih := substV_eq hR fun i hi => hT i (List.mem_cons_of_mem _ hi)
    obtain ⟨h4, h5⟩ := hT i List.mem_cons_self
    have e : cod v / r.1 % 65536 = v.count i := by
      rw [h1]
      exact cod_dig (by omega) i
    rw [substV, e]
    split
    · exact ih v (by omega)
    · next h6 =>
      have h7 : i ∈ v := List.count_pos_iff.1 (Nat.pos_of_ne_zero h6)
      rw [h3, V_enc, h2, cod_erase h7]
      have h8 : ((v.erase i).map y).prod * y i = (v.map y).prod := by
        rw [((List.perm_cons_erase h7).map y).prod_eq, List.map_cons, List.prod_cons, mul_comm]
      rw [← h8, ← h4, val_lin, ← lin_mul_left]
      refine lin_congr fun m hm => ?_
      have h9 := h5 m hm
      have h10 := List.length_erase_of_mem h7
      rw [← cod_append, ih _ (by rw [List.length_append]; omega), List.map_append,
        List.prod_append]

theorem envR_other (W : WordData) {i : ℕ} (h : i ∉ [6, 7, 8, 11]) : W.envR i = [(1, [i])] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold envR
  split
  all_goals first | omega | rfl

theorem atZero_slope_append (p q : Sparse) (y : ℕ → ℝ) : val y (atZero (slope (p ++ q))) =
    val y (atZero (slope p)) + val y (atZero (slope q)) := by
  have e (r : Sparse) : val y (atZero r) = val (fun i => if i = 9 then 0 else y i) r := by
    rw [← val_atZero (x := fun i => if i = 9 then 0 else y i) (ite_eq_left rfl)]
    refine val_congr fun m hm i hi => (ite_eq_right fun h => ?_).symm
    exact (mem_atZero.1 hm).2 (h ▸ hi)
  rw [e, e, e, slope_append]

/-- **The derivative at rest.** -/
theorem slopeEq (h : W.shapeOK = true) (hR : W.restOK = true) (hZ : W.sizeOK S = true)
    {G : List (List ℕ × List (List ℕ × Sparse))} (hG : W.H₁ = ungroup G)
    (hG' : (G.all fun g => !g.2.isEmpty) = true)
    (h1 : W.slopeP G = true) : W.SlopeEq := by
  intro e
  obtain ⟨-, -, hR1⟩ := rest_split hR
  have hL := rest_loops h hR
  set y : ℕ → ℝ := fun i => val e (W.envR i) with hy
  have hy1 {i : ℕ} (hi : i ∉ [6, 7, 8, 11]) : y i = e i := by
    rw [hy]
    dsimp only
    rw [envR_other W hi, val_cons]
    simp
  have hE : ∀ i ∈ [6, 7, 8, 11], val y (W.envR i) = y i ∧ Len 3 (W.envR i) := by
    simp only [sizeOK, Bool.and_eq_true] at hZ
    have h2 := List.all_eq_true.1 hZ.2
    intro i hi
    have h3 := h2 i hi
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem] at h3
    exact ⟨val_congr fun m hm j hj => hy1 ((h3 m hm).2 j hj), fun m hm => (h3 m hm).1⟩
  obtain ⟨p, a1, a2⟩ := sumP_eq h
  obtain ⟨q, b1, b2⟩ := bindF_eq slopeS_op p
  obtain ⟨r, c1, c2⟩ := bindF_eq (zeroS_op [(2, pw 10)]) q
  obtain ⟨R, d1, d2⟩ := evR_eq (fun i => enc (W.envR i)) [6, 6, 7, 7, 8, 8, 11]
  simp only at a2 b2 c2
  rw [slopeP, a1, b1, c1, d1] at h1
  simp only [evT_eq] at h1
  have h2 := ((bindT_eq (substS_op R) r .leaf).comp fun t =>
    restT_eq hL G t (group_pairs hG' (hG ▸ hR1))).zero h1 (mon y)
  have hP := total_len h hZ
  have hP1 := (slope_len hP).mono (n' := 65535) (by norm_num)
  have hQ : Len 1014 (scale 2 [10] (atZero (slope (total W.H W.labelPoly)))) :=
    ((slope_len hP).atZero.scale 2 [10]).mono (by simp)
  have e0 (w : ℕ → ℝ) : V w r =
      V w (enc (scale 2 [10] (atZero (slope (total W.H W.labelPoly))))) := by
    rw [c2, b2, a2, ← V_slope (hP.mono (by norm_num)), V_enc_scale, V_atZero hP1, ← V_mul]
    refine V_congr fun m _ => ?_
    split
    · simp only [V_cons, V_nil, cod, add_zero, Int.cast_ofNat]
      rw [add_comm]
      rfl
    · simp
  have e1 : V (fun k => substV R k (mon y)) r =
      val y (scale 2 [10] (atZero (slope (total W.H W.labelPoly)))) := by
    rw [e0, V_enc, val_lin]
    refine lin_congr fun m hm => substV_eq d2 (fun i hi => hE i ?_) m.2 ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      omega
    · have := hQ m hm
      simp only [List.length_cons, List.length_nil]
      omega
  have e2 : ∀ l : List (List ℕ × Sparse),
      val y (scale 2 [10] (atZero (slope (total l W.labelPoly)))) =
      (l.map fun t =>
        val e (scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))).sum := by
    intro l
    have h10 : y 10 = e 10 := hy1 (by decide)
    induction l with
    | nil => simp [Sparse.total, slope, diffS, scale, atZero]
    | cons t l ih =>
      have e1 : total (t :: l) W.labelPoly = W.labelPoly t ++ total l W.labelPoly := rfl
      rw [val_scale] at ih ⊢
      rw [e1, atZero_slope_append, mul_add, ih]
      simp only [List.map_cons, List.sum_cons, val_scale, val_subst]
      have h11 : val e (W.envR 10) = e 10 := h10
      simp [h11, hy]
  rw [e1, e2, ← hG] at h2
  have e3 : (W.H₁.map fun r => V (mon y) (enc (W.restMon r))) =
      W.H₁.map fun r => val e (W.restMon r) := by
    refine List.map_congr_left fun r hr => ?_
    have h4 := hR1 r hr
    rw [V_mon (restMon_len hL (size_rest hZ (.inr hr)).1 (size_rest hZ (.inr hr)).2
      (term_pairs h4)) y]
    refine val_congr fun m hm i hi => hy1 ?_
    obtain ⟨u, h5, v, h6, h7⟩ := mem_mul hm
    obtain ⟨u', h8, h9⟩ := mem_scale h5
    rw [h7, h9] at hi
    simp only [termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h4
    simp only [List.mem_append] at hi
    have h10 : i ≤ 5 ∨ i = 10 ∨ 12 ≤ i := by
      rcases hi with (hi | hi) | hi
      · obtain ⟨j, -, h11⟩ := List.mem_flatMap.1 hi
        rw [(List.mem_replicate.1 h11).2]
        exact .inr (.inr (Nat.le_add_right _ _))
      · exact .inr (.inl (h4.1.2 u' h8 i hi))
      · exact (wick_low hL _ v h6 i hi).imp id .inl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rw [e3] at h2
  linarith

end

end QED.FourLoop.QuenchedLoop.Num.WordData
end
