/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitDefs
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitFubini
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp

/-!
# Soundness of the splitting of a term into blocks

`Split.sound`: if `Split.check` passes for a term of a density, then at fixed photon parameters the
integral of the term over the electron parameters is `exp (-K)` times `Σⱼ ∏_b ∫ N_{jb} w_b`, with
integrability. `Split.sound_block` is the case in which the blocks are blocks of the letter engine.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

open CPoly

namespace Split

variable {C : Split}

theorem fac_mem {b : ℕ} (hb : b < C.fs.length) : C.fac b ∈ C.fs := by
  rw [fac, List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb

section Lines

theorem lines_lt (h : C.linesOK = true) {b : ℕ} (hb : b < C.fs.length) {l : ℕ}
    (hl : l ∈ (C.fac b).lines) : C.p ≤ l ∧ l < C.N := by
  simp only [linesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2.2 _ (fac_mem hb) l hl

/-- The electron line `j` of the block `b`. -/
def lineOf (h : C.linesOK = true) (q : Σ b : Fin C.fs.length, Fin (C.fac b).lines.length) :
    Fin C.n :=
  ⟨(C.fac q.1).lines[q.2.1] - C.p, by
    have := lines_lt h q.1.2 (List.getElem_mem q.2.2)
    unfold N at this; omega⟩

theorem lineOf_add (h : C.linesOK = true)
    (q : Σ b : Fin C.fs.length, Fin (C.fac b).lines.length) :
    C.p + lineOf h q = (C.fac q.1).lines[q.2.1] := by
  have := lines_lt h q.1.2 (List.getElem_mem q.2.2)
  simp only [lineOf]; omega

theorem lineOf_bijective (h : C.linesOK = true) : Function.Bijective (lineOf h) := by
  have h' := h
  simp only [linesOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    List.contains_iff_mem, beq_iff_eq] at h'
  obtain ⟨h1, h2, -⟩ := h'
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun i => ?_, ?_⟩
  · obtain ⟨f, hf, hi⟩ := h1 i i.2
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hf
    have e : C.fac b = C.fs[b] := by rw [fac, List.getD_eq_getElem _ _ hb]
    rw [← e] at hi
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem hi
    refine ⟨⟨⟨b, hb⟩, ⟨j, hj⟩⟩, Fin.ext ?_⟩
    have := lineOf_add h ⟨⟨b, hb⟩, ⟨j, hj⟩⟩
    simp only at this
    omega
  · rw [Fintype.card_sigma, Fintype.card_fin, ← h2]
    simp only [Fintype.card_fin]
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun b h1 h2 => ?_
    simp [fac]

end Lines

/-! ### The parameters -/

/-- All parameters, `1` beyond the last one. -/
noncomputable def par (a : Fin C.p → ℝ) (y : Fin C.n → ℝ) (i : ℕ) : ℝ :=
  if h : i < C.p + C.n then Fin.append a y ⟨i, h⟩ else 1

theorem ext_append (a : Fin C.p → ℝ) (y : Fin C.n → ℝ) :
    ThmR.ext (Fin.append a y) = fun i => ((par a y i : ℝ) : ℂ) := by
  funext i
  unfold ThmR.ext par
  split_ifs <;> simp

theorem par_photon (a : Fin C.p → ℝ) (y : Fin C.n → ℝ) {i : ℕ} (h : i < C.p) :
    par a y i = a ⟨i, h⟩ := by
  rw [par, dite_eq_left (by omega)]
  exact Fin.append_left a y ⟨i, h⟩

theorem par_line (a : Fin C.p → ℝ) (y : Fin C.n → ℝ) (j : Fin C.n) :
    par a y (C.p + j) = y j := by
  rw [par, dite_eq_left (by omega)]
  exact Fin.append_right a y j

theorem par_pos {a : Fin C.p → ℝ} (ha : ∀ i, 0 < a i) {y : Fin C.n → ℝ} (hy : ∀ i, 0 < y i)
    (i : ℕ) : 0 < par a y i := by
  unfold par
  split_ifs with h
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) (⟨i, h⟩ : Fin (C.p + C.n))
    · rw [Fin.append_left]; exact ha j
    · rw [Fin.append_right]; exact hy j
  · exact one_pos

theorem par_eq_place (h : C.linesOK = true) (a : Fin C.p → ℝ) (y : Fin C.n → ℝ)
    (b : Fin C.fs.length) : ∀ i ∈ List.range C.p ++ (C.fac b).lines,
      par a y i = place a (C.fac b).lines (fun j => y (lineOf h ⟨b, j⟩)) i := by
  intro i hi
  unfold place
  by_cases h1 : i < C.p
  · rw [dite_eq_left h1, par_photon a y h1]
  · have hl : i ∈ (C.fac b).lines := by simpa [h1] using hi
    have h2 := List.idxOf_lt_length_iff.2 hl
    rw [dite_eq_right h1, dite_eq_left h2]
    dsimp only
    rw [← par_line a y, lineOf_add]
    simp

theorem par_eq_const (a : Fin C.p → ℝ) (y : Fin C.n → ℝ) :
    ∀ i ∈ List.range C.p, par a y i = place a [] Fin.elim0 i := by
  intro i hi
  have hi := List.mem_range.1 hi
  rw [par_photon a y hi, place, dite_eq_left hi]

/-! ### The exponent -/

theorem eval_fr {v : ℕ → ℝ} : ∀ l : List ℕ, (∀ b ∈ l, (C.fac b).U.eval v ≠ 0) →
    (C.fr l).2.eval v ≠ 0 ∧ (C.fr l).1.eval v / (C.fr l).2.eval v =
      (l.map fun b => (C.fac b).F.eval v / (C.fac b).U.eval v).sum
  | [], _ => by simp [fr, eval_one]
  | b :: l, h => by
    obtain ⟨h1, h2⟩ := eval_fr l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h0 := h b List.mem_cons_self
    simp only [fr, eval_mul, eval_add, List.map_cons, List.sum_cons, ← h2]
    refine ⟨mul_ne_zero h0 h1, ?_⟩
    field_simp

theorem eval_exOne {D : ThmR.Data} {e : ℕ × ℕ} {bs : List ℕ} (h : C.exOne D e bs = true)
    {v v₀ : ℕ → ℝ} (hv : ∀ i, 0 < v i) (h0 : ∀ i ∈ List.range C.p, v i = v₀ i)
    (hU : ∀ b ∈ bs, (C.fac b).U.eval v ≠ 0) :
    CPoly.eval (D.p e.1) v / CPoly.eval (D.p e.2) v =
      (if bs = [] then CPoly.eval (D.p e.1) v₀ / CPoly.eval (D.p e.2) v₀ else 0) +
        (bs.map fun b => (C.fac b).F.eval v / (C.fac b).U.eval v).sum := by
  cases bs with
  | nil =>
    simp only [exOne, Bool.and_eq_true] at h
    rw [eval_of_usesOnly h.2.1 h0, eval_of_usesOnly h.2.2 h0]
    simp
  | cons b l =>
    simp only [exOne, Bool.and_eq_true] at h
    have hB := (eval_pos_of_pos h.1 hv).ne'
    have h := eval_of_eqv h.2 v
    obtain ⟨h1, h2⟩ := eval_fr (b :: l) hU
    rw [← h2, ite_eq_right (List.cons_ne_nil b l), zero_add, div_eq_div_iff hB h1]
    rw [eval_mul, eval_mul] at h
    linarith

theorem eval_ex {D : ThmR.Data} {X : ThmR.Term} (h : C.exOK D X = true)
    (hpos : ∀ b < C.fs.length, CPoly.pos (C.fac b).U = true) {a : Fin C.p → ℝ}
    (ha : ∀ i, 0 < a i) {y : Fin C.n → ℝ} (hy : ∀ i, 0 < y i) :
    (X.ex.map fun e => CPoly.eval (D.p e.1) (par a y) / CPoly.eval (D.p e.2) (par a y)).sum =
      C.cst D X a + ∑ b : Fin C.fs.length,
        (C.fac b).F.eval (par a y) / (C.fac b).U.eval (par a y) := by
  simp only [exOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, List.mem_range, List.isEmpty_iff] at h
  obtain ⟨hl, hn, hlt, hF, hz⟩ := h
  have hv := par_pos ha hy
  set φ : ℕ → ℝ := fun b => (C.fac b).F.eval (par a y) / (C.fac b).U.eval (par a y)
  have e1 : (X.ex.map fun e => CPoly.eval (D.p e.1) (par a y) / CPoly.eval (D.p e.2) (par a y)) =
      (X.ex.zip C.ex).map fun q =>
        CPoly.eval (D.p q.1.1) (par a y) / CPoly.eval (D.p q.1.2) (par a y) := by
    conv_lhs => rw [← List.map_fst_zip hl.le]
    rw [List.map_map]; rfl
  have e2 : (X.ex.zip C.ex).map (fun q =>
      CPoly.eval (D.p q.1.1) (par a y) / CPoly.eval (D.p q.1.2) (par a y)) =
      (X.ex.zip C.ex).map fun q => (if q.2 = [] then
        (CPoly.eval (D.p q.1.1) (place a [] Fin.elim0)) /
          (CPoly.eval (D.p q.1.2) (place a [] Fin.elim0)) else 0) + (q.2.map φ).sum := by
    refine List.map_congr_left fun q hq => eval_exOne (hz q hq) hv (par_eq_const a y) fun b hb => ?_
    refine (eval_pos_of_pos (hpos b (hlt b ?_)) hv).ne'
    exact List.mem_flatten.2 ⟨q.2, (List.of_mem_zip hq).2, hb⟩
  have e3 : ((X.ex.zip C.ex).map fun q => (q.2.map φ).sum).sum = (C.ex.flatten.map φ).sum := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    conv_rhs => rw [← List.map_snd_zip hl.ge]
    rw [List.map_map]; rfl
  rw [e1, e2, List.sum_map_add, e3]
  congr 1
  rw [← List.sum_toFinset φ hn, Fin.sum_univ_eq_sum_range φ]
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_
  · exact Finset.mem_range.2 (hlt b (List.mem_toFinset.1 hb))
  · rcases hF b (Finset.mem_range.1 hb) with h | h
    · exact absurd (List.mem_toFinset.2 h) hb'
    · simp [h]

/-! ### The numerator -/

theorem eval_glob {b : ℕ} (hb : b < C.fs.length) (ho : (C.fac b).own C.p C.N = true) (h : ℝ)
    {α : ℕ → ℝ} (hN : ∀ i ∈ List.range C.p ++ (C.fac b).lines, i < C.N) (i : ℕ) :
    ((C.glob b).getD i []).eval (symVal C.N C.fs h α) =
      ((C.fac b).atoms.getD i []).eval (symVal C.N [C.fac b] h α) := by
  simp only [Fac.own, Bool.and_eq_true] at ho
  by_cases hi : i < (C.fac b).atoms.length
  swap
  · rw [glob, List.getD_eq_default _ _ (by simpa using hi),
      List.getD_eq_default _ _ (not_lt.1 hi), eval_nil, eval_nil]
  have hu := List.all_eq_true.1 ho.2 _ (List.getElem_mem hi)
  rw [glob, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi, eval_eq_sum, List.map_map]
  simp only [Function.comp_def, eval_ins]
  rw [← eval_eq_sum]
  refine eval_of_usesOnly hu fun k hk => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hk
  rcases hk with rfl | ⟨l, hl, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [ite_eq_left (by omega), symVal_lt _ _ _ _ (by omega), symVal_lt _ _ _ _ (by omega)]
  · have := hN l (by simpa using hl)
    rw [ite_eq_left (by omega), symVal_lt _ _ _ _ (by omega), symVal_lt _ _ _ _ (by omega)]
  · have hj := List.mem_range.1 hj
    rw [ite_eq_right (by omega), symVal_own _ _ _ _ hj, off, symVal_sym _ _ _ _ hb hj]
    rfl

theorem prod_map_range (f : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map f).prod = ∏ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by simp [List.range_succ, Fin.prod_univ_castSucc, prod_map_range f n]

theorem eval_numR (h : ℝ) (α : ℕ → ℝ)
    (hg : ∀ b < C.fs.length, ∀ i, ((C.glob b).getD i []).eval (symVal C.N C.fs h α) =
      ((C.fac b).atoms.getD i []).eval (symVal C.N [C.fac b] h α)) :
    C.numR.eval (symVal C.N C.fs h α) = (C.num.map fun Ns => ∏ b : Fin C.fs.length,
      (Ns.getD b []).eval fun i =>
        ((C.fac b).atoms.getD i []).eval (symVal C.N [C.fac b] h α)).sum := by
  rw [numR, eval_flatMap]
  refine congrArg _ (List.map_congr_left fun Ns _ => ?_)
  have hf : ∀ l : List CPoly, (l.foldr rawMul one).eval (symVal C.N C.fs h α) =
      (l.map fun P => P.eval (symVal C.N C.fs h α)).prod := fun l => by
    induction l with
    | nil => simp [eval_one]
    | cons P l ih => simp [eval_rawMul, ih]
  rw [hf, List.map_map, prod_map_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, eval_rawSubst, hg b b.2]

theorem eval_rep {D : ThmR.Data} {X : ThmR.Term} (hr : C.repsOK D X = true) (h : ℝ) (α : ℕ → ℝ)
    {m : List ℤ × List (ℕ × ℕ)} (hm : m ∈ X.num) {q : ℕ × ℕ} (hq : q ∈ m.2) :
    (C.rep q.1).eval (symVal C.N C.fs h α) =
      CPoly.eval (D.at q.1).1 α / CPoly.eval (D.p (D.at q.1).2) α := by
  simp only [repsOK, Bool.and_eq_true] at hr
  obtain ⟨h1, h2⟩ := hr
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h1 m hm) q hq
  obtain ⟨r, hr, hrq⟩ := List.any_eq_true.1 h1
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (·.1 == q.1)).2
    ⟨r, hr, hrq⟩)
  have e : C.rep q.1 = r'.2 := by rw [rep, hr']; rfl
  have e1 : r'.1 = q.1 := by simpa using List.find?_some hr'
  have h2 := List.all_eq_true.1 h2 r' (List.mem_of_find?_eq_some hr')
  rw [Bool.and_eq_true] at h2
  obtain ⟨hn, hd⟩ := h2
  have hn := eval_of_eqv hn (vcons h α)
  rw [eval_up, eval_substL, e1] at hn
  rw [e, ← hn, eval_eq_sum, eval_eq_sum, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have hd := eval_of_eqv (List.all_eq_true.1 hd t ht) (vcons h α)
  rw [eval_up, eval_monoSubstL, e1] at hd
  rw [← hd, show symVal C.N C.fs h α = fun i => ((symNum C.N C.fs).getD i []).eval (vcons h α) /
    ((symDen C.N C.fs).getD i []).eval (vcons h α) from rfl, Mono.eval_div]
  ring

theorem eval_map_range : ∀ (n : ℕ) (f : ℕ → ℕ) (v : ℕ → ℝ),
    Mono.eval ((List.range n).map f) v = ∏ i : Fin n, v i ^ f i
  | 0, _, _ => by simp [Mono.eval_nil]
  | n + 1, f, v => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Mono.eval_cons, eval_map_range n,
      Fin.prod_univ_succ]
    rfl

theorem eval_numL {D : ThmR.Data} {X : ThmR.Term} (hr : C.repsOK D X = true) (d : ℝ)
    (α : ℕ → ℝ) : (((C.numL D X).eval (symVal C.N C.fs (d / 2) α) : ℝ) : ℂ) =
      (∏ i : Fin C.N, (α i : ℂ) ^ (D.nu.getD i 0 - 1)) *
        (X.num.map fun m => ThmR.evC m.1 (d : ℂ) * D.evA m.2 fun i => (α i : ℂ)).sum := by
  have hs : ∀ i < C.N + 1, symVal C.N C.fs (d / 2) α i = vcons (d / 2) α i :=
    fun i hi => symVal_lt _ _ _ _ hi
  rw [numL, eval_mulT, Complex.ofReal_mul]
  congr 1
  · rw [Mono.eval_cons, eval_map_range]
    push_cast
    simp only [pow_zero, one_mul]
    exact Finset.prod_congr rfl fun i _ => by rw [hs _ (by have := i.2; omega)]; rfl
  · rw [eval_flatMap, ← Complex.ofRealHom_eq_coe, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun m hm => ?_)
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, eval_mul, Complex.ofReal_mul]
    rw [mul_comm, eval_dPoly, hs 0 (by omega)]
    congr 1
    · simp only [vcons]; rw [show 2 * (d / 2) = d by ring]; simp
    · have : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q ∈ m.2) →
          (((l.foldr (fun q r => mul (pow (C.rep q.1) q.2) r) one).eval
            (symVal C.N C.fs (d / 2) α) : ℝ) : ℂ) = D.evA l fun i => (α i : ℂ) := fun l => by
        induction l with
        | nil => intro _; simp [eval_one, ThmR.Data.evA]
        | cons q l ih =>
          intro hl
          have ih := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
          simp only [ThmR.Data.evA] at ih
          simp only [List.foldr_cons, eval_mul, eval_pow, Complex.ofReal_mul, ih, ThmR.Data.evA,
            List.map_cons, List.prod_cons, eval_rep hr (d / 2) α hm (hl q List.mem_cons_self),
            ev_ofReal]
          push_cast
          rfl
      exact this m.2 fun _ h => h

/-! ### The term as a sum of products -/

theorem own_lt (h : C.linesOK = true) {b : ℕ} (hb : b < C.fs.length) :
    ∀ i ∈ List.range C.p ++ (C.fac b).lines, i < C.N := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · have := List.mem_range.1 hi; unfold N; omega
  · exact (lines_lt h hb hi).2

/-- A split that passes the check is valid. -/
theorem Valid.of_check {D : ThmR.Data} {X : ThmR.Term} (h : C.check D X = true) : C.Valid D X := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by simp only [Split.shape, h1, h2, h3, h4, h5, h6, h7, Bool.and_self], eval_of_eqvCode h8⟩

theorem Valid.lines {D : ThmR.Data} {X : ThmR.Term} (h : C.Valid D X) : C.linesOK = true := by
  have h := h.shape
  rw [Split.shape, Bool.and_eq_true] at h
  exact h.1

/-- The term at a point is the sum of the products of the functions of the blocks. -/
theorem Valid.letter_eq {D : ThmR.Data} {X : ThmR.Term} (h : C.Valid D X) (d : ℝ)
    {a : Fin C.p → ℝ} (ha : ∀ i, 0 < a i) {y : Fin C.n → ℝ} (hy : ∀ i, 0 < y i)
    (hl : C.linesOK = true) : D.letter X d (Fin.append a y) =
      (Real.exp (-C.cst D X a) * (C.num.map fun Ns => ∏ b : Fin C.fs.length,
        ((Ns.getD b []).eval ((C.fac b).pt C.N (d / 2) a fun j => y (lineOf hl ⟨b, j⟩)) *
          (C.fac b).w (d / 2) a fun j => y (lineOf hl ⟨b, j⟩))).sum : ℝ) := by
  obtain ⟨h, hnum⟩ := h
  simp only [Split.shape, Bool.and_eq_true] at h
  obtain ⟨-, hU, hpos, hown, hex, hreps, -⟩ := h
  have hpos : ∀ b < C.fs.length, CPoly.pos (C.fac b).U = true := fun b hb =>
    List.all_eq_true.1 hpos _ (fac_mem hb)
  have hown : ∀ b < C.fs.length, (C.fac b).own C.p C.N = true := fun b hb =>
    List.all_eq_true.1 hown _ (fac_mem hb)
  have hv := par_pos ha hy
  set v := par a y with hvd
  have hUb : ∀ b : Fin C.fs.length, 0 < (C.fac b).U.eval v := fun b =>
    eval_pos_of_pos (hpos b b.2) hv
  have eU : CPoly.eval (D.p X.u) v = ∏ b : Fin C.fs.length, (C.fac b).U.eval v := by
    rw [eval_of_eqv hU v, eval_prod, List.map_map, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun b h1 h2 => ?_
    simp [fac]
  have eN : ((∏ i : Fin C.N, (v i : ℂ) ^ (D.nu.getD i 0 - 1)) *
      (X.num.map fun m => ThmR.evC m.1 (d : ℂ) * D.evA m.2 fun i => (v i : ℂ)).sum) =
      ((C.num.map fun Ns => ∏ b : Fin C.fs.length, (Ns.getD b []).eval
        ((C.fac b).pt C.N (d / 2) a fun j => y (lineOf hl ⟨b, j⟩))).sum : ℝ) := by
    rw [← eval_numL hreps, hnum, eval_numR _ _ fun b hb =>
      eval_glob hb (hown b hb) _ (own_lt hl hb)]
    refine congrArg _ (congrArg _ (List.map_congr_left fun Ns _ =>
      Finset.prod_congr rfl fun b _ => congrArg _ (funext fun i => ?_)))
    exact Fac.eval_atom_congr (hown b b.2) _ (own_lt hl b.2) (par_eq_place hl a y b) i
  have eW : ∀ b : Fin C.fs.length, (C.fac b).w (d / 2) a (fun j => y (lineOf hl ⟨b, j⟩)) =
      (C.fac b).U.eval v ^ (-(d / 2)) *
        Real.exp (-((C.fac b).F.eval v / (C.fac b).U.eval v)) := fun b => by
    have ho := hown b b.2
    simp only [Fac.own, Bool.and_eq_true] at ho
    rw [Fac.w, eval_of_usesOnly ho.1.1.1 (par_eq_place hl a y b),
      eval_of_usesOnly ho.1.1.2 (par_eq_place hl a y b)]
  have eX := eval_ex hex hpos ha hy
  rw [← hvd] at eX
  have eP : ∏ i : Fin (C.p + C.n), ((Fin.append a y i : ℝ) : ℂ) ^ (D.nu.getD i 0 - 1) =
      ∏ i : Fin C.N, (v i : ℂ) ^ (D.nu.getD i 0 - 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hvd, par, dite_eq_left i.2]
  have eE : (X.ex.map fun e => ThmR.ev (D.p e.1) (fun i => (v i : ℂ)) /
      ThmR.ev (D.p e.2) fun i => (v i : ℂ)).sum =
      ((X.ex.map fun e => CPoly.eval (D.p e.1) v / CPoly.eval (D.p e.2) v).sum : ℝ) := by
    rw [← Complex.ofRealHom_eq_coe, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp [ev_ofReal]
  rw [ThmR.Data.letter, ThmR.Data.tval, ext_append, ← hvd, eP, eE, eX, ev_ofReal, ← mul_assoc,
    ← mul_assoc, eN, show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by rw [eU]; exact (Finset.prod_pos fun b _ => hUb b).le),
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine congrArg _ ?_
  simp only [eW, Finset.prod_mul_distrib]
  rw [eU, ← Real.finsetProd_rpow _ _ fun b _ => (hUb b).le, ← Real.exp_sum,
    Finset.sum_neg_distrib, neg_add, Real.exp_add, List.sum_map_mul_right]
  ring

/-- **The integral of a term with a valid split.** -/
theorem Valid.sound {D : ThmR.Data} {X : ThmR.Term} (h : C.Valid D X) (d : ℝ)
    (a : Fin C.p → ℝ) (ha : ∀ i, 0 < a i)
    (hi : ∀ Ns ∈ C.num, ∀ b < C.fs.length, IntegrableOn (fun x => (Ns.getD b []).eval
      ((C.fac b).pt C.N (d / 2) a x) * (C.fac b).w (d / 2) a x) (orth _)) :
    IntegrableOn (fun y : Fin C.n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin C.n), D.letter X d (Fin.append a y) =
        (Real.exp (-C.cst D X a) * (C.num.map fun Ns =>
          ∏ b : Fin C.fs.length, (C.fac b).val C.N (d / 2) a (Ns.getD b [])).sum : ℝ) := by
  have hl : C.linesOK = true := h.lines
  set e := Equiv.ofBijective _ (lineOf_bijective hl)
  have H := fun Ns (hN : Ns ∈ C.num) => integral_blocks e (g := fun b x =>
    (Ns.getD b []).eval ((C.fac b).pt C.N (d / 2) a x) * (C.fac b).w (d / 2) a x)
      fun b => hi Ns hN b b.2
  have hs : ∀ l : List (List CPoly), (∀ Ns ∈ l, Ns ∈ C.num) →
      IntegrableOn (fun y : Fin C.n → ℝ => (l.map fun Ns => ∏ b : Fin C.fs.length,
        ((Ns.getD b []).eval ((C.fac b).pt C.N (d / 2) a fun j => y (e ⟨b, j⟩)) *
          (C.fac b).w (d / 2) a fun j => y (e ⟨b, j⟩))).sum) (orth _) ∧
      ∫ y in orth (Fin C.n), (l.map fun Ns => ∏ b : Fin C.fs.length,
        ((Ns.getD b []).eval ((C.fac b).pt C.N (d / 2) a fun j => y (e ⟨b, j⟩)) *
          (C.fac b).w (d / 2) a fun j => y (e ⟨b, j⟩))).sum =
        (l.map fun Ns => ∏ b : Fin C.fs.length,
          (C.fac b).val C.N (d / 2) a (Ns.getD b [])).sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons Ns l ih =>
      intro hm
      obtain ⟨i1, e1⟩ := H Ns (hm Ns List.mem_cons_self)
      obtain ⟨i2, e2⟩ := ih fun M hM => hm M (List.mem_cons_of_mem _ hM)
      simp only [List.map_cons, List.sum_cons]
      exact ⟨i1.add i2, by rw [integral_add i1 i2, e1, e2]; rfl⟩
  obtain ⟨i, e'⟩ := hs C.num fun _ h => h
  have hG : ∀ y ∈ orth (Fin C.n), D.letter X d (Fin.append a y) = _ :=
    fun y hy => h.letter_eq d ha (mem_orth.1 hy) hl
  refine ⟨IntegrableOn.congr_fun (i.const_mul (Real.exp (-C.cst D X a))).ofReal
    (fun y hy => (hG y hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hG, integral_complex_ofReal, integral_const_mul]
  exact congrArg _ (congrArg _ e')

/-- The term at a point, for a split that passes the check. -/
theorem letter_eq {D : ThmR.Data} {X : ThmR.Term} (h : C.check D X = true) (d : ℝ)
    {a : Fin C.p → ℝ} (ha : ∀ i, 0 < a i) {y : Fin C.n → ℝ} (hy : ∀ i, 0 < y i)
    (hl : C.linesOK = true) : D.letter X d (Fin.append a y) =
      (Real.exp (-C.cst D X a) * (C.num.map fun Ns => ∏ b : Fin C.fs.length,
        ((Ns.getD b []).eval ((C.fac b).pt C.N (d / 2) a fun j => y (lineOf hl ⟨b, j⟩)) *
          (C.fac b).w (d / 2) a fun j => y (lineOf hl ⟨b, j⟩))).sum : ℝ) :=
  (Valid.of_check h).letter_eq d ha hy hl

/-- **Soundness of the check.** -/
theorem sound (C : Split) (D : ThmR.Data) (X : ThmR.Term) : C.Sound D X :=
  fun h => (Valid.of_check h).sound

end Split

/-! ### Blocks of the letter engine -/

namespace Fac

variable {f : Fac} {N : ℕ} {h : ℝ} {p : ℕ} {a : Fin p → ℝ}

theorem integral_cast {n n' : ℕ} (hn : n = n') {F : (Fin n → ℝ) → ℝ} {G : (Fin n' → ℝ) → ℝ}
    (hG : IntegrableOn G (orth _))
    (h : ∀ x ∈ orth (Fin n'), F (fun j => x (Fin.cast hn j)) = G x) :
    IntegrableOn F (orth _) ∧ ∫ x in orth (Fin n), F x = ∫ x in orth (Fin n'), G x := by
  subst hn
  exact ⟨hG.congr_fun (fun x hx => (h x hx).symm) measurableSet_orth,
    setIntegral_congr_fun measurableSet_orth h⟩

/-- A polynomial in the atoms of the block `f`, against its weight, compared with a polynomial in
the atoms of a block of the engine: equality at every point gives integrability and the value. -/
theorem val_of_eq {T : Table} (S : Block T) (hn : f.lines.length = T.n) {P Q : CPoly}
    (hPQ : ∀ x ∈ orth (Fin T.n), P.eval (f.pt N h a fun j => x (Fin.cast hn j)) *
      f.w h a (fun j => x (Fin.cast hn j)) = Q.eval (S.pt x) * S.w x) :
    IntegrableOn (fun x => P.eval (f.pt N h a x) * f.w h a x) (orth _) ∧
      f.val N h a P = S.val Q :=
  integral_cast hn (S.integrable Q) hPQ

theorem IsBlock.val_eq {T : Table} {S : Block T} (hS : f.IsBlock N h a S) {P : CPoly}
    (hP : P.usesOnly (List.range f.atoms.length) = true) :
    IntegrableOn (fun x => P.eval (f.pt N h a x) * f.w h a x) (orth _) ∧
      f.val N h a P = S.val P :=
  val_of_eq S hS.n_eq fun x hx => by
    rw [hS.w_eq x hx]
    refine congrArg (· * _) (eval_of_usesOnly hP fun i hi => ?_)
    exact (hS.atom_eq x hx i (List.mem_range.1 hi)).symm

end Fac

/-- **Soundness for blocks of the letter engine**: convergence is part of the blocks, and the
factors are the values of the blocks. -/
theorem Split.Valid.sound_block {C : Split} {D : ThmR.Data} {X : ThmR.Term} (h : C.Valid D X)
    (d : ℝ) {a : Fin C.p → ℝ} (ha : ∀ i, 0 < a i) {T : Fin C.fs.length → Table}
    {S : ∀ b, Block (T b)} (hS : ∀ b : Fin C.fs.length, (C.fac b).IsBlock C.N (d / 2) a (S b)) :
    IntegrableOn (fun y : Fin C.n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin C.n), D.letter X d (Fin.append a y) =
        (Real.exp (-C.cst D X a) * (C.num.map fun Ns =>
          ∏ b : Fin C.fs.length, (S b).val (Ns.getD b [])).sum : ℝ) := by
  have hu : ∀ Ns ∈ C.num, ∀ b < C.fs.length,
      (Ns.getD b []).usesOnly (List.range (C.fac b).atoms.length) = true := by
    have h' := h.shape
    simp only [Split.shape, Bool.and_eq_true] at h'
    obtain ⟨-, -, -, -, -, -, hu⟩ := h'
    exact fun Ns hN b hb => List.all_eq_true.1 (List.all_eq_true.1 hu Ns hN) b (List.mem_range.2 hb)
  obtain ⟨i, e⟩ := h.sound d a ha fun Ns hN b hb =>
    ((hS ⟨b, hb⟩).val_eq (hu Ns hN b hb)).1
  refine ⟨i, e.trans (congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun Ns hN =>
    Finset.prod_congr rfl fun b _ => ((hS b).val_eq (hu Ns hN b b.2)).2))))⟩

/-- **Soundness for blocks of the letter engine**, for a split that passes the check. -/
theorem Split.sound_block {C : Split} {D : ThmR.Data} {X : ThmR.Term} (h : C.check D X = true)
    (d : ℝ) {a : Fin C.p → ℝ} (ha : ∀ i, 0 < a i) {T : Fin C.fs.length → Table}
    {S : ∀ b, Block (T b)} (hS : ∀ b : Fin C.fs.length, (C.fac b).IsBlock C.N (d / 2) a (S b)) :
    IntegrableOn (fun y : Fin C.n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin C.n), D.letter X d (Fin.append a y) =
        (Real.exp (-C.cst D X a) * (C.num.map fun Ns =>
          ∏ b : Fin C.fs.length, (S b).val (Ns.getD b [])).sum : ℝ) :=
  (Split.Valid.of_check h).sound_block d ha hS

end QED.ThreeLoopE.Engine
