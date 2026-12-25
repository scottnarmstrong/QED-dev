/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceParts
import QED.TotalProof.LblTraceMerge

/-!
# The closed loop as a sum of chiral words

`partWords`: for every order, slot and degree the loop tensor is the value of `loopSum`.

A `4 × 4` matrix is split into four `2 × 2` blocks. A gamma matrix is off-diagonal, so a product of
gamma matrices and propagators is a sum over the paths computed by `paths`, and its trace is the sum
over the closed paths. The block index may be shifted by any `ε`, since the trace runs over both
values.
-/

public section

open Matrix Complex
open QED.ThreeLoopD.SetDTrace

namespace QED.TotalProof.Lbl.Tr

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

/-! ### Blocks -/

/-- The block of a `4 × 4` matrix with the given parities. -/
private def bl (P : M4) (f g : ℕ) : M2 :=
  if f % 2 = 0 then
    if g % 2 = 0 then !![P 0 0, P 0 1; P 1 0, P 1 1] else !![P 0 2, P 0 3; P 1 2, P 1 3]
  else if g % 2 = 0 then !![P 2 0, P 2 1; P 3 0, P 3 1] else !![P 2 2, P 2 3; P 3 2, P 3 3]

/-- The off-diagonal matrix with the blocks `X` and `adj X`. -/
private def offM (X : M2) : M4 :=
  !![0, 0, X 0 0, X 0 1; 0, 0, X 1 0, X 1 1; X 1 1, -X 0 1, 0, 0; -X 1 0, X 0 0, 0, 0]

private theorem bl_mul (P Q : M4) (f g h : ℕ) :
    bl (P * Q) f g = bl P f h * bl Q h g + bl P f (h + 1) * bl Q (h + 1) g := by
  have key : bl (P * Q) f g = bl P f 0 * bl Q 0 g + bl P f 1 * bl Q 1 g := by
    rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
      rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
      (ext i j
       fin_cases i <;> fin_cases j <;>
         simp [bl, hf, hg, Matrix.mul_apply, Fin.sum_univ_four, add_assoc])
  rw [key]
  rcases Nat.mod_two_eq_zero_or_one h with hh | hh
  · have h' : (h + 1) % 2 = 1 := by omega
    simp only [bl, hh, h', Nat.zero_mod, Nat.one_mod]
  · have h' : (h + 1) % 2 = 0 := by omega
    simp only [bl, hh, h', Nat.zero_mod, Nat.one_mod]
    exact add_comm _ _

private theorem bl_add (P Q : M4) (f g : ℕ) : bl (P + Q) f g = bl P f g + bl Q f g := by
  unfold bl
  split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

private theorem bl_smul (c : ℂ) (P : M4) (f g : ℕ) : bl (c • P) f g = c • bl P f g := by
  unfold bl
  split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

private theorem bl_one (f g : ℕ) : bl 1 f g = if f % 2 = g % 2 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [bl, hf, hg])

private theorem bl_off (X : M2) (f g : ℕ) :
    bl (offM X) f g = if f % 2 = g % 2 then 0 else flag f X := by
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [bl, offM, flag, hf, hg, Matrix.adjugate_fin_two])

private theorem trace_bl (P : M4) (ε : ℕ) :
    trace P = trace (bl P ε ε) + trace (bl P (1 + ε) (1 + ε)) := by
  rcases Nat.mod_two_eq_zero_or_one ε with h | h
  · have h' : (1 + ε) % 2 = 1 := by omega
    simp [bl, h, h', Matrix.trace, Fin.sum_univ_four, add_assoc]
  · have h' : (1 + ε) % 2 = 0 := by omega
    simp [bl, h, h', Matrix.trace, Fin.sum_univ_four]
    ring

private theorem gammaE_off (μ : Fin 4) : gammaE μ = offM (sig μ) := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaE, Dirac.gamma, offM, sig]

private theorem slashE_off (v : Fin 4 → ℝ) : slashE (castE v) = offM (blk v) := by
  simp only [slashE, gammaE_off]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offM, blk, castE, sig, Matrix.sum_apply, Fin.sum_univ_four]

/-! ### Paths -/

/-- The matrix of a factor. -/
private noncomputable def facM (A : ℕ → M2) (φ : ℕ → Fin 4) : Fac → M4
  | .idx i => gammaE (φ i)
  | .prop _ s i => 1 + (s : ℂ) • offM (A i)

/-- Summation indices are below `7`, lines are not. -/
private def okF : Fac → Prop
  | .idx i => i < 7
  | .prop _ _ i => 7 ≤ i

/-- The value of a path. -/
private noncomputable def pathV (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (t : Path) : M2 :=
  (t.2.1 : ℂ) • wordM ε A φ t.2.2.2

/-- The sum of the paths with a given end. -/
private noncomputable def pathS (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (g : ℕ) (l : List Path) :
    M2 :=
  ((l.filter fun t => Nat.beq t.1 g).map (pathV ε A φ)).sum

private theorem pathS_append (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (g : ℕ) (l l' : List Path) :
    pathS ε A φ g (l ++ l') = pathS ε A φ g l + pathS ε A φ g l' := by
  simp [pathS]

private theorem pathS_map (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (g : ℕ) (X : M2) (l : List Path)
    (F : Path → Path) (h₁ : ∀ t, (F t).1 = t.1) (h₂ : ∀ t, pathV ε A φ (F t) = X * pathV ε A φ t) :
    pathS ε A φ g (l.map F) = X * pathS ε A φ g l := by
  induction l with
  | nil => simp [pathS]
  | cons t l ih =>
    have hc (t : Path) (l : List Path) : pathS ε A φ g (t :: l) =
        (if Nat.beq t.1 g then pathV ε A φ t else 0) + pathS ε A φ g l := by
      cases h : Nat.beq t.1 g <;> simp [pathS, h]
    rw [List.map_cons, hc, hc, ih, h₁, h₂, Matrix.mul_add]
    cases Nat.beq t.1 g <;> simp

private theorem letM_idx (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) {i f : ℕ} (hi : i < 7) (hf : f < 2) :
    letM ε A φ (2 * i + f) = flag (f + ε) (sig (φ i)) := by
  have h : (2 * i + f) / 2 = i := by omega
  have h' : (2 * i + f + ε) % 2 = (f + ε) % 2 := by omega
  simp only [letM, h, hi, ite_true, flag, h']

private theorem letM_line (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) {i f : ℕ} (hi : 7 ≤ i)
    (hf : f < 2) : letM ε A φ (2 * i + f) = flag (f + ε) (A i) := by
  have h : (2 * i + f) / 2 = i := by omega
  have h' : (2 * i + f + ε) % 2 = (f + ε) % 2 := by omega
  simp only [letM, h, Nat.not_lt.mpr hi, ite_false, flag, h']

private theorem bl_off_mul (X : M2) (Q : M4) (ε : ℕ) {f : ℕ} (hf : f < 2) (g : ℕ) :
    bl (offM X * Q) (f + ε) g = flag (f + ε) X * bl Q (1 - f + ε) g := by
  have hne : (f + ε) % 2 ≠ (f + ε + 1) % 2 := by omega
  have he : bl Q (f + ε + 1) g = bl Q (1 - f + ε) g := by
    have : (f + ε + 1) % 2 = (1 - f + ε) % 2 := by omega
    simp only [bl, this]
  rw [bl_mul _ _ _ _ (f + ε), bl_off, bl_off, ite_eq_left rfl, ite_eq_right hne, Matrix.zero_mul,
    zero_add, he]

private theorem paths_spec (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) {g : ℕ} (hg : g < 2) :
    ∀ l : List Fac, (∀ x ∈ l, okF x) → ∀ f, f < 2 →
      bl (l.map (facM A φ)).prod (f + ε) (g + ε) = pathS ε A φ g (paths l f)
  | [], _, f, hf => by
    have h : (f + ε) % 2 = (g + ε) % 2 ↔ f = g := by omega
    rw [List.map_nil, List.prod_nil, bl_one]
    by_cases hfg : f = g
    · subst hfg
      simp [pathS, paths, pathV]
    · have hb : Nat.beq f g = false := by
        cases h : Nat.beq f g
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hfg
      simp [pathS, paths, h, hfg, hb]
  | .idx i :: l, hl, f, hf => by
    have hi : i < 7 := hl _ List.mem_cons_self
    have ih := paths_spec ε A φ hg l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (1 - f)
      (by omega)
    rw [List.map_cons, List.prod_cons, facM, gammaE_off, bl_off_mul _ _ _ hf, ih, paths]
    refine (pathS_map ε A φ g _ _ (fun t => (t.1, t.2.1, t.2.2.1,
      Nat.add (Nat.mul 2 i) f :: t.2.2.2)) (fun _ => rfl) fun t => ?_).symm
    change _ • wordM ε A φ ((2 * i + f) :: _) = _
    rw [wordM_cons, letM_idx ε A φ hi hf, pathV, Matrix.mul_smul]
  | .prop p s i :: l, hl, f, hf => by
    have hi : 7 ≤ i := hl _ List.mem_cons_self
    have hl' : ∀ x ∈ l, okF x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have ih := paths_spec ε A φ hg l hl'
    rw [List.map_cons, List.prod_cons, facM, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      bl_add, bl_smul, bl_off_mul _ _ _ hf, ih f hf, ih (1 - f) (by omega), paths, pathS_append]
    congr 1
    · have h := pathS_map ε A φ g 1 (paths l f)
        (fun t => (t.1, t.2.1, Nat.add p t.2.2.1, t.2.2.2)) (fun _ => rfl)
        (fun t => (Matrix.one_mul _).symm)
      rw [h, Matrix.one_mul]
    · rw [← Matrix.smul_mul]
      refine (pathS_map ε A φ g _ _ (fun t => (t.1, Int.mul s t.2.1, t.2.2.1,
        Nat.add (Nat.mul 2 i) f :: t.2.2.2)) (fun _ => rfl) fun t => ?_).symm
      change ((s * t.2.1 : ℤ) : ℂ) • wordM ε A φ ((2 * i + f) :: _) = _
      rw [wordM_cons, letM_line ε A φ hi hf, pathV, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Int.cast_mul, mul_comm]

/-- The trace of a product of factors is the sum of the closed paths. -/
private theorem closed_spec (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (l : List Fac)
    (hl : ∀ x ∈ l, okF x) :
    trace (l.map (facM A φ)).prod =
      ((closed l).map fun t => (t.2.1 : ℂ) * trP ε A φ [t.2.2.2]).sum := by
  have ht (L : List Path) : trace (L.map (pathV ε A φ)).sum =
      (L.map fun t => (t.2.1 : ℂ) * trP ε A φ [t.2.2.2]).sum := by
    induction L with
    | nil => simp
    | cons t L ih => simp [ih, pathV]
  have h₀ := paths_spec ε A φ (g := 0) (by omega) l hl 0 (by omega)
  rw [Nat.zero_add] at h₀
  rw [trace_bl _ ε, h₀, paths_spec ε A φ (g := 1) (by omega) l hl 1 (by omega), pathS, pathS, ht,
    ht, closed, List.map_append, List.sum_append]

/-! ### Contracted sums -/

private theorem sumOver_list {T : Type} (L : List T) (F : T → (ℕ → Fin 4) → ℂ) :
    ∀ (is : List ℕ) (φ : ℕ → Fin 4),
      sumOver is (fun φ => (L.map fun t => F t φ).sum) φ = (L.map fun t => sumOver is (F t) φ).sum
  | [], _ => rfl
  | i :: is, φ => by
    have h (φ : ℕ → Fin 4) : ∑ μ, (L.map fun t => F t (Function.update φ i μ)).sum =
        (L.map fun t => ∑ μ, F t (Function.update φ i μ)).sum := by
      induction L with
      | nil => simp
      | cons t L ih => simp [Finset.sum_add_distrib, ih]
    simp only [sumOver, h]
    exact sumOver_list L _ is φ

/-- The value of an optional sum. -/
private noncomputable def oVal (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) : Option TSum → ℂ
  | some r => tVal ε A φ r
  | none => 0

private theorem loopTerms_spec (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) {is : List ℕ}
    (his : ∀ i ∈ is, i < 7) (l : List Fac) (hl : ∀ x ∈ l, okF x)
    (hs : ∀ o ∈ loopTerms is l, ∃ r, o = some r) :
    ((loopTerms is l).map (oVal ε A φ)).sum =
      sumOver is (fun φ => trace (l.map (facM A φ)).prod) φ := by
  simp only [closed_spec ε A _ l hl, sumOver_list]
  rw [loopTerms, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨r, hr⟩ := hs _ (List.mem_map_of_mem ht)
  obtain ⟨c, ws, hc, hv⟩ := term_spec hr
  rw [Function.comp_apply, hr, oVal, hv, ← contracts_spec ε A φ his hc, sumOver_mul]

/-- The value of a loop sum before the identification with the tensor. -/
private theorem loopSum_spec {σ j n : ℕ} {l : TSum} (h : loopSum σ j n = some l) (ε : ℕ)
    (A : ℕ → M2) (φ : ℕ → Fin 4) {is : List ℕ} (hn : [[], [5], [5, 6]].getD n [] = is)
    (his : ∀ i ∈ is, i < 7)
    (hl : ∀ P ∈ patterns n, ∀ x ∈ facs P 0 (vertIds σ j) (lineIds σ j), okF x) :
    tVal ε A φ l = ((patterns n).map fun P => sumOver is (fun φ =>
      trace ((facs P 0 (vertIds σ j) (lineIds σ j)).map (facM A φ)).prod) φ).sum := by
  rw [loopSum, hn] at h
  obtain ⟨rs, hrs, hv⟩ := gather_spec h
  have h₁ : tVal ε A φ l = ((rs.map some).map (oVal ε A φ)).sum := by
    rw [hv, List.map_map]
    rfl
  rw [h₁, ← hrs]
  have h₂ (L : List (List (ℕ × ℕ))) (G : List (ℕ × ℕ) → List (Option TSum)) :
      ((L.flatMap G).map (oVal ε A φ)).sum = (L.map fun P => ((G P).map (oVal ε A φ)).sum).sum := by
    induction L with
    | nil => rfl
    | cons P L ih => simp [ih]
  rw [h₂]
  congr 1
  refine List.map_congr_left fun P hP => loopTerms_spec ε A φ his _ (hl P hP) fun o ho => ?_
  have : o ∈ rs.map some := by
    rw [← hrs]
    exact List.mem_flatMap.mpr ⟨P, hP, ho⟩
  obtain ⟨r, -, hr⟩ := List.mem_map.mp this
  exact ⟨r, hr.symm⟩

/-! ### The loop word -/

/-- The propagators after the replacements of a contraction pattern. -/
private noncomputable def patS (φ : ℕ → Fin 4) (P : List (ℕ × ℕ)) (S : Fin 5 → M4) (n : Fin 5) :
    M4 :=
  match P.lookup (n : ℕ) with
  | some i => gammaE (φ i)
  | none => S n

/-- The factor in the place of a propagator. -/
private def sel (P : List (ℕ × ℕ)) (n q : ℕ) : Fac :=
  match P.lookup n with
  | some i => .idx i
  | none => .prop 0 (-1) (9 + q)

private theorem facs_ofFn (P : List (ℕ × ℕ)) (v q : Fin 5 → ℕ) :
    facs P 0 (List.ofFn v) (List.ofFn q) =
      [.idx (v 0), sel P 0 (q 0), .idx (v 1), sel P 1 (q 1), .idx (v 2), sel P 2 (q 2),
        .idx (v 3), sel P 3 (q 3), .idx (v 4), sel P 4 (q 4)] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem facs_trace (A : ℕ → M2) (φ : ℕ → Fin 4) (P : List (ℕ × ℕ)) (v q : Fin 5 → ℕ) :
    trace ((facs P 0 (List.ofFn v) (List.ofFn q)).map (facM A φ)).prod =
      loopWord (fun n => gammaE (φ (v n)))
        (patS φ P fun n => 1 + ((-1 : ℤ) : ℂ) • offM (A (9 + q n))) := by
  have hs (n : Fin 5) : facM A φ (sel P n (q n)) =
      patS φ P (fun n => 1 + ((-1 : ℤ) : ℂ) • offM (A (9 + q n))) n := by
    unfold sel patS
    cases P.lookup (n : ℕ) <;> rfl
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  have hi (n : ℕ) : facM A φ (.idx n) = gammaE (φ n) := rfl
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    at h0 h1 h2 h3 h4
  rw [facs_ofFn]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h0, h1, h2, h3,
    h4, hi, loopWord, Matrix.mul_assoc]

private theorem vertIds_ofFn : ∀ (σ : Fin 6) (j : Fin 4),
    vertIds σ j = List.ofFn fun n : Fin 5 => (vertIds σ j).getD n 0 := by decide +kernel

private theorem lineIds_ofFn : ∀ (σ : Fin 6) (j : Fin 4),
    lineIds σ j = List.ofFn fun n : Fin 5 => (loopLine σ j n : ℕ) := by decide +kernel

private theorem vertIds_lt : ∀ (σ : Fin 6) (j : Fin 4) (n : Fin 5),
    (vertIds σ j).getD n 0 < 5 := by decide +kernel

private theorem vertex_ids {T : Type} (F : Fin 4 → T) (φ : ℕ → Fin 4) (σ : Fin 6) (j : Fin 4)
    (n : Fin 5) :
    Fin.insertNth (α := fun _ => T) j.succ (F (φ 4))
      ![F (φ 3), F (![φ 0, φ 1, φ 2] (sdTracePhotonOrder σ 0)),
        F (![φ 0, φ 1, φ 2] (sdTracePhotonOrder σ 1)),
        F (![φ 0, φ 1, φ 2] (sdTracePhotonOrder σ 2))] n = F (φ ((vertIds σ j).getD n 0)) := by
  fin_cases σ <;> fin_cases j <;> fin_cases n <;> rfl

/-! ### The contraction patterns -/

private theorem patterns_mem : ∀ n : Fin 3, ∀ P ∈ patterns n, ∀ k : Fin 5,
    ∀ i ∈ P.lookup (k : ℕ), i < 7 := by decide +kernel

private theorem ioi : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} ∧ Finset.Ioi (1 : Fin 5) = {2, 3, 4} ∧
    Finset.Ioi (2 : Fin 5) = {3, 4} ∧ Finset.Ioi (3 : Fin 5) = {4} ∧
    Finset.Ioi (4 : Fin 5) = ∅ := by decide +kernel

private theorem sum_pairs (W : Fin 5 → Fin 5 → ℂ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, W i j =
      ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)].map
        fun p => W p.1 p.2).sum := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi
  simp only [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp [add_assoc]

private theorem sum_quads (W : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ) :
    (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ h ∈ Finset.Ioi i, ∑ l ∈ Finset.Ioi h,
      if h ≠ j ∧ l ≠ j then W i j h l else 0) =
      ([(1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3), (0, 2, 3, 4), (0, 3, 2, 4), (0, 4, 2, 3),
        (0, 1, 3, 4), (0, 3, 1, 4), (0, 4, 1, 3), (0, 1, 2, 4), (0, 2, 1, 4), (0, 4, 1, 2),
        (0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)].map
        fun p => W p.1 p.2.1 p.2.2.1 p.2.2.2).sum := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi
  simp only [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp [h1, h2, h3, h4]
  ring

private theorem upd₂ (φ : ℕ → Fin 4) (S : Fin 5 → M4) {i j : Fin 5} (h : i ≠ j) (ν : Fin 4) :
    Function.update (Function.update S i (gammaE ν)) j (gammaE ν) =
      patS (Function.update φ 5 ν) [((i : ℕ), 5), ((j : ℕ), 5)] S := by
  funext n
  have hv (a b : Fin 5) : ((a : ℕ) == (b : ℕ)) = decide (a = b) := by
    simp [Fin.ext_iff, BEq.beq]
  by_cases hj : n = j <;> by_cases hi : n = i <;>
    simp_all [patS, List.lookup]

private theorem upd₄ (φ : ℕ → Fin 4) (S : Fin 5 → M4) {i j h l : Fin 5}
    (hd : i ≠ j ∧ i ≠ h ∧ i ≠ l ∧ j ≠ h ∧ j ≠ l ∧ h ≠ l) (ν τ : Fin 4) :
    Function.update (Function.update (Function.update (Function.update S
        i (gammaE ν)) j (gammaE ν)) h (gammaE τ)) l (gammaE τ) =
      patS (Function.update (Function.update φ 6 τ) 5 ν)
        [((i : ℕ), 5), ((j : ℕ), 5), ((h : ℕ), 6), ((l : ℕ), 6)] S := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  funext n
  have hv (a b : Fin 5) : ((a : ℕ) == (b : ℕ)) = decide (a = b) := by
    simp [Fin.ext_iff, BEq.beq]
  by_cases hi : n = i
  · subst hi; simp [patS, List.lookup, *]
  by_cases hj : n = j
  · subst hj; simp [patS, List.lookup, Ne.symm, *]
  by_cases hh : n = h
  · subst hh; simp [patS, List.lookup, Ne.symm, *]
  by_cases hl : n = l
  · subst hl; simp [patS, List.lookup, Ne.symm, *]
  simp [patS, List.lookup, *]

/-- The three degrees as sums over the patterns, for arbitrary propagators. -/
private theorem loopNum₂_patterns (H S : Fin 5 → M4) (φ : ℕ → Fin 4) :
    loopNum₂ H S = ((patterns 1).map fun P =>
      ∑ ν, loopWord H (patS (Function.update φ 5 ν) P S)).sum := by
  rw [loopNum₂, sum_pairs fun i j => ∑ ν : Fin 4,
    loopWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν))]
  have hp : patterns 1 = ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
      (3, 4)] : List (Fin 5 × Fin 5)).map fun p => [((p.1 : ℕ), 5), ((p.2 : ℕ), 5)] := by
    decide +kernel
  rw [hp, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hd : p.1 ≠ p.2 := by revert p; decide
  simp only [Function.comp_apply, upd₂ φ S hd]

private theorem loopNum₄_patterns (H S : Fin 5 → M4) (φ : ℕ → Fin 4) :
    loopNum₄ H S = ((patterns 2).map fun P =>
      ∑ τ, ∑ ν, loopWord H (patS (Function.update (Function.update φ 6 τ) 5 ν) P S)).sum := by
  rw [loopNum₄, sum_quads fun i j h l => ∑ ν : Fin 4, ∑ τ : Fin 4,
    loopWord H (Function.update (Function.update (Function.update (Function.update S
      i (gammaE ν)) j (gammaE ν)) h (gammaE τ)) l (gammaE τ))]
  have hp : patterns 2 = ([(1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3), (0, 2, 3, 4), (0, 3, 2, 4),
      (0, 4, 2, 3), (0, 1, 3, 4), (0, 3, 1, 4), (0, 4, 1, 3), (0, 1, 2, 4), (0, 2, 1, 4),
      (0, 4, 1, 2), (0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)] :
        List (Fin 5 × Fin 5 × Fin 5 × Fin 5)).map
      fun p => [((p.1 : ℕ), 5), ((p.2.1 : ℕ), 5), ((p.2.2.1 : ℕ), 6), ((p.2.2.2 : ℕ), 6)] := by
    decide +kernel
  rw [hp, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hd : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧
      p.2.2.1 ≠ p.2.2.2 := by revert p; decide +kernel
  simp only [Function.comp_apply]
  rw [Finset.sum_comm]
  simp only [upd₄ φ S hd]

/-- **The closed loop as a sum of chiral words.** -/
theorem partWords : PartWords := by
  intro σ j n l h k₁ k₃ x y ε φ
  set A := vecE k₁ k₃ x y with hA
  let v (n : Fin 5) : ℕ := (vertIds σ j).getD n 0
  let S (i : Fin 5) : M4 := loopNumerator k₁ k₃ x y (loopLine σ j i)
  let H : Fin 5 → M4 := loopVertex σ j ![φ 0, φ 1, φ 2] (φ 3) (φ 4)
  have hH (ψ : ℕ → Fin 4) (hψ : ∀ i < 5, ψ i = φ i) : (fun n => gammaE (ψ (v n))) = H := by
    funext n
    rw [hψ _ (vertIds_lt σ j n)]
    exact (vertex_ids gammaE φ σ j n).symm
  have hS : (fun n => 1 + ((-1 : ℤ) : ℂ) • offM (A (9 + (loopLine σ j n : ℕ)))) = S := by
    funext n
    have hq (q : Fin 3) : A (9 + (q : ℕ)) = blk (lineE k₁ k₃ x y q) := by
      fin_cases q <;> rfl
    have hN (q : Fin 3) : loopNumerator k₁ k₃ x y q = numE 1 (castE (lineE k₁ k₃ x y q)) := rfl
    simp only [S, hq, hN, numE, slashE_off]
    simp [sub_eq_add_neg]
  have hT (P : List (ℕ × ℕ)) (ψ : ℕ → Fin 4) (hψ : ∀ i < 5, ψ i = φ i) :
      trace ((facs P 0 (vertIds σ j) (lineIds σ j)).map (facM A ψ)).prod =
        loopWord H (patS ψ P S) := by
    rw [vertIds_ofFn, lineIds_ofFn, facs_trace, hS, hH ψ hψ]
  have hok : ∀ P ∈ patterns n, ∀ x ∈ facs P 0 (vertIds σ j) (lineIds σ j), okF x := by
    intro P hP x hx
    have hs (k : Fin 5) (q : ℕ) : okF (sel P k q) := by
      have := patterns_mem n P hP k
      unfold sel
      cases ho : P.lookup (k : ℕ) with
      | none => exact (by omega : 7 ≤ 9 + q)
      | some i => exact this i ho
    have hv (k : Fin 5) : okF (.idx (v k)) := (vertIds_lt σ j k).trans (by omega)
    rw [vertIds_ofFn, lineIds_ofFn, facs_ofFn] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hv 0, hs 0 _, hv 1, hs 1 _, hv 2, hs 2 _, hv 3, hs 3 _, hv 4, hs 4 _]
  have h5 (ψ : ℕ → Fin 4) (ν : Fin 4) (i : ℕ) (hi : i < 5) : Function.update ψ 5 ν i = ψ i :=
    Function.update_of_ne (by omega) _ _
  have h6 (ψ : ℕ → Fin 4) (ν : Fin 4) (i : ℕ) (hi : i < 5) : Function.update ψ 6 ν i = ψ i :=
    Function.update_of_ne (by omega) _ _
  match n, h, hok with
  | 0, h, hok =>
    have e := loopSum_spec (n := 0) h ε A φ (is := []) rfl (by simp) hok
    have hp : patterns 0 = [[]] := rfl
    rw [e, hp, List.map_singleton, List.sum_singleton, sumOver, hT [] φ fun _ _ => rfl]
    rfl
  | 1, h, hok =>
    have e := loopSum_spec (n := 1) h ε A φ (is := [5]) rfl (by simp) hok
    simp only [e, sumOver, hT _ _ (h5 φ _)]
    exact loopNum₂_patterns H S φ
  | 2, h, hok =>
    have e := loopSum_spec (n := 2) h ε A φ (is := [5, 6]) rfl (by simp) hok
    simp only [e, sumOver, hT _ _ fun i hi => (h5 _ _ i hi).trans (h6 φ _ i hi)]
    exact loopNum₄_patterns H S φ

end QED.TotalProof.Lbl.Tr

end
