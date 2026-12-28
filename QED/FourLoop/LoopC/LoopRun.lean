/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopModel
public import QED.FourLoop.SetFour.TraceArgsRel
public import QED.FourLoop.SetFour.TraceCheck
public import QED.FourLoop.SetFour.TraceMassRun
public import QED.FourLoop.SetFour.TracePackEq
public import QED.FourLoop.SetFour.TraceReadBound

/-!
# Group IV(c): from a run of the trace program to the list of a trace

The numbers are those of the runs for the eight traces: the modulus `2 ^ N - 1` for an odd `N` above
`4608`, fields of `48` bits, the dimension and the lines `8` and `10` in the number, all other
variables in the key.

* `placeReader`: how the labels of the trace `k` are read;
* `PlaceFits`: the conditions on the entries of the lists, from the conclusions of `fits`;
* `eq_readPoly_of_packHom`: **equal packed values give equal polynomials**;
* `single_mul_placePoly`: the packed value of `placePoly`, times a number `u`, is the result of the
  steps for the packed data, with `u` in the start;
* `isPlace_of_model`: **the list for every real dimension**, if the steps for the packed data give
  the value of the lists.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceBlade.Code

namespace QED.FourLoop.LoopC

/-! ### The layout -/

/-- The keys of the variables. -/
def placeKey : Option (Fin 14) → ℕ := readKey (fun h : Fin 14 => h.val) 8 10

/-- The widths of the variables. -/
def placeWidth : Option (Fin 14) → ℕ := readWidth (fun h : Fin 14 => h.val) 48 8 192 10 1152

/-- The largest digits of a label of the trace `k`. -/
def placeC (k : Fin 8) (h : Fin 14) : ℕ := placeLow k h + 6

/-- **How the labels of the trace `k` are read.** -/
def placeReader (k : Fin 8) : TraceKernel.Read :=
  .mk (∑ t : Fin 14, if t.val = 8 ∨ t.val = 10 then 0 else placeC k t * 16 ^ t.val)
    (∑ t : Fin 14, if t.val = 8 ∨ t.val = 10 then 0 else 15 * 16 ^ t.val) 8 8 192 10 8 1152
    (placeA k)

/-- **The conditions on the entries**: the digits of each label are at most the largest ones, the
two packed lines have digits from `3` and `5` on, there are at most four powers of the dimension,
and the coefficients fit into the fields. -/
structure PlaceFits (k : Fin 8) (L : List (ℕ × List ℤ)) : Prop where
  digit : ∀ e ∈ L, ∀ h : Fin 14, dgt e.1 h ≤ placeC k h
  eight : ∀ e ∈ L, 3 ≤ dgt e.1 8
  ten : ∀ e ∈ L, 5 ≤ dgt e.1 10
  line : ∀ e ∈ L, TraceModel.lineSum e.1 ≤ placeA k
  length : ∀ e ∈ L, e.2.length ≤ 4
  size : ∀ j,
    (L.map fun e => |e.2.getD j 0| * 2 ^ (placeA k - TraceModel.lineSum e.1)).sum ≤ 2 ^ 47

/-- **The conclusions of `fits`** give the conditions, for the smallest digits `lo` and the largest
digits `up`. -/
theorem placeFits_of_entries {k : Fin 8} {L : List (ℕ × List ℤ)} {lo up b : ℕ}
    (hlo : 3 ≤ lo / 16 ^ 8 % 16 ∧ 5 ≤ lo / 16 ^ 10 % 16)
    (hup : ∀ h : Fin 14, up / 16 ^ h.val % 16 ≤ placeC k h) (hb : b ≤ 2 ^ 47)
    (h1 : ∀ e ∈ L, FitsEntry (placeA k) lo up 3 e)
    (h2 : ∀ j, (L.map (cost (placeA k) j)).sum < (b : ℤ)) : PlaceFits k L where
  digit e he h := ((h1 e he).2.1 h (by omega)).2.trans (hup h)
  eight e he := hlo.1.trans ((h1 e he).2.1 8 (by norm_num)).1
  ten e he := hlo.2.trans ((h1 e he).2.1 10 (by norm_num)).1
  line e he := (h1 e he).2.2
  length e he := (h1 e he).1
  size j := (h2 j).le.trans (by exact_mod_cast hb : (b : ℤ) ≤ 2 ^ 47)

/-! ### The comparison -/

/-- The polynomial of the lists of the trace `k`. -/
noncomputable def placeRead (k : Fin 8) (L : List (ℕ × List ℤ)) : PolyZ :=
  readPoly (fun h : Fin 14 => h.val) (placeA k) (placeC k) (oneEntries L)

theorem placeC_box : ∀ k, placeC k 8 = 8 ∧ placeC k 10 = 8 ∧ ∀ h, placeC k h < 16 := by
  decide +kernel

/-- **Equal packed values give equal polynomials.** -/
theorem eq_readPoly_of_packHom {k : Fin 8} {N : ℕ} (hN : 4608 < N) (ho : Odd N) {T : PolyZ}
    (hT : T * (xz 8 * xz 9 * xz 10) = 2 * placeSum k) {L : List (ℕ × List ℤ)} (hL : PlaceFits k L)
    (h : packHom (2 ^ N - 1) placeKey placeWidth T =
      packHom (2 ^ N - 1) placeKey placeWidth (placeRead k L)) : T = placeRead k L := by
  obtain ⟨h1, h2⟩ := computed_bounds hT
  obtain ⟨c8, c10, c16⟩ := placeC_box k
  have hK : ∀ i : Option (Fin 14), i ∈ ({none, some 8, some 10}ᶜ : Finset (Option (Fin 14))) →
      boxT (kind i) < 16 := by decide +kernel
  refine eq_of_fields (B := 48) (K := {none, some 8, some 10}ᶜ) (pos := fun i => i.elim 0 Fin.val)
    (i₀ := none) (i₁ := some 8) (i₂ := some 10) (n₀ := 4) (n₁ := 6) (n₂ := 4) (c := 2 ^ 46)
    (c' := 2 ^ 47) ?_ (by decide) (by decide) (by decide) (compl_compl _) ?_ ?_ rfl rfl rfl
    (fun m hm => ?_) (fun m hm => ?_) h1
    (fun m => (abs_coeff_readPoly_le L m).trans (hL.size (m none))) (by norm_num) hN ho h
  · intro i hi j hj hij
    rcases i with _ | i
    · simp at hi
    rcases j with _ | j
    · simp at hj
    exact congrArg some (Fin.ext hij)
  · decide +kernel
  · decide +kernel
  · exact ⟨fun i hi => (h2 m hm i).trans_lt (hK i hi), (h2 m hm none).trans_lt (by decide),
      (h2 m hm (some 8)).trans_lt (by decide), (h2 m hm (some 10)).trans_lt (by decide)⟩
  · obtain ⟨⟨e, he, h3⟩, h4⟩ := readPoly_exp hL.length hm
    refine ⟨fun i hi => ?_, h4, ?_, ?_⟩
    · rcases i with _ | i
      · simp at hi
      · have := c16 i
        rw [h3]
        omega
    · have h5 : 3 ≤ dgt e.1 (8 : Fin 14).val := hL.eight e he
      rw [h3, c8]
      omega
    · have h5 : 5 ≤ dgt e.1 (10 : Fin 14).val := hL.ten e he
      rw [h3, c10]
      omega

/-- A label of the sum over the entries is the label of an entry. -/
theorem exists_entry {L : List (ℕ × List ℤ)} {κ : ℕ} (h : κ ∈ (oneEntries L).support) :
    ∃ e ∈ L, e.1 = κ := by
  by_contra h5
  push Not at h5
  refine Finsupp.mem_support_iff.1 h ?_
  have h6 : oneEntries L κ = (L.map fun e => Finsupp.single e.1 (poly e.2) κ).sum := by
    rw [oneEntries, ← Finsupp.applyAddHom_apply, map_list_sum, List.map_map]
    rfl
  rw [h6]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact Finsupp.single_eq_of_ne (h5 e he).symm

/-- **The comparison of the program gives the list for every real dimension.** The two sides of the
comparison contain the same power of `3`. -/
theorem isPlace_of_run {k : Fin 8} {N : ℕ} (hN : 4608 < N) (ho : Odd N) {T : PolyZ}
    (hT : T * (xz 8 * xz 9 * xz 10) = 2 * placeSum k) {L : List (ℕ × List ℤ)} (hL : PlaceFits k L)
    {u e : ℕ} (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e)
    (h : AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) *
        packHom (2 ^ N - 1) placeKey placeWidth T =
      (L.map fun e => AddMonoidAlgebra.single ((placeReader k).key e.1)
        ((u : ZMod (2 ^ N - 1)) * 2 ^ (placeReader k).pos e.1 *
          (((poly e.2).eval ((2 ^ 48 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    IsPlace k d (oneEntries L) := by
  obtain ⟨c8, c10, -⟩ := placeC_box k
  have h2 := packHom_readPoly (M := 2 ^ N - 1) (B := 48) (A := placeA k) (a₁ := 8) (a₂ := 10)
    (w₁ := 192) (w₂ := 1152) (c₁ := 8) (c₂ := 8) (t₁ := 8) (t₂ := 10) (C := placeC k)
    (pl := fun h : Fin 14 => h.val) Fin.val_injective (by decide) rfl rfl c8 c10 rfl rfl
    (L.map fun e => (e.1, poly e.2)) fun e he t => by
      obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
      exact hL.digit e h0 t
  have h3 : (((L.map fun e => (e.1, poly e.2)).map fun e => Finsupp.single e.1 e.2).sum :
      ℕ →₀ Polynomial ℤ) = oneEntries L := by
    rw [oneEntries, List.map_map]
    rfl
  rw [h3, List.map_map] at h2
  obtain ⟨v, hv⟩ := isUnit_three ho e
  have h4 : AddMonoidAlgebra.single (0 : ℕ) ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) *
      AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, hu, ← hv, Units.inv_mul]
    rfl
  have h5 := congrArg (AddMonoidAlgebra.single (0 : ℕ)
    ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) * ·) h
  simp only [← mul_assoc, h4, one_mul] at h5
  refine isPlace_of_eq hT (eq_readPoly_of_packHom hN ho hT hL (h5.trans (Eq.trans ?_ h2.symm)))
    (fun κ hκ => ?_) d
  · rw [← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    rw [Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, hu, ← hv, mul_assoc,
      ← mul_assoc, Units.inv_mul, one_mul]
    push_cast
    rfl
  · obtain ⟨e, he, rfl⟩ := exists_entry hκ
    exact ⟨hL.digit e he, hL.line e he⟩

/-! ### The packed data -/

section Pack

variable (N : ℕ)

/-- The ring map to the packed values. -/
noncomputable def placePack : PolyZ →+* AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ :=
  packHom (2 ^ N - 1) placeKey placeWidth

/-- The packed scalar products of the trace `k`. -/
noncomputable def placeGram (k : Fin 8) : Fin 5 → Fin 5 → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ :=
  packG (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) (gramI (placeFam k))

theorem placePack_none : placePack N (X none) = AddMonoidAlgebra.single 0 (2 ^ 48) := by
  rw [placePack, packHom_X]
  rfl

theorem placePack_gramP (k : Fin 8) (a b : Fin 5) :
    placePack N (gramP (placeFam k) a b) = placeGram N k a b := packHom_form15 _ _ _ _

theorem startL_scale {C : Type*} [CommRing C] (u : C) (c : CoefWord → C) :
    startL (fun s => u * c s) = (startL c).scale u := by
  have h : ∀ l : List CoefWord,
      ((l.map fun w => .single (codeP w.1) (.single 0 (4 * (u * c w)))).sum : Cols C) =
        u • (l.map fun w => .single (codeP w.1) (.single 0 (4 * c w))).sum := by
    intro l
    rw [List.smul_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    rw [Function.comp_apply, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      mul_left_comm u]
  rw [startL, h, startL, Quad.scale, smul_zero]

/-- **The packed value of the polynomial of the run**, times `u`: the steps for the packed data,
with `u` in the coefficients of the words. The factors `x` of the lines and the scalar products `e`
of the lines with the letters may be anything. -/
theorem single_mul_placePoly (k : Fin 8) (c : CoefWord → PolyZ)
    (u : ZMod (2 ^ N - 1)) (x : ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)
    (e : ℕ → ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ) :
    (({ placeData k (AddMonoidAlgebra.single 0 (2 ^ 48)) (placeGram N k) with x := x } :
        Data (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)).runC e (stepsP k)
      (startL fun s => AddMonoidAlgebra.single 0 u * placePack N (c s))).s3 0 0 =
      AddMonoidAlgebra.single 0 u * placePack N (placePoly k c) := by
  have hG : (fun a b => placePack N (gramP (placeFam k) a b)) = placeGram N k := by
    funext a b; exact placePack_gramP N k a b
  have h2 := map_runC (placePack N) (placeData k (X none) (gramP (placeFam k))) 0 (stepsP k)
    (startL c)
  rw [map_placeData, placePack_none, base_startL, hG] at h2
  rw [startL_scale, runC_scale,
    Bare.runC_eq _ x _ (fun i z => placePack N ((0 : ℕ → ℕ → PolyZ) i z)) (bare_stepsP k), h2]
  rfl

end Pack

/-- **The list of the trace `k` for every real dimension**, if the steps for the packed data give
the value of the lists. The coefficients `c` of the words are twice those of `placeSum`, without one
factor for each of the three lines of the closed loop. -/
theorem isPlace_of_model {k : Fin 8} {N : ℕ} (hN : 4608 < N) (ho : Odd N) {L : List (ℕ × List ℤ)}
    (hL : PlaceFits k L) {u e : ℕ} (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e)
    {c : CoefWord → PolyZ}
    (hc : ∀ w ∈ loopWords, c w * (xz 8 * xz 9 * xz 10) = 2 * coefP (placeFam k) w.2)
    {x : ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ}
    {y : ℕ → ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ} {P : AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ}
    (hP : (({ placeData k (AddMonoidAlgebra.single 0 (2 ^ 48)) (placeGram N k) with x := x } :
        Data (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)).runC y (stepsP k)
      (startL fun s => AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) * placePack N (c s))).s3 =
        .single 0 (.single 0 P))
    (h : P = (L.map fun e => AddMonoidAlgebra.single ((placeReader k).key e.1)
        ((u : ZMod (2 ^ N - 1)) * 2 ^ (placeReader k).pos e.1 *
          (((poly e.2).eval ((2 ^ 48 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    IsPlace k d (oneEntries L) := by
  refine isPlace_of_run hN ho (placePoly_mul k hc) hL hu ?_ d
  rw [← h, show packHom (2 ^ N - 1) placeKey placeWidth (placePoly k c) =
    placePack N (placePoly k c) from rfl, ← single_mul_placePoly, hP, Finsupp.single_eq_same,
    Finsupp.single_eq_same]

end QED.FourLoop.LoopC

end
