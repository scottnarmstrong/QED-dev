/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceContract
public import QED.FourLoop.SetOneD.ElectronForm
public import QED.FourLoop.SetOneD.ValueUnits

/-!
# The trace of a closed loop as a combination of scalar products of its lines

`rawTable l` computes, for a word `l`, a list of integer coefficients and of products of scalar
products of the lines. `word_trace` proves that this list gives the trace of the closed loop at
electron mass one, contracted over all polarizations. `agrees l` compares the list with a table in
which like terms are combined; it is evaluated by the kernel.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.QuenchedLoop.Trace
noncomputable section
open Matrix Complex QED.Algebra.DiracTrace QED.Dirac
open QED.ChainProof.RepsIntBB (slashC dotC denC numC epC)
open QED.PowerCounting
open QED.PowerCounting.Plane (point)
open QED.FourLoop.Turn QED.FourLoop.QuenchedLoop.Euclid
open QED.FourLoop.QuenchedLoop.Electron

/-! ### Scalar products -/

/-- A product of scalar products. -/
def evalPairs (G : ℕ → ℕ → ℂ) (P : List (ℕ × ℕ)) : ℂ := (P.map fun p => G p.1 p.2).prod

/-- A combination of products of scalar products. -/
def evalTable (G : ℕ → ℕ → ℂ) (T : List (ℤ × List (ℕ × ℕ))) : ℂ :=
  (T.map fun t => (t.1 : ℂ) * evalPairs G t.2).sum

/-- The trace of a product of slashes, in scalar products; `s` bounds the length. -/
def pairs : ℕ → List ℕ → List (ℤ × List (ℕ × ℕ))
  | _, [] => [(4, [])]
  | 0, _ :: _ => []
  | s+1, a :: w => (List.range w.length).flatMap fun k => (pairs s (w.eraseIdx k)).map fun t =>
      (if k % 2 = 0 then -t.1 else t.1, (a, w.getD k 0) :: t.2)

theorem evalTable_append (G : ℕ → ℕ → ℂ) (S T : List (ℤ × List (ℕ × ℕ))) :
    evalTable G (S ++ T) = evalTable G S + evalTable G T := by
  simp [evalTable]

theorem evalTable_flatMap {γ : Type*} (G : ℕ → ℕ → ℂ) (T : List γ)
    (f : γ → List (ℤ × List (ℕ × ℕ))) :
    evalTable G (T.flatMap f) = (T.map fun t => evalTable G (f t)).sum := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.flatMap_cons, evalTable_append, ih, List.map_cons, List.sum_cons]

theorem evalTable_scale (G : ℕ → ℕ → ℂ) (c : ℤ) (T : List (ℤ × List (ℕ × ℕ))) :
    evalTable G (T.map fun t => (c * t.1, t.2)) = c * evalTable G T := by
  induction T with
  | nil => simp [evalTable]
  | cons t T ih =>
    simp only [evalTable, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem sum_range_list (f : ℕ → ℂ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem pairs_sound (v : ℕ → CVec) (s : ℕ) (w : List ℕ) (h : w.length ≤ s) :
    (slashProd (w.map v)).trace = evalTable (fun i j => dotV (v i) (v j)) (pairs s w) := by
  induction s generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
    simp [slashProd, pairs, evalTable, evalPairs]
  | succ s ih =>
    cases w with
    | nil => simp [slashProd, pairs, evalTable, evalPairs]
    | cons a w =>
      rw [List.map_cons, trace_slashProd_cons, pairs, evalTable_flatMap, sum_range_list,
        ← Fin.sum_univ_eq_sum_range (fun k => evalTable (fun i j => dotV (v i) (v j))
          ((pairs s (w.eraseIdx k)).map fun t =>
            (if k % 2 = 0 then -t.1 else t.1, (a, w.getD k 0) :: t.2))),
        ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun k => ?_
      have hk : (k : ℕ) < w.length := by simpa using k.isLt
      have hw : (w.eraseIdx k).length ≤ s := by
        rw [List.length_eraseIdx_of_lt hk]
        rw [List.length_cons] at h
        omega
      have e1 : (w.map v).get k = v (w.getD k 0) := by
        simp [List.getElem?_eq_getElem hk]
      rw [e1, List.eraseIdx_map, ih _ hw]
      simp only [finCongr_apply, Fin.val_cast]
      generalize pairs s (w.eraseIdx k) = T
      have hs : (-1 : ℂ) ^ (k : ℕ) = if (k : ℕ) % 2 = 0 then 1 else -1 := by
        split_ifs with hp
        · exact (Nat.even_iff.mpr hp).neg_one_pow
        · exact (Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp hp)).neg_one_pow
      rw [hs]
      induction T with
      | nil => simp [evalTable]
      | cons t T iT =>
        simp only [evalTable, evalPairs, List.map_cons, List.sum_cons, List.prod_cons,
          List.map_map, mul_add, neg_add] at iT ⊢
        rw [iT]
        congr 1
        split_ifs <;> push_cast <;> ring

/-! ### Expansion of the lines -/

variable {m : ℕ}

/-- The product of the vertices `bs`, each followed by the numerator of its line; the first line has
the number `i`. -/
def chainProd (ν : Fin m → Fin 4) (v : ℕ → CVec) : List (List (Atom m)) → ℕ → Mat
  | [], _ => 1
  | b :: bs, i => slashProd (b.map (Atom.vec ν v)) * (1 - slashV (v i)) * chainProd ν v bs (i+1)

/-- The expansion of `chainProd`. -/
def expand : List (List (Atom m)) → ℕ → List (ℤ × List (Atom m))
  | [], _ => [(1, [])]
  | b :: bs, i => (expand bs (i+1)).flatMap fun t => [(t.1, b ++ t.2), (-t.1, b ++ .line i :: t.2)]

theorem expand_sound (ν : Fin m → Fin 4) (v : ℕ → CVec) (bs : List (List (Atom m))) (i : ℕ) :
    chainProd ν v bs i = value (Atom.vec ν v) (expand bs i) := by
  induction bs generalizing i with
  | nil => simp [chainProd, expand, value, slashProd]
  | cons b bs ih =>
    rw [chainProd, ih, expand]
    generalize expand bs (i+1) = T
    induction T with
    | nil => simp [value]
    | cons t T iT =>
      rw [List.flatMap_cons, value_append, ← iT]
      simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_append, slashProd_append, slashProd, Matrix.mul_add, Matrix.mul_smul, Atom.vec,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub, Int.cast_neg,
        neg_smul]
      abel

theorem expand_closed (bs : List (List (Atom m))) (h : Closed bs.flatten) (i : ℕ) :
    ∀ t ∈ expand bs i, Closed t.2 := by
  have key : ∀ (bs : List (List (Atom m))) (i : ℕ), ∀ t ∈ expand bs i, ∀ j : Fin m,
      t.2.count (.ind j) = bs.flatten.count (.ind j) := by
    intro bs
    induction bs with
    | nil => intro i t ht j; rw [List.mem_singleton.mp ht]; rfl
    | cons b bs ih =>
      intro i t ht j
      rw [expand, List.mem_flatMap] at ht
      obtain ⟨u, hu, ht⟩ := ht
      have := ih (i+1) u hu j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [this]
  intro t ht j
  rw [key bs i t ht j]
  exact h j

/-! ### The words -/

variable {n : ℕ}

/-- The factors of a vertex: the index `0` is that of the external photons. -/
def vertex : Letter n → List (Atom (n+1))
  | .leg => [.ind 0]
  | .light i => [.ind i.succ]
  | .mass => []

/-- The vertices of the closed loop. -/
def vertices (l : List (Letter n)) : List (List (Atom (n+1))) := [.ind 0] :: l.map vertex

/-- The trace of the closed loop in scalar products of its lines, without combining like terms. -/
def rawTable (l : List (Letter n)) : List (ℤ × List (ℕ × ℕ)) :=
  (expand (vertices l) 0).flatMap fun t => (closeAll (n+1) t.2).flatMap fun u =>
    (pairs u.2.length u.2).map fun p => (t.1 * u.1 * p.1, p.2)

/-- The momentum of the line `i` in the matrices. -/
def turned (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) (i : ℕ) : CVec :=
  point (turnPlane I) 0 (lineAfter x k q (l.take i))

/-- The denominator of the line `i`. -/
def den (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) (i : ℕ) : ℝ :=
  sq4 (lineAfter x k q (l.take i)) + 1

theorem line_unit (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) (i : ℕ) :
    euclidLine 1 (lineAfter x k q (l.take i)) =
      ((den x k q l i : ℂ))⁻¹ • (1 - slashV (turned x k q l i)) := by
  rw [euclidLine, epC, denC_euclid, numC, den]
  simp only [one_pow, ofReal_one, one_smul]
  rfl

theorem vertex_prod (a : Fin 4) (ν : Fin n → Fin 4) (v : ℕ → CVec) (b : Letter n) :
    letterMatrixAt a ν b = slashProd ((vertex b).map (Atom.vec (Fin.cons a ν) v)) := by
  cases b <;> simp [letterMatrixAt, vertex, slashProd, Atom.vec, gamma_eq_slashV]

theorem product_chain (a : Fin 4) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (w l done : List (Letter n)) (h : w = done ++ l) :
    wordProductAt a 1 x k q ν done l =
      (∏ j ∈ Finset.range l.length, ((den x k q w (done.length + 1 + j) : ℂ))⁻¹) •
        chainProd (Fin.cons a ν) (turned x k q w) (l.map vertex) (done.length + 1) := by
  induction l generalizing done with
  | nil => simp [wordProductAt, chainProd]
  | cons b l ih =>
    have h1 : w.take (done.length + 1) = done ++ [b] := by
      rw [h, List.take_append, List.take_of_length_le (by omega)]
      simp
    have h2 := ih (done ++ [b]) (by rw [h]; simp)
    rw [show (done ++ [b]).length = done.length + 1 by simp] at h2
    have h3 := line_unit x k q w (done.length + 1)
    rw [h1] at h3
    rw [wordProductAt, h2, h3, vertex_prod a ν (turned x k q w), List.map_cons,
      chainProd, List.length_cons, Finset.prod_range_succ']
    simp only [add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 2
    exact Finset.prod_congr rfl fun j _ => by rw [show done.length + 1 + 1 + j =
      done.length + 1 + (j + 1) by ring]

/-- **The trace of a closed loop** at electron mass one, contracted over all polarizations. -/
theorem word_trace (l : List (Letter n)) (h : Closed (vertices l).flatten) (x k : Vec)
    (q : Fin n → Vec) :
    ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 x k q l =
      (∏ j ∈ Finset.range (l.length + 1), ((den x k q l j : ℂ))⁻¹) *
        evalTable (fun i j => dotV (turned x k q l i) (turned x k q l j)) (rawTable l) := by
  set v := turned x k q l
  set D := ∏ j ∈ Finset.range (l.length + 1), ((den x k q l j : ℂ))⁻¹
  have e1 (a : Fin 4) (ν : Fin n → Fin 4) : gamma a * euclidLine 1 (lineAfter x k q []) *
      wordProductAt a 1 x k q ν [] l = D • chainProd (Fin.cons a ν) v (vertices l) 0 := by
    have h0 := line_unit x k q l 0
    rw [List.take_zero] at h0
    rw [product_chain a x k q ν l l [] rfl, h0, vertices, chainProd]
    simp only [D, Finset.prod_range_succ' _ l.length, List.length_nil, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.map_cons, List.map_nil, slashProd,
      Atom.vec, Fin.cons_zero, ← gamma_eq_slashV, Matrix.mul_one]
    congr 1
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [add_comm]
  have e2 : ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 x k q l =
      D * (∑ ν : Fin (n+1) → Fin 4, (∏ i, sign (ν i)) • chainProd ν v (vertices l) 0).trace := by
    rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, Matrix.trace_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [wordTraceAt, Matrix.trace_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show (Fin.consEquiv fun _ : Fin (n+1) => Fin 4) (a, ν) = Fin.cons a ν from rfl,
      e1, Matrix.trace_smul, Matrix.trace_smul, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sign, smul_eq_mul]
    ring
  rw [e2]
  congr 1
  have e3 : ∑ ν : Fin (n+1) → Fin 4, (∏ i, sign (ν i)) • chainProd ν v (vertices l) 0 =
      ((expand (vertices l) 0).map fun t => (t.1 : ℂ) • value v (closeAll (n+1) t.2)).sum := by
    simp only [expand_sound]
    have hc := expand_closed (vertices l) h 0
    generalize expand (vertices l) 0 = T at hc ⊢
    induction T with
    | nil => simp [value]
    | cons t T ih =>
      rw [List.map_cons, List.sum_cons, ← ih fun u hu => hc u (List.mem_cons_of_mem _ hu),
        ← closeAll_sound (n+1) t.2 (hc t List.mem_cons_self) v, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [value, List.map_cons, List.sum_cons, smul_add, smul_comm]
      rfl
  rw [e3, rawTable, evalTable_flatMap]
  clear e1 e2 e3 h
  have e4 (c : ℤ) (T : List (ℤ × List ℕ)) : ((c : ℂ) • value v T).trace =
      evalTable (fun i j => dotV (v i) (v j)) (T.flatMap fun u =>
        (pairs u.2.length u.2).map fun p => (c * u.1 * p.1, p.2)) := by
    induction T with
    | nil => simp [value, evalTable]
    | cons u T ih =>
      rw [List.flatMap_cons, evalTable_append, ← ih, evalTable_scale, ← pairs_sound v _ _ le_rfl]
      simp only [value, List.map_cons, List.sum_cons, smul_add, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
      push_cast
      ring
  induction expand (vertices l) 0 with
  | nil => simp
  | cons t T ih => rw [List.map_cons, List.sum_cons, Matrix.trace_add, ih, e4, List.map_cons,
      List.sum_cons]

/-! ### Comparison with a table -/

/-- A pair in increasing order. -/
def ordered (p : ℕ × ℕ) : ℕ × ℕ := if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Insertion into a list of pairs ordered by their first entries. -/
def place (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | a :: P => if p.1 ≤ a.1 then p :: a :: P else a :: place p P

/-- A product of scalar products in a normal form. -/
def normal : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: P => place (ordered p) (normal P)

/-- Subtraction of a term from a table. -/
def remove (t : ℤ × List (ℕ × ℕ)) : List (ℤ × List (ℕ × ℕ)) → List (ℤ × List (ℕ × ℕ))
  | [] => [(-t.1, t.2)]
  | a :: T => if a.2 = t.2 then (a.1 - t.1, a.2) :: T else a :: remove t T

theorem normal_eval {G : ℕ → ℕ → ℂ} (hG : ∀ i j, G i j = G j i) (P : List (ℕ × ℕ)) :
    evalPairs G (normal P) = evalPairs G P := by
  have h1 (p : ℕ × ℕ) (P : List (ℕ × ℕ)) :
      evalPairs G (place p P) = G p.1 p.2 * evalPairs G P := by
    induction P with
    | nil => simp [place, evalPairs]
    | cons a P ih =>
      rw [place]
      split_ifs
      · simp [evalPairs]
      · simp only [evalPairs, List.map_cons, List.prod_cons] at ih ⊢
        rw [ih]
        ring
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [normal, h1, ih, ordered]
    split_ifs
    · simp [evalPairs]
    · simp [evalPairs, hG p.2]

theorem remove_eval (G : ℕ → ℕ → ℂ) (t : ℤ × List (ℕ × ℕ)) (T : List (ℤ × List (ℕ × ℕ))) :
    evalTable G (remove t T) = evalTable G T - t.1 * evalPairs G t.2 := by
  induction T with
  | nil => simp [remove, evalTable]
  | cons a T ih =>
    rw [remove]
    split_ifs with h
    · simp only [evalTable, List.map_cons, List.sum_cons, h]
      push_cast
      ring
    · simp only [evalTable, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- Whether two combinations agree after normalizing the products and combining like terms. -/
def agrees (S T : List (ℤ × List (ℕ × ℕ))) : Bool :=
  (S.foldl (fun T t => remove (t.1, normal t.2) T) T).all fun t => t.1 = 0

theorem agrees_eval {G : ℕ → ℕ → ℂ} (hG : ∀ i j, G i j = G j i)
    {S T : List (ℤ × List (ℕ × ℕ))} (h : agrees S T = true) : evalTable G S = evalTable G T := by
  have h1 : ∀ T, evalTable G (S.foldl (fun T t => remove (t.1, normal t.2) T) T) =
      evalTable G T - evalTable G S := by
    clear h
    induction S with
    | nil => intro T; simp [evalTable]
    | cons t S ih =>
      intro T
      rw [List.foldl_cons, ih, remove_eval, normal_eval hG]
      simp only [evalTable, List.map_cons, List.sum_cons]
      ring
  have h2 : ∀ T : List (ℤ × List (ℕ × ℕ)), T.all (fun t => t.1 = 0) = true →
      evalTable G T = 0 := by
    intro T hT
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    have : t.1 = 0 := by simpa using List.all_eq_true.mp hT t ht
    simp [this]
  have := (h1 T).symm.trans (h2 _ h)
  exact (sub_eq_zero.mp this).symm

/-- The table of a word with two photons, with the constant of `TraceStatement`. -/
def target (l : List (Letter 2)) : List (ℤ × List (ℕ × ℕ)) :=
  (traceTable l).map fun r => (-4 * r.1, r.2.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))

end
end QED.FourLoop.QuenchedLoop.Trace
end
