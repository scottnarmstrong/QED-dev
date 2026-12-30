/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Rows
import QED.FourLoop.GroupV.Path.FormC.Records

/-!
# Soundness of insertion and merge certificates

A certified row and its proposed value differ by a function tending to zero
as the dimension tends to four, outside a finite set of path parameters.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Pol2 ev py)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

theorem near_eq {f g : Fn} (h : Gen toFour fun d z => f d z = g d z) : Near f g := by
  refine h.genZ.mono fun z _ _ hh => tendsto_const_nhds.congr' ?_
  filter_upwards [hh] with d hd
  rw [hd, sub_self]

theorem Near.trans {f g u : Fn} (h : Near f g) (i : Near g u) : Near f u := by
  refine (h.and i).mono fun z _ _ hh => ?_
  have ht := hh.1.add hh.2
  rw [add_zero] at ht
  exact ht.congr fun d => by abel

theorem near_sum {α : Type} (ts : List α) (f g : α → Fn)
    (h : ∀ t ∈ ts, Near (f t) (g t)) : Near (sumFn f ts) (sumFn g ts) := by
  induction ts with
  | nil => exact near_eq (gen_true fun _ _ => rfl)
  | cons t ts ih =>
    refine ((h t List.mem_cons_self).and
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))).mono fun z _ _ hh => ?_
    have ht := hh.1.add hh.2
    rw [add_zero] at ht
    refine ht.congr fun d => ?_
    simp only [sumFn, List.map_cons, List.sum_cons]
    abel

theorem sum_perm {α : Type} {xs ys : List α} (f : α → Fn) (h : xs.Perm ys) :
    sumFn f xs = sumFn f ys := by
  funext d z
  exact (h.map _).sum_eq

theorem sum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Fn) :
    sumFn f (xs.map g) = sumFn (fun x => f (g x)) xs := by
  funext d z
  exact congrArg List.sum (List.map_map ..)

theorem sum_flat {α β : Type} (xs : List α) (g : α → List β) (f : β → Fn) :
    sumFn f (xs.flatMap g) = sumFn (fun x => sumFn f (g x)) xs := by
  funext d z
  simp only [sumFn, List.map_flatMap, flat_sum]

theorem convert_ratio {A : Bank} {D C W : Den} (hf : D.fits C W = true)
    (hw : W.good A = true) (x : Pol2) :
    Gen toFour fun d z => ratio A x D d z = ratio A (C.pol A * x) W d z := by
  refine (den_ne hw).mono fun d z hn => ?_
  simp only [ratio, ← fits_pol A hf, atDZ, map_mul] at *
  rw [mul_comm _ (ev _ _ (C.pol A)), mul_div_mul_left _ _ (right_ne_zero_of_mul hn)]

theorem ratio_mul (A : Bank) (D E : Den) (x y : Pol2) :
    ratio A x D * ratio A y E = ratio A (x * y) (D.times E) := by
  funext d z
  simp only [ratio, Pi.mul_apply, times_pol, atDZ, map_mul, div_mul_div_comm]

/-- An accepted upper replacement has vanishing error on the original integral. -/
theorem up_near (arith : Arithmetic) {A : Bank} {K : Den} {a : Link} (h : a.up A K = true) :
    Near (a.src.val A) (ratio A a.out.pol K * integral a.src.key) := by
  simp only [Link.up, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hd⟩, _⟩, hf⟩, hq⟩, he⟩ := h
  have hc := arith.equal_sound (arith.num_reads _ _)
    (arith.scale_reads A _ (arith.num_reads _ _)) he
  refine (vanish hs hd hq hc).trans (near_eq ?_)
  exact (convert_ratio hf hd a.out.pol).mono fun d z ht =>
    congrArg (fun x => x * integral a.src.key d z) ht.symm

theorem Cell.weaken {A : Bank} {r s : ℕ} {b : Cell} (h : b.ok A r = true) (le : s ≤ r) :
    b.ok A s = true := by
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨h.1.1, by have := h.1.2; omega⟩, h.2⟩

/-- An accepted lower replacement has vanishing error after upper multiplication. -/
theorem cell_near (arith : Arithmetic) {A : Bank} {K : Den} {b : Cell} (hk : K.good A = true)
    (h : b.ok A K.pole = true) (a : Num) :
    Near (ratio A a.pol K * b.src.val A)
      (Pair.val A ⟨b.src.key, K.times b.H, a, b.out⟩) := by
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, _⟩, hd⟩, hf⟩, hq⟩, he⟩ := h
  have hc := arith.equal_sound (arith.scale_reads A _ (arith.num_reads _ _))
    (arith.num_reads _ _) he
  have hx := dvd_mul_of_dvd_right hc a.pol
  rw [mul_sub] at hx
  rw [Term.val, ← mul_assoc, Term.coeff]
  refine Near.trans (g := ratio A (a.pol * (b.gap.pol A * b.src.num.pol)) (K.times b.H) *
    integral b.src.key) ?_ (vanish hs (times_good hk hd) (by
      rw [times_pole, ← add_assoc]; exact hq) hx)
  rw [← ratio_mul]
  exact near_eq ((convert_ratio hf hd b.src.num.pol).mono fun d z ht => by
    simp only [Pi.mul_apply, ht])

theorem mul_list_sum {α : Type} (xs : List α) (a : ℂ) (f : α → ℂ) :
    a * (xs.map f).sum = (xs.map fun x => a * f x).sum := by
  induction xs <;> simp [mul_add, *]

theorem line_near (arith : Arithmetic) {A : Bank} {K : Den} {l : Line} (h : l.Valid A K) :
    Near (l.a.src.val A) (sumFn (Pair.val A) (l.pairs K)) := by
  have hk := h.upper
  simp only [Link.up, Bool.and_eq_true] at hk
  refine (up_near arith h.upper).trans ?_
  let f (b : Cell) := ratio A l.a.out.pol K * b.src.val A
  refine Near.trans (g := sumFn f l.cells) (near_eq ?_) ?_
  · refine h.known.mono fun d z ht => ?_
    simp only [value, sumFn, List.map_map, Function.comp_def] at ht
    simp only [Pi.mul_apply, ht, sumFn, f]
    exact mul_list_sum l.cells _ _
  · rw [Line.pairs, sum_map]
    exact near_sum _ _ _ fun b hb => cell_near arith hk.1.1.1.2 (h.lower b hb) _

theorem join_ratio {α : Type} (A : Bank) (D : Den) (v : Fn) (xs : List α)
    (f : α → Fn) (p : α → Pol2)
    (h : ∀ a ∈ xs, Gen toFour fun d z => f a d z = ratio A (p a) D d z * v d z) :
    Gen toFour fun d z => sumFn f xs d z = ratio A (xs.map p).sum D d z * v d z := by
  induction xs with
  | nil => exact gen_true fun d z => by simp [sumFn, ratio, atDZ]
  | cons a xs ih =>
    refine ((h a List.mem_cons_self).and
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))).mono fun d z ha => ?_
    rw [sumFn, List.map_cons, List.sum_cons, ha.1, ← sumFn, ha.2]
    simp only [List.map_cons, List.sum_cons, ratio, atDZ, map_add, add_div, add_mul]

theorem shared_near {A : Bank} {u : Dot} (h : u.Shared A) :
    Near (sumFn (Pair.val A) u.pairs) (u.dst.val A) := by
  let p (t : Num × Num) := t.1.pol * t.2.pol
  rw [Dot.pairs, sum_map]
  refine Near.trans (g := ratio A (u.xy.map p).sum u.dst.den * integral u.dst.key) ?_
    (vanish h.label h.good h.depth h.identity)
  exact near_eq (join_ratio A _ (integral u.dst.key) _ _ p fun _ _ =>
    gen_true fun _ _ => rfl)

theorem dot_near (arith : Arithmetic) {A : Bank} {u : Dot} (h : u.ok A = true) :
    Near (sumFn (Pair.val A) u.pairs) (u.dst.val A) := by
  simp only [Dot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hd⟩, hq⟩, he⟩ := h
  let p (t : Num × Num) := t.1.pol * t.2.pol
  have h₁ := total_reads u.xy (fun t => Code.mul u.g (t.1.read u.g) (t.2.read u.g))
    p (fun t _ => arith.mul_reads (arith.num_reads _ _) (arith.num_reads _ _))
  exact shared_near ⟨hs, hd, hq, arith.equal_sound h₁ (arith.num_reads _ _) he⟩

theorem part_near (arith : Arithmetic) {A : Bank} {s : Part} (h : s.Valid A) :
    Near (value A s.input) (value A s.output) := by
  unfold value Part.input Part.output
  rw [sum_map, sum_map]
  refine Near.trans (g := sumFn (Pair.val A) (s.lines.flatMap (Line.pairs s.K))) ?_ ?_
  · rw [sum_flat]
    exact near_sum _ _ _ fun l hl => line_near arith (h.sources l hl)
  · rw [sum_perm _ h.cover, sum_flat]
    exact near_sum _ _ _ fun t ht =>
      (h.tests t ht).elim (dot_near arith) shared_near

def mergedPol (A : Bank) (xs : List (Term × Den)) : Pol2 :=
  (xs.map fun x => x.2.pol A * x.1.num.pol).sum

theorem merge_sum {A : Bank} {m : Merge} {xs : List (Term × Den)}
    (hw : m.W.good A = true) (ht : m.links A xs = true) :
    Gen toFour fun d z => value A (xs.map Prod.fst) d z =
      (ratio A (mergedPol A xs) m.W * integral m.key) d z := by
  simp only [Merge.links, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rw [value, sum_map]
  refine join_ratio A m.W (integral m.key) xs _ (fun t => t.2.pol A * t.1.num.pol) ?_
  intro t h
  obtain ⟨⟨hk, _⟩, hf⟩ := ht t h
  refine (convert_ratio hf hw t.1.num.pol).mono fun d z he => ?_
  simp only [Term.val, Pi.mul_apply, Term.coeff, he, hk]

theorem merge_reads (arith : Arithmetic) (A : Bank) (m : Merge) (xs : List (Term × Den)) :
    Reads m.g (m.code A xs) (mergedPol A xs) :=
  total_reads xs _ _ fun t _ => arith.scale_reads A t.2 (arith.num_reads _ _)

theorem merge_near (arith : Arithmetic) {A : Bank} {m : Merge} (h : m.ok A = true) :
    Near (value A (m.lhs.map Prod.fst)) (value A (m.rhs.map Prod.fst)) := by
  simp only [Merge.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hw⟩, hq⟩, hl⟩, hr⟩, he⟩ := h
  have hc := arith.equal_sound (merge_reads arith A m m.lhs) (merge_reads arith A m m.rhs) he
  exact (near_eq (merge_sum hw hl)).trans ((vanish hs hw hq hc).trans
    (near_eq ((merge_sum hw hr).mono fun _ _ ht => ht.symm)))

/-- The checked side and proposed term sum have vanishing difference. -/
theorem certified_near (arith : Arithmetic) {A : Bank} {S : Side} {ts : List Term}
    (h : Certified A S ts) :
    Near (sideVal S) (value A ts) := by
  obtain ⟨r, hr⟩ := h
  refine (near_eq hr.origin).trans (Near.trans
    (g := value A (r.parts.flatMap Part.output)) ?_ ?_)
  · unfold value
    rw [sum_flat, sum_flat]
    exact near_sum _ _ _ fun s hs => part_near arith (hr.parts s hs)
  · unfold value
    rw [sum_perm _ hr.inserted, sum_perm _ hr.proposed, sum_flat, sum_flat]
    exact near_sum _ _ _ fun m hm => merge_near arith (hr.tests m hm)

end

end QED.FourLoop.GroupV.Path.FormC

end
