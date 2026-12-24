/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRFastTree
import Mathlib.Data.List.GetD
import QED.ThreeLoopE.SetEThmRVan

/-!
# A fast check of the cancellation on a ray

`rayVF` replaces `rayV`. It reads the numerators of a class once: the order of every monomial is
tested, and the monomials of order `0` go into a binary tree, which collects equal monomials.
Products of polynomials are compared with the same tree.
The orders of the atoms are read from a table that is evaluated once per ray.
The tree is ordered by a hash, a hit is confirmed by equality of the exponents, and the soundness
`rayV_of_rayVF` uses no property of the hash.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR.Fast

/-! ### Definitions -/

/-- A search tree of monomials with coefficient lists; `k` is the hash. -/
inductive BT where
  | nil
  | nd (l : BT) (k : ℕ) (m : List ℕ) (c : List ℤ) (r : BT)

/-- Apply `f` to a tree whose first constructor is evaluated. -/
noncomputable def BT.strict {β : Type} (t : BT) (f : BT → β) : β :=
  BT.rec (motive := fun _ => β) (f .nil) (fun l k m c r _ _ => f (.nd l k m c r)) t

/-- Insert a monomial and collect. -/
noncomputable def BT.ins (k : ℕ) (m : List ℕ) (c : List ℤ) (t : BT) : BT :=
  BT.rec (motive := fun _ => BT) (.nd .nil k m c .nil) (fun l k' m' c' r il ir =>
    Bool.rec
      (Bool.rec (ir.strict fun u => .nd l k' m' c' u) (il.strict fun u => .nd u k' m' c' r)
        (Nat.blt k k'))
      (Bool.rec (ir.strict fun u => .nd l k' m' c' u) (.nd l k' m' (cadd c c') r)
        (decide (m = m'))) (Nat.beq k k')) t

/-- All coefficients vanish. -/
noncomputable def BT.zero (t : BT) : Bool :=
  BT.rec (motive := fun _ => Bool) true
    (fun _ _ _ c _ a b => (c.all fun x => x == 0) && (a && b)) t

/-- A hash of an exponent list. -/
noncomputable def hs (m : List ℕ) : ℕ :=
  Nat.mod (Nat.mul (List.rec (motive := fun _ => ℕ) 0 (fun a _ s => Nat.add a (Nat.mul 256 s)) m)
    11400714819323198485) 2305843009213693951

/-- Insert `s a q`, for a number `s` and a monomial `a`. -/
noncomputable def mulR (s : ℤ) (a : List ℕ × ℤ) (q : Poly) : BT → BT :=
  List.rec (motive := fun _ => BT → BT) (fun t => t) (fun b _ ih t => let m := ladd a.1 b.1
    ns (hs m) fun h => (BT.ins h m [s * (a.2 * b.2)] t).strict ih) q

/-- Insert `s p q`. -/
noncomputable def mulI (s : ℤ) (p q : Poly) : BT → BT :=
  List.rec (motive := fun _ => BT → BT) (fun t => t) (fun a _ ih t => (mulR s a q t).strict ih) p

/-- `p q = p' q'`. -/
noncomputable def peqF (p q p' q' : Poly) : Bool := (mulI (-1) p' q' (mulI 1 p q .nil)).zero

/-- The fast check of the representatives, from the atom `a` on. -/
noncomputable def repF (S : Data) (r : Ray) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun b _ ih a =>
    Nat.rec (motive := fun _ => Bool) (peq (S.lN r a) (S.lP r (S.at a).2))
      (fun b _ => b == a ||
        peqF (S.lN r a) (S.lP r (S.at b).2) (S.lN r b) (S.lP r (S.at a).2)) b && ih (a + 1)) l

/-- The fast check of equal leading parts of `U` and of the exponent. -/
noncomputable def sameF (S : Data) (r : Ray) (X Y : Term) : Bool :=
  let l := (X.ex.zip Y.ex).filter fun e => e.1 != e.2
  let p := exFrac S r (l.map Prod.fst ++ X.ex.drop Y.ex.length)
  let q := exFrac S r (l.map Prod.snd ++ Y.ex.drop X.ex.length)
  peq (S.lP r X.u) (S.lP r Y.u) && peqF p.1 q.2 q.1 p.2

/-- Apply `f` to an evaluated table. -/
noncomputable def Tab.strict {β : Type} (t : Tab ℤ) : (Tab ℤ → β) → β :=
  Tab.rec (motive := fun _ => (Tab ℤ → β) → β) (fun f => f .nil) (fun a _ _ il ir f =>
    is a fun a => il fun l => ir fun r => f (.nd a l r)) t

/-- The orders of the atoms on a ray. -/
noncomputable def tabO (S : Data) (r : Ray) : Tab ℤ :=
  Tab.of ((List.range S.atoms.length).map (S.oA r))

/-- The order of a monomial from the table; `b` is the order of the prefactor. -/
noncomputable def ordT (d : ℤ) (T : Tab ℤ) (b : ℤ) (m : List (ℕ × ℕ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) b
    (fun p _ s => Int.add (Int.mul (Int.ofNat p.2) (Tab.get d T p.1)) s) m

/-- Read a list of monomials: `none` if an order is negative; the monomials of order `0` are
inserted. -/
noncomputable def pass (r : Ray) (d : ℤ) (T : Tab ℤ) (b : ℤ)
    (l : List (List ℤ × List (ℕ × ℕ))) : BT → Option BT :=
  List.rec (motive := fun _ => BT → Option BT) (fun t => some t) (fun q _ ih t =>
    is (ordT d T b q.2) fun o => Int.rec (motive := fun _ => Option BT)
      (fun n => Nat.rec (motive := fun _ => Option BT)
        (fc (symM r q.2) fun m => ns (hs m) fun h => (BT.ins h m q.1 t).strict ih)
        (fun _ _ => ih t) n) (fun _ => none) o) l

/-- All monomials of order `-k` of the terms of a class, for the table `T` of the orders. -/
noncomputable def passes (S : Data) (r : Ray) (k : ℕ) (d : ℤ) (T : Tab ℤ) (c : List ℕ) :
    Option BT → Option BT :=
  c.foldl fun t i => t.bind fun t => is (idot S.nu r.v - 2 * r.oP.getD (S.tm i).u 0 + k) fun b =>
    pass r d T b (S.tm i).num t

/-- The fast check of a class at order `-k`. -/
noncomputable def classF (S : Data) (r : Ray) (k : ℕ) (d : ℤ) (T : Tab ℤ) (c : List ℕ) : Bool :=
  match passes S r k d T c (some BT.nil) with
  | none => false
  | some .nil => true
  | some t => (c.all fun i => sameF S r (S.tm i) (S.tm (c.headD 0))) && t.zero

/-- **The fast check of (V) for one ray.** -/
noncomputable def rayVF (S : Data) (r : Ray) : Bool :=
  (r.rep.length == S.atoms.length) && (r.oN.length == S.atoms.length) &&
    ((List.range S.terms.length).all fun i => r.flat (S.tm i) || r.cls.any fun c => c.contains i) &&
    repF S r r.rep 0 &&
    (tabO S r).strict fun T => r.cls.all (classF S r 0 (S.oA r S.atoms.length) T)

/-! ### Collected coefficients -/

/-- The coefficients at the monomial `m`, mapped by `φ` and summed over a list. -/
def cf {γ : Type} (φ : γ → ℤ) (m : List ℕ) (l : List (List ℕ × γ)) : ℤ :=
  (l.map fun a => if a.1 = m then φ a.2 else 0).sum

/-- The coefficient of `d ^ k` at the monomial `m`, summed over a tree. -/
def BT.cf (k : ℕ) (m : List ℕ) : BT → ℤ
  | .nil => 0
  | .nd l _ m' c r => l.cf k m + (if m' = m then c.getD k 0 else 0) + r.cf k m

theorem getD_cadd (a b : List ℤ) (k : ℕ) : (cadd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a, b using cadd.induct generalizing k with
  | case1 a m b v ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
  | case2 v => simp [cadd]
  | case3 m h => cases m <;> simp [cadd]

theorem all_zero {c : List ℤ} : (c.all fun x => x == 0) = true ↔ ∀ k, c.getD k 0 = 0 := by
  rw [List.all_eq_true]
  refine ⟨fun h k => getD_prop (p := (· = 0)) (fun x hx => beq_iff_eq.1 (h x hx)) rfl k,
    fun h x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [← List.getD_eq_getElem _ 0 hk, h k]; rfl

theorem BT.strict_eq {β : Type} (t : BT) (f : BT → β) : t.strict f = f t := by cases t <;> rfl

theorem BT.ins_nd (h : ℕ) (m : List ℕ) (c : List ℤ) (l r : BT) (h' : ℕ) (m' : List ℕ)
    (c' : List ℤ) : (BT.nd l h' m' c' r).ins h m c = .nd (l.ins h m c) h' m' c' r ∨
      (BT.nd l h' m' c' r).ins h m c = .nd l h' m' c' (r.ins h m c) ∨
      m = m' ∧ (BT.nd l h' m' c' r).ins h m c = .nd l h' m' (cadd c c') r := by
  have e : (BT.nd l h' m' c' r).ins h m c = Bool.rec (motive := fun _ => BT)
    (Bool.rec (motive := fun _ => BT)
      ((r.ins h m c).strict fun u => .nd l h' m' c' u)
      ((l.ins h m c).strict fun u => .nd u h' m' c' r) (Nat.blt h h'))
    (Bool.rec (motive := fun _ => BT) ((r.ins h m c).strict fun u => .nd l h' m' c' u)
      (.nd l h' m' (cadd c c') r) (decide (m = m'))) (Nat.beq h h') := rfl
  rw [BT.strict_eq, BT.strict_eq] at e
  rw [e]
  cases Nat.beq h h'
  · cases Nat.blt h h'
    exacts [.inr (.inl rfl), .inl rfl]
  · by_cases hm : m = m'
    · exact .inr (.inr ⟨hm, by rw [decide_eq_true hm]⟩)
    · exact .inr (.inl (by rw [decide_eq_false hm]))

theorem BT.cf_ins (k : ℕ) (m₀ : List ℕ) (h : ℕ) (m : List ℕ) (c : List ℤ) (t : BT) :
    (t.ins h m c).cf k m₀ = t.cf k m₀ + if m = m₀ then c.getD k 0 else 0 := by
  induction t with
  | nil => exact (add_zero _).trans rfl
  | nd l h' m' c' r il ir =>
    rcases BT.ins_nd h m c l r h' m' c' with e | e | ⟨rfl, e⟩ <;> rw [e] <;> simp only [BT.cf]
    · rw [il]; ring
    · rw [ir]; ring
    · rw [getD_cadd]; split_ifs <;> ring

theorem BT.ins_ne_nil (h : ℕ) (m : List ℕ) (c : List ℤ) (t : BT) : t.ins h m c ≠ .nil := by
  cases t with
  | nil => exact BT.noConfusion
  | nd l h' m' c' r =>
    rcases BT.ins_nd h m c l r h' m' c' with e | e | ⟨_, e⟩ <;> rw [e] <;> exact BT.noConfusion

theorem BT.cf_zero {t : BT} (h : t.zero = true) (k : ℕ) (m : List ℕ) : t.cf k m = 0 := by
  induction t with
  | nil => rfl
  | nd l _ m' c r il ir =>
    change ((c.all fun x => x == 0) && (l.zero && r.zero)) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [BT.cf, il h.2.1, ir h.2.2, all_zero.1 h.1 k, ite_self, add_zero, add_zero]

/-! ### The collected list of the landed check -/

variable {γ : Type} {add : γ → γ → γ} {φ : γ → ℤ}

theorem cf_append (φ : γ → ℤ) (m : List ℕ) (l l' : List (List ℕ × γ)) :
    cf φ m (l ++ l') = cf φ m l + cf φ m l' := by simp [cf]

theorem cf_cons (φ : γ → ℤ) (m : List ℕ) (a : List ℕ × γ) (l : List (List ℕ × γ)) :
    cf φ m (a :: l) = (if a.1 = m then φ a.2 else 0) + cf φ m l := by simp [cf]

theorem ins_spec (hφ : ∀ a b, φ (add a b) = φ a + φ b) (m : List ℕ) (c : γ) (l : List (List ℕ × γ))
    (hl : (l.map Prod.fst).Nodup) : ((ins add m c l).map Prod.fst).Nodup ∧
      (∀ x ∈ (ins add m c l).map Prod.fst, x = m ∨ x ∈ l.map Prod.fst) ∧
      ∀ m₀, cf φ m₀ (ins add m c l) = (if m = m₀ then φ c else 0) + cf φ m₀ l := by
  induction l with
  | nil => exact ⟨by simp [ins], by simp [ins], fun m₀ => cf_cons φ m₀ (m, c) []⟩
  | cons a l ih =>
    have e : ins add m c (a :: l) = if m = a.1 then (m, add c a.2) :: l else
      fc (ins add m c l) fun u => a :: u := rfl
    rw [List.map_cons, List.nodup_cons] at hl
    obtain ⟨h1, h2, h3⟩ := ih hl.2
    rw [e, fc_eq]
    by_cases hm : m = a.1
    · rw [ite_eq_left hm]
      refine ⟨by rw [List.map_cons, List.nodup_cons, hm]; exact hl, fun x hx =>
        (List.mem_cons.1 hx).imp id (List.mem_cons_of_mem _), fun m₀ => ?_⟩
      rw [cf_cons, cf_cons, hφ, ← hm]; split_ifs <;> ring
    · rw [ite_eq_right hm]
      refine ⟨List.nodup_cons.2 ⟨fun h => ?_, h1⟩, fun x hx => ?_, fun m₀ => ?_⟩
      · exact (h2 _ h).elim (fun h => hm h.symm) hl.1
      · rcases List.mem_cons.1 hx with h | h
        · exact .inr (h ▸ List.mem_cons_self)
        · exact (h2 _ h).imp id (List.mem_cons_of_mem _)
      · rw [cf_cons, cf_cons, h3]; ring

theorem colS_spec (hφ : ∀ a b, φ (add a b) = φ a + φ b) (l : List (List ℕ × γ)) :
    ∀ t : List (List ℕ × γ), (t.map Prod.fst).Nodup → ((colS add l t).map Prod.fst).Nodup ∧
      ∀ m, cf φ m (colS add l t) = cf φ m l + cf φ m t := by
  induction l with
  | nil => exact fun t ht => ⟨ht, fun m => by simp [colS, cf]⟩
  | cons a l ih =>
    intro t ht
    have e : colS add (a :: l) t = fc (ins add a.1 a.2 t) (colS add l) := rfl
    obtain ⟨h1, -, h2⟩ := ins_spec hφ a.1 a.2 t ht
    rw [e, fc_eq]
    exact ⟨(ih _ h1).1, fun m => by rw [(ih _ h1).2, h2, cf_cons]; ring⟩

theorem cf_nodup {a : List ℕ × γ} {l : List (List ℕ × γ)}
    (hl : (l.map Prod.fst).Nodup) (ha : a ∈ l) : cf φ a.1 l = φ a.2 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have h0 : ∀ m ∉ l.map Prod.fst, cf φ m l = 0 := fun m hm => List.sum_eq_zero fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have h : b.1 ≠ m := fun h => hm (h ▸ List.mem_map_of_mem hb)
      exact ite_eq_right h
    rw [cf_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [ite_eq_left rfl, h0 _ hl.1, add_zero]
    · have h : b.1 ≠ a.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem ha)
      rw [ite_eq_right h, zero_add, ih hl.2 ha]

/-- **If all sums of coefficients vanish, then all collected coefficients vanish.** -/
theorem colB_zero (hφ : ∀ a b, φ (add a b) = φ a + φ b) {l : List (List ℕ × γ)}
    (h : ∀ m, cf φ m l = 0) : ∀ a ∈ colB add l, φ a.2 = 0 := by
  have hf : ∀ (p : List ℕ → Bool) m, cf φ m (l.filter fun a => p a.1) = 0 := fun p m => by
    have : cf φ m (l.filter fun a => p a.1) = if p m then cf φ m l else 0 := by
      clear h
      induction l with
      | nil => simp [cf]
      | cons a l ih =>
        rw [List.filter_cons, cf_cons]
        by_cases hm : a.1 = m
        · subst hm; cases hp : p a.1 <;> simp [hp, cf_cons, ih]
        · cases hp : p a.1 <;> simp [cf_cons, ih, hm]
    rw [this, h, ite_self]
  intro a ha
  obtain ⟨j, -, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨h1, h2⟩ := colS_spec hφ _ [] List.nodup_nil
  rw [← cf_nodup (φ := φ) h1 ha, h2, hf fun m => m.foldr (fun a s => a + 7 * s) 0 %
    (l.length / 32 + 1) == j]
  rfl

/-! ### Products of polynomials -/

theorem mulR_spec (s : ℤ) (a : List ℕ × ℤ) (m : List ℕ) (q : Poly) : ∀ t : BT,
    (mulR s a q t).cf 0 m =
      t.cf 0 m + s * cf id m (q.map fun b => (ladd a.1 b.1, a.2 * b.2)) := by
  induction q with
  | nil => intro t; simp [mulR, cf]
  | cons b q ih =>
    intro t
    change (ns (hs (ladd a.1 b.1)) fun h =>
      (BT.ins h (ladd a.1 b.1) [s * (a.2 * b.2)] t).strict (mulR s a q)).cf 0 m = _
    rw [ns_eq, BT.strict_eq, ih, BT.cf_ins, List.map_cons, cf_cons]
    simp only [List.getD_cons_zero, id]; split_ifs <;> ring

theorem mulI_spec (s : ℤ) (m : List ℕ) (p q : Poly) : ∀ t : BT,
    (mulI s p q t).cf 0 m = t.cf 0 m + s * cf id m (pmul p q) := by
  induction p with
  | nil => intro t; simp [mulI, pmul, cf]
  | cons a p ih =>
    intro t
    change ((mulR s a q t).strict (mulI s p q)).cf 0 m = _
    have e : pmul (a :: p) q = (q.map fun b => (ladd a.1 b.1, a.2 * b.2)) ++ pmul p q := rfl
    rw [BT.strict_eq, ih, mulR_spec, e, cf_append]; ring

/-- **The fast comparison of products is sound.** -/
theorem peq_of_peqF {p q p' q' : Poly} (h : peqF p q p' q' = true) :
    peq (pmul p q) (pmul p' q') = true := by
  refine List.all_eq_true.2 fun a ha => beq_iff_eq.2 (colB_zero (φ := id) (fun _ _ => rfl)
    (fun m => ?_) a ha)
  have h1 := BT.cf_zero h 0 m
  rw [mulI_spec, mulI_spec] at h1
  have h2 : ∀ l : Poly, cf id m (pneg l) = -cf id m l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [show pneg (a :: l) = (a.1, -a.2) :: pneg l from rfl, cf_cons, cf_cons, ih]
      simp only [id]; split_ifs <;> ring
  rw [cf_append, h2]
  simp only [BT.cf] at h1; omega

theorem repOK_of_repF {S : Data} {r : Ray} (l : List ℕ) : ∀ a, repF S r l a = true →
    S.repOK r a l = true := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons b l ih =>
    intro a h
    replace h := (Bool.and_eq_true _ _).mp h
    cases b with
    | zero => exact (Bool.and_eq_true _ _).mpr ⟨h.1, ih _ h.2⟩
    | succ b =>
      refine (Bool.and_eq_true _ _).mpr ⟨?_, ih _ h.2⟩
      exact (Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp h.1).imp id peq_of_peqF)

theorem sameExp_of_sameF {S : Data} {r : Ray} {X Y : Term} (h : sameF S r X Y = true) :
    S.sameExp r X Y = true :=
  (Bool.and_eq_true _ _).mpr (((Bool.and_eq_true _ _).mp h).imp id peq_of_peqF)

/-! ### Soundness -/

/-- The tree `t` collects the list `l`. -/
def Col (l : List (List ℕ × List ℤ)) (t : BT) : Prop :=
  (∀ k m, t.cf k m = cf (·.getD k 0) m l) ∧ (t = .nil → l = [])

/-- The monomials of order `-k` of a term, in the leading atoms. -/
def critS (S : Data) (r : Ray) (k : ℕ) (X : Term) (l : List (List ℤ × List (ℕ × ℕ))) :
    List (List ℕ × List ℤ) :=
  (l.filter fun m => S.oM r X m.2 + k == 0).map fun m => (symM r m.2, m.1)

theorem Tab.strict_eq {β : Type} (t : Tab ℤ) : ∀ f : Tab ℤ → β, t.strict f = f t := by
  induction t with
  | nil => exact fun _ => rfl
  | nd a l r il ir =>
    intro f
    change is a (fun a => l.strict fun l => r.strict fun r => f (.nd a l r)) = _
    rw [is_eq, il, ir]

theorem get_tabO {S : Data} {r : Ray} (h : r.oN.length = S.atoms.length) (a : ℕ) :
    Tab.get (S.oA r S.atoms.length) (tabO S r) a = S.oA r a := by
  rw [tabO, Tab.get_of]
  by_cases ha : a < S.atoms.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ha)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using ha)]
    simp only [Data.oA, Data.at]
    rw [List.getD_eq_default _ _ h.le, List.getD_eq_default _ _ le_rfl,
      List.getD_eq_default _ _ (h.trans_le (not_lt.1 ha)), List.getD_eq_default _ _ (not_lt.1 ha)]

theorem ordT_eq {S : Data} {r : Ray} {d : ℤ} {T : Tab ℤ} (h : ∀ a, Tab.get d T a = S.oA r a)
    (k : ℕ) (X : Term) (m : List (ℕ × ℕ)) :
    ordT d T (idot S.nu r.v - 2 * r.oP.getD X.u 0 + k) m = S.oM r X m + k := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    change (p.2 : ℤ) * Tab.get d T p.1 + ordT d T _ m = (p.2 : ℤ) * S.oA r p.1 + S.oM r X m + k
    rw [ih, h, add_assoc]

theorem pass_spec {S : Data} {r : Ray} {k : ℕ} {X : Term} {d b : ℤ} {T : Tab ℤ}
    (hT : ∀ m, ordT d T b m = S.oM r X m + k) (l : List (List ℤ × List (ℕ × ℕ))) :
    ∀ {L : List (List ℕ × List ℤ)} {t t' : BT}, Col L t → pass r d T b l t = some t' →
      (∀ q ∈ l, 0 ≤ S.oM r X q.2 + k) ∧ Col (L ++ critS S r k X l) t' := by
  induction l with
  | nil =>
    rintro L t t' hL h
    obtain rfl : t = t' := Option.some.inj h
    simpa [critS] using hL
  | cons q l ih =>
    intro L t t' hL h
    change is (ordT d T b q.2) (fun o => Int.rec (motive := fun _ => Option BT)
      (fun n => Nat.rec (motive := fun _ => Option BT)
        (fc (symM r q.2) fun m => ns (hs m) fun h => (BT.ins h m q.1 t).strict (pass r d T b l))
        (fun _ _ => pass r d T b l t) n) (fun _ => none) o) = some t' at h
    rw [is_eq, hT] at h
    rcases ho : S.oM r X q.2 + k with (_ | n) | n <;> rw [ho] at h
    · change fc (symM r q.2) (fun m => ns (hs m) fun h =>
        (BT.ins h m q.1 t).strict (pass r d T b l)) = some t' at h
      rw [fc_eq, ns_eq, BT.strict_eq] at h
      obtain ⟨h1, h2⟩ := ih (L := L ++ [(symM r q.2, q.1)]) ⟨fun j m => by
        rw [BT.cf_ins, hL.1, cf_append, cf_cons]; simp [cf],
        fun h => (BT.ins_ne_nil _ _ _ _ h).elim⟩ h
      refine ⟨List.forall_mem_cons.2 ⟨ho.ge, h1⟩, ?_⟩
      have e : critS S r k X (q :: l) = (symM r q.2, q.1) :: critS S r k X l := by
        have h0 : S.oM r X q.2 + k = 0 := ho
        rw [critS, List.filter_cons, h0]; rfl
      rw [e, List.append_cons]; exact h2
    · obtain ⟨h1, h2⟩ := ih hL h
      refine ⟨List.forall_mem_cons.2 ⟨by rw [ho]; exact Int.natCast_nonneg _, h1⟩, ?_⟩
      have e : critS S r k X (q :: l) = critS S r k X l := by
        rw [critS, List.filter_cons, ite_eq_right (by rw [ho]; simp; omega)]; rfl
      rw [e]; exact h2
    · cases h

theorem passes_spec {S : Data} {r : Ray} {k : ℕ} {d : ℤ} {T : Tab ℤ}
    (hT : ∀ a, Tab.get d T a = S.oA r a) (c : List ℕ) :
    ∀ {L : List (List ℕ × List ℤ)} {t t' : BT}, Col L t →
      passes S r k d T c (some t) = some t' →
      (∀ i ∈ c, ∀ m ∈ (S.tm i).num, 0 ≤ S.oM r (S.tm i) m.2 + k) ∧
        Col (L ++ c.flatMap fun i => critS S r k (S.tm i) (S.tm i).num) t' := by
  induction c with
  | nil =>
    intro L t t' hL h
    obtain rfl : t = t' := Option.some.inj h
    simpa using hL
  | cons i c ih =>
    intro L t t' hL h
    change passes S r k d T c (is _ fun b => pass r d T b (S.tm i).num t) = _ at h
    rw [is_eq] at h
    cases h' : pass r d T (idot S.nu r.v - 2 * r.oP.getD (S.tm i).u 0 + k) (S.tm i).num t with
    | none =>
      have h0 : ∀ c : List ℕ, passes S r k d T c none = none := fun c => by
        induction c with
        | nil => rfl
        | cons i c ih => exact ih
      rw [h', h0] at h; cases h
    | some u =>
      rw [h'] at h
      obtain ⟨h1, h2⟩ := pass_spec (ordT_eq hT k _) _ hL h'
      obtain ⟨h3, h4⟩ := ih h2 h
      exact ⟨List.forall_mem_cons.2 ⟨h1, h3⟩, by rwa [List.flatMap_cons, ← List.append_assoc]⟩

/-- **The fast check of a class is sound.** -/
theorem classOK_of_classF {S : Data} {r : Ray} {k : ℕ} {d : ℤ} {T : Tab ℤ}
    (hT : ∀ a, Tab.get d T a = S.oA r a) {c : List ℕ} (h : classF S r k d T c = true) :
    S.classOK r k c = true ∧ ∀ i ∈ c, ∀ m ∈ (S.tm i).num, 0 ≤ S.oM r (S.tm i) m.2 + k := by
  rw [classF] at h
  cases h' : passes S r k d T c (some BT.nil) with
  | none => rw [h'] at h; cases h
  | some t =>
    rw [h'] at h
    obtain ⟨h1, h2⟩ := passes_spec hT c (L := []) ⟨fun _ _ => rfl, fun _ => rfl⟩ h'
    refine ⟨?_, h1⟩
    rw [List.nil_append] at h2
    rw [Data.classOK, Bool.or_eq_true, Bool.and_eq_true]
    cases t with
    | nil =>
      refine .inl (List.all_eq_true.2 fun i hi => ?_)
      have := List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (h2.2 rfl) i hi)
      rw [Data.crit, this]; rfl
    | nd l h m d r' =>
      rw [Bool.and_eq_true] at h
      refine .inr
        ⟨List.all_eq_true.2 fun i hi => sameExp_of_sameF (List.all_eq_true.1 h.1 i hi), ?_⟩
      rw [List.map_flatMap]
      exact List.all_eq_true.2 fun a ha => all_zero.2 fun j => colB_zero (φ := (·.getD j 0))
        (fun a b => getD_cadd a b j) (fun m => (h2.1 j m).symm.trans (BT.cf_zero h.2 j m)) a ha

/-- **The fast check of (V) is sound.** -/
theorem rayV_of_rayVF {S : Data} {r : Ray} (h : rayVF S r = true) : S.rayV r = true := by
  simp only [rayVF, Tab.strict_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, beq_iff_eq (α := ℕ)] at h
  obtain ⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩ := h
  simp only [Data.rayV, beq_iff_eq (α := ℕ), Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  have h5 := fun c hc => classOK_of_classF (get_tabO h0) (h4 c hc)
  refine ⟨⟨⟨fun X hX => ?_, h1⟩, repOK_of_repF _ _ h3⟩, fun c hc => (h5 c hc).1⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hX
  have e : S.tm i = S.terms[i] := List.getD_eq_getElem _ _ hi
  rw [← e]
  refine (h2 i hi).imp id fun ⟨c, hc, hic⟩ m hm => ?_
  simpa using (h5 c hc).2 i hic m hm

end QED.ThreeLoopE.ThmR.Fast
