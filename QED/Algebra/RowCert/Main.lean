/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Sound
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Tactic.Ring

/-!
# Certificates by rows: the main theorem

The two sides of a reduction are given by blocks. A block is a number `g`, from which a polynomial
is read off, and a list of labels with polynomials `p_L`. The block stands for
`g(x, y) Σ p_L(x, y) I L`: blocks for the target with the common denominator, and a block with one
label and the polynomial `-1` for each master integral. Each piece of the certificate adds its own
blocks before its rows (`Cfg.part`). Labels with the value zero are left out.

`reduction`: if the pieces lead from the empty tree to the empty tree, then the sum of all blocks
is `y^E` times a combination of values with polynomial coefficients.
`reduction_family`: the polynomials in the remainder can be chosen for all values of the parameters
at once.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq)

/-! ### Definitions -/

/-- A polynomial with integer coefficients: a list of `(i, j, c)` for `c x^i y^j`. -/
abbrev Poly := List (Nat × Nat × Int)

/-- Labels with polynomials. -/
abbrev Side := List (Nat × Poly)

/-- The positive part of an integer. -/
noncomputable def posI (c : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun n => n) (fun _ => nat_lit 0) c

/-- The absolute value of the negative part of an integer. -/
noncomputable def negI (c : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun _ => nat_lit 0) (fun n => Nat.succ n) c

/-- The value at the large point of the polynomial with the coefficients `f c`. -/
noncomputable def Cfg.value (c : Cfg) (f : Int → Nat) (p : Poly) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0) (fun u _ ih => Nat.add (Nat.mul (f u.2.2)
    (Nat.mul (Nat.pow c.X u.1) (Nat.pow c.Y u.2.1))) ih) p

/-- The sum of the coefficients `f c`. -/
noncomputable def normP (f : Int → Nat) (p : Poly) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0) (fun u _ ih => Nat.add (f u.2.2) ih) p

/-- The number which is added at the label of the polynomial `p`; `y` is the number for the
multiplier of the block and `y'` the one for its negative. -/
noncomputable def Cfg.mulP (c : Cfg) (p : Poly) (y y' : Nat) : Nat :=
  Nat.add (mulp (c.value posI p) (normP posI p) y) (mulp (c.value negI p) (normP negI p) y')

/-- Adds the labels of a block to the tree, except those with the value zero. -/
noncomputable def Cfg.side (c : Cfg) (S : Sys) (y y' : Nat) (l : Side) : R → (R → Bool) → Bool :=
  List.rec (motive := fun _ => R → (R → Bool) → Bool) (fun t k => k t)
    (fun u _ ih t k => cif S.zero u.1 then ih t k
      else R.add u.1 (c.mulP u.2 y y') t fun t => ih t k) l

/-- Adds the blocks to the tree. -/
noncomputable def Cfg.sides (c : Cfg) (S : Sys) (l : List (Nat × Side)) : R → (R → Bool) → Bool :=
  List.rec (motive := fun _ => R → (R → Bool) → Bool) (fun t k => k t)
    (fun u _ ih t k => force (c.norm u.1) fun y =>
      c.side S y (Nat.sub c.M2 y) u.2 t fun t => ih t k) l

/-- The powers of `x` in the polynomials fit into the box. -/
def Box.sideOk (P : Box) (l : List (Nat × Side)) : Bool :=
  l.all fun b => b.2.all fun u => u.2.all fun v => Nat.ble (Nat.add P.D v.1) P.S

/-- The sum of the absolute values of the coefficients of a block. -/
noncomputable def normL (l : Side) : ℕ := (l.map fun u => normP posI u.2 + normP negI u.2).sum

/-- The sum of the absolute values of all coefficients. -/
noncomputable def normS (l : List (Nat × Side)) : ℕ := (l.map fun b => normL b.2).sum

/-- The number of rows. -/
noncomputable def rowsLen (r : List (List Row)) : ℕ :=
  List.rec (nat_lit 0) (fun b _ ih => Nat.add b.length ih) r

/-- **A piece with its blocks**: the blocks `l` and then the rows `r` lead from the residues `s` to
the residues `s'`. -/
noncomputable def Cfg.part (c : Cfg) (S : Sys) (l : List (Nat × Side)) (r : List (List Row))
    (s s' : R) : Bool :=
  c.sides S l s fun t => c.runs S r t fun t => c.same t s'

/-! ### Values -/

variable {K : Type*} [CommRing K]

/-- The value of a polynomial. -/
def Poly.eval (x y : K) (p : Poly) : K := (p.map fun u => (u.2.2 : K) * (x ^ u.1 * y ^ u.2.1)).sum

/-- The value of the blocks. -/
noncomputable def sidesVal (P : Box) (I : ℕ → K) (x y : K) (l : List (Nat × Side)) : K :=
  (l.map fun b => ev x y (P.pol b.1) * (b.2.map fun u => Poly.eval x y u.2 * I u.1).sum).sum

theorem posI_sub_negI : ∀ c : ℤ, (posI c : ℤ) - negI c = c
  | .ofNat n => by simp [posI, negI]
  | .negSucc n => by simp [posI, negI, Int.negSucc_eq]

/-- The polynomial with the coefficients `f c`. -/
noncomputable def polP (f : Int → Nat) (p : Poly) : Pol2 :=
  (p.map fun u => ((f u.2.2 : ℤ) : Pol2) * (px ^ u.1 * py ^ u.2.1)).sum

theorem ev_polP (x y : K) (p : Poly) :
    ev x y (polP posI p) - ev x y (polP negI p) = Poly.eval x y p := by
  induction p with
  | nil => simp [polP, Poly.eval]
  | cons u p ih =>
    have h : ((u.2.2 : ℤ) : K) = ((posI u.2.2 : ℤ) : K) - ((negI u.2.2 : ℤ) : K) := by
      rw [← Int.cast_sub, posI_sub_negI]
    simp only [polP, Poly.eval, List.map_cons, List.sum_cons, map_add, map_mul, map_pow, ev_px,
      ev_py, map_intCast] at ih ⊢
    rw [← ih, h]
    ring

theorem Op.py_pow (k n : ℕ) : Op (RowCert.py ^ n) 1 k := by
  induction n with
  | zero => simpa using Op.intCast 1 k
  | succ n ih => rw [pow_succ']; exact ((Op.py 0).mul ih).mono le_rfl (by omega)

theorem Op.zero (k : ℕ) : Op 0 0 k := by simpa using Op.intCast 0 k

theorem Op.polP (f : Int → Nat) {k : ℕ} : ∀ p : Poly, (∀ u ∈ p, u.1 ≤ k) →
    Op (RowCert.polP f p) (normP f p) k
  | [], _ => by simpa [RowCert.polP, normP] using Op.zero k
  | u :: p, h => by
    have h1 := ((Op.intCast (f u.2.2 : ℤ) 0).mul ((Op.px_pow u.1).mul (Op.py_pow 0 u.2.1))).mono
      (q' := f u.2.2) (k' := k) (by simp) (by have := h u List.mem_cons_self; omega)
    have h2 := Op.polP f p fun v hv => h v (List.mem_cons_of_mem _ hv)
    simpa [RowCert.polP, normP] using h1.add h2

theorem large_polP (P : Box) (f : Int → Nat) (p : Poly) :
    P.large (polP f p) = (P.cfg.value f p : ℤ) := by
  have hX : P.cfg.X = 2 ^ P.W := Nat.one_shiftLeft _
  have hY : P.cfg.Y = 2 ^ (P.W * P.S) := Nat.one_shiftLeft _
  induction p with
  | nil => simp [polP, Cfg.value]
  | cons u p ih =>
    have e : P.cfg.value f (u :: p) =
        f u.2.2 * (P.cfg.X ^ u.1 * P.cfg.Y ^ u.2.1) + P.cfg.value f p := rfl
    have e' : polP f (u :: p) = ((f u.2.2 : ℤ) : Pol2) * (px ^ u.1 * py ^ u.2.1) + polP f p := rfl
    rw [e, e', map_add, ih, hX, hY, map_mul, map_mul, map_pow, map_pow, map_intCast, Box.large,
      ev_px, ev_py]
    push_cast
    ring

theorem polP_eq_zero (P : Box) (f : Int → Nat) (p : Poly) (h : P.cfg.value f p = 0) :
    polP f p = 0 := by
  have hX : P.cfg.X = 2 ^ P.W := Nat.one_shiftLeft _
  have hY : P.cfg.Y = 2 ^ (P.W * P.S) := Nat.one_shiftLeft _
  induction p with
  | nil => rfl
  | cons u p ih =>
    have e : P.cfg.value f (u :: p) =
        f u.2.2 * (P.cfg.X ^ u.1 * P.cfg.Y ^ u.2.1) + P.cfg.value f p := rfl
    rw [e, Nat.add_eq_zero_iff, hX, hY] at h
    have h1 : f u.2.2 = 0 := by
      rcases Nat.mul_eq_zero.1 h.1 with h2 | h2
      · exact h2
      · exact absurd h2 (by positivity)
    have e' : polP f (u :: p) = ((f u.2.2 : ℤ) : Pol2) * (px ^ u.1 * py ^ u.2.1) + polP f p := rfl
    rw [e', h1, ih h.2]
    simp

/-! ### The start -/

variable {P : Box} {S : Sys} {G Q : ℕ → Prop} {I : ℕ → K} {x y : K}

/-- The largest tag of a multiplier. -/
def tagM : ℕ := 50331648

theorem mulP_sound (hP : P.ok = true) (g L : ℕ) (hL : Q L) (p : Poly)
    (hp : ∀ u ∈ p, P.D + u.1 ≤ P.S) (hn : normP posI p + normP negI p ≤ 2 ^ 36) :
    Stands P Q I x y ((normP posI p + normP negI p) * tagM) L
      (P.cfg.mulP p (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g))
      (ev x y (P.pol g) * (Poly.eval x y p * I L)) := by
  have hk : P.D + (P.S - P.D) ≤ P.S := by have := (Box.dims hP).2.2.2.2.1; omega
  have hd : ∀ u ∈ p, u.1 ≤ P.S - P.D := fun u hu => by have := hp u hu; omega
  have hy := IsMul.norm hP g
  obtain ⟨h1, h2⟩ := hy.mulp (Op.polP posI p hd) hk (by omega)
    (by rw [large_polP]) (polP_eq_zero P posI p)
  obtain ⟨h3, h4⟩ := hy.neg.mulp (Op.polP negI p hd) hk (by omega)
    (by rw [large_polP]) (polP_eq_zero P negI p)
  have ht : mulp (P.cfg.value posI p) (normP posI p) (P.cfg.norm g) % T64 +
      mulp (P.cfg.value negI p) (normP negI p) (P.cfg.M2 - P.cfg.norm g) % T64 < T64 := by
    rw [T64_eq] at *
    omega
  refine ⟨_, h1.add h3 ht, ?_, fun h => absurd hL h, ?_⟩
  · change (_ + _) % T64 ≤ _
    rw [tag_add ht, add_mul, tagM]
    exact add_le_add h2 h4
  · rw [map_add, map_mul, map_mul, map_neg, ← ev_polP]
    ring

theorem side_sound (hP : P.ok = true) (hz : ∀ L, G L → S.zero L = true → I L = 0) (g : ℕ)
    {k : R → Bool} : ∀ (l : Side) (n : ℕ) (t : R) (a : K),
    (∀ u ∈ l, (G u.1 ∧ Q u.1) ∧ ∀ v ∈ u.2, P.D + v.1 ≤ P.S) → normL l ≤ 2 ^ 36 →
    Rep (Stands P Q I x y n) t a → n + normL l * tagM < T64 →
    P.cfg.side S (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g) l t k = true → ∃ t', k t' = true ∧
      Rep (Stands P Q I x y (n + normL l * tagM)) t'
        (a + ev x y (P.pol g) * (l.map fun u => Poly.eval x y u.2 * I u.1).sum)
  | [], n, t, a, _, _, ht, _, h => ⟨t, h, by simpa [normL] using ht⟩
  | u :: l, n, t, a, hl, hn, ht, hT, h => by
    have e : normL (u :: l) = normP posI u.2 + normP negI u.2 + normL l := by simp [normL]
    rw [e] at hn hT ⊢
    rw [add_mul] at hT ⊢
    obtain ⟨⟨hG, hQ⟩, hd⟩ := hl u List.mem_cons_self
    have hl' := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    rw [show P.cfg.side S (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g) (u :: l) t k = _ from
      rec_eq (S.zero u.1) _ _] at h
    split_ifs at h with h0
    · obtain ⟨t', k1, k2⟩ := side_sound hP hz g l n t a hl' (by omega) ht (by omega) h
      refine ⟨t', k1, ?_⟩
      rw [List.map_cons, List.sum_cons, hz _ hG h0, mul_zero, zero_add]
      exact k2.mono fun _ _ _ hc => hc.mono (by omega)
    · rw [R.add_eq] at h
      have h1 := mulP_sound (I := I) (x := x) (y := y) hP g u.1 hQ u.2 hd (by omega)
      have h2 : Rep (Stands P Q I x y (n + (normP posI u.2 + normP negI u.2) * tagM)) _ _ :=
        ht.ins (R.side (hash u.1)) (h1.mono (Nat.le_add_left _ _))
          (fun w c hc => hc.add h1 (by omega)) fun k w c hc => hc.mono (Nat.le_add_right _ _)
      obtain ⟨t', k1, k2⟩ := side_sound hP hz g l _ _ _ hl' (by omega) h2 (by omega) h
      refine ⟨t', k1, ?_⟩
      rw [List.map_cons, List.sum_cons, ← Nat.add_assoc n, mul_add, ← add_assoc a]
      exact k2

theorem sides_sound (hP : P.ok = true) (hz : ∀ L, G L → S.zero L = true → I L = 0)
    {k : R → Bool} : ∀ (l : List (Nat × Side)) (n : ℕ) (t : R) (a : K),
    (∀ b ∈ l, ∀ u ∈ b.2, (G u.1 ∧ Q u.1) ∧ ∀ v ∈ u.2, P.D + v.1 ≤ P.S) → normS l ≤ 2 ^ 36 →
    Rep (Stands P Q I x y n) t a → n + normS l * tagM < T64 →
    P.cfg.sides S l t k = true → ∃ t', k t' = true ∧
      Rep (Stands P Q I x y (n + normS l * tagM)) t' (a + sidesVal P I x y l)
  | [], n, t, a, _, _, ht, _, h => ⟨t, h, by simpa [normS, sidesVal] using ht⟩
  | b :: l, n, t, a, hl, hn, ht, hT, h => by
    have e : normS (b :: l) = normL b.2 + normS l := by simp [normS]
    rw [e] at hn hT ⊢
    rw [add_mul] at hT ⊢
    have h' : force (P.cfg.norm b.1) (fun y => P.cfg.side S y (Nat.sub P.cfg.M2 y) b.2 t fun t =>
      P.cfg.sides S l t k) = true := h
    rw [force_eq] at h'
    obtain ⟨t', h1, h2⟩ := side_sound hP hz b.1 b.2 n t a (hl b List.mem_cons_self) (by omega) ht
      (by omega) h'
    obtain ⟨t'', k1, k2⟩ := sides_sound hP hz l _ t' _
      (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (by omega) h2 (by omega) h1
    refine ⟨t'', k1, ?_⟩
    rw [← Nat.add_assoc]
    convert k2 using 1
    simp only [sidesVal, List.map_cons, List.sum_cons]
    ring

theorem rowsLen_eq (r : List (List Row)) : rowsLen r = r.flatten.length := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    rw [List.flatten_cons, List.length_append, ← ih]
    rfl

/-- **Soundness of a piece with its blocks.** -/
theorem part_sound (hP : P.ok = true) (hF : S.Fits P G Q) (hS : S.Sound G I x y)
    {l : List (Nat × Side)} (hl : P.sideOk l = true) (hQ : ∀ b ∈ l, ∀ u ∈ b.2, G u.1 ∧ Q u.1)
    (hn : normS l ≤ 2 ^ 36) {r : List (List Row)}
    (hr : 2 ^ 62 + normS l * tagM + rowsLen r * capR < T64) {s s' : R} {a : K}
    (hs : State P Q I x y s a) (h : P.cfg.part S l r s s' = true) : ∃ b, State P Q I x y s' b ∧
      a + sidesVal P I x y l - b ∈ remGroup P.E Q I x y := by
  have hl' : ∀ b ∈ l, ∀ u ∈ b.2, (G u.1 ∧ Q u.1) ∧ ∀ v ∈ u.2, P.D + v.1 ≤ P.S :=
    fun b hb u hu => ⟨hQ b hb u hu, fun v hv => by
      simp only [Box.sideOk, List.all_eq_true] at hl
      exact Nat.le_of_ble_eq_true (hl b hb u hu v hv)⟩
  rw [rowsLen_eq] at hr
  obtain ⟨t, h1, h2⟩ := sides_sound hP hS.zero l _ s a hl' hn hs (by omega) h
  obtain ⟨t', b, h3, h4, h5⟩ := runs_sound hP hF hS r _ t _ h2 hr h1
  obtain ⟨c, h6, h7⟩ := h4.same (P' := Stands P Q I x y (2 ^ 62)) (N := remGroup P.E Q I x y)
    (fun L v b hb hz => hb.mem hP hz) (fun L v b hb hv => by
      obtain ⟨f, k1, -, k3⟩ := hb.mod
      exact ⟨f, k1, hv.le, k3⟩) h3
  refine ⟨c, h6, ?_⟩
  convert AddSubgroup.add_mem _ h5 h7 using 1
  ring

/-! ### The main theorem -/

/-- **A certificate by rows**: the piece `i` with the blocks `l i` and the rows `r i` leads from
the state `s i` to the state `s (i + 1)`, and the first and the last state are empty. All
conditions are finite checks. -/
structure Checks (P : Box) (S : Sys) (l : ℕ → List (Nat × Side)) (m n : ℕ)
    (r : ℕ → List (List Row)) (s : ℕ → R) : Prop where
  /-- The box. -/
  box : P.ok = true
  /-- The powers of `x` in the blocks. -/
  side : ∀ i < m, P.sideOk (l i) = true
  /-- The coefficients in the blocks. -/
  norm : ∀ i < m, normS (l i) ≤ 2 ^ 36
  /-- The sum of the tags in a piece. It allows about `2^16` rows. -/
  len : ∀ i < m, 2 ^ 62 + normS (l i) * tagM + rowsLen (r i) * capR < T64
  /-- The first state. -/
  first : s 0 = R.empty n
  /-- The pieces. -/
  part : ∀ i < m, P.cfg.part S (l i) (r i) (s i) (s (i + 1)) = true
  /-- The last state. -/
  last : s m = R.empty n

/-- **An accepted certificate proves the reduction**: the sum of the blocks is `y^E` times a
combination of values with polynomial coefficients. The labels in the remainder satisfy `Q`. -/
theorem Checks.reduction {l : ℕ → List (Nat × Side)} {m n : ℕ} {r : ℕ → List (List Row)}
    {s : ℕ → R} (h : Checks P S l m n r s) (hF : S.Fits P G Q)
    (hQ : ∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1 ∧ Q u.1) (hS : S.Sound G I x y) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, Q L) ∧
      ∑ i ∈ Finset.range m, sidesVal P I x y (l i) =
        y ^ P.E * f.sum fun L p => ev x y p * I L := by
  have key : ∀ i ≤ m, ∃ b, State P Q I x y (s i) b ∧
      ∑ j ∈ Finset.range i, sidesVal P I x y (l j) - b ∈ remGroup P.E Q I x y := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨0, ?_, by simp⟩
      rw [h.first]
      exact (rep_empty n).2 rfl
    | succ i ih =>
      intro hi
      obtain ⟨b, h1, h2⟩ := ih (by omega)
      obtain ⟨c, h3, h4⟩ := part_sound h.box hF hS (h.side i hi) (hQ i hi) (h.norm i hi)
        (h.len i hi) h1 (h.part i hi)
      refine ⟨c, h3, ?_⟩
      convert AddSubgroup.add_mem _ h2 h4 using 1
      rw [Finset.sum_range_succ]
      ring
  obtain ⟨b, h1, h2⟩ := key m le_rfl
  rw [h.last] at h1
  rwa [(rep_empty n).1 h1, sub_zero] at h2

/-- **The same for a family of values**, with one remainder for all members `ω` of the family. -/
theorem Checks.reduction_family {Ω : Type*} {l : ℕ → List (Nat × Side)} {m n : ℕ}
    {r : ℕ → List (List Row)} {s : ℕ → R} (h : Checks P S l m n r s) (hF : S.Fits P G Q)
    (hQ : ∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1 ∧ Q u.1) {I : Ω → ℕ → K} {x y : Ω → K}
    (hS : ∀ ω, S.Sound G (I ω) (x ω) (y ω)) : ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, Q L) ∧
      ∀ ω, ∑ i ∈ Finset.range m, sidesVal P (I ω) (x ω) (y ω) (l i) =
        y ω ^ P.E * f.sum fun L p => ev (x ω) (y ω) p * I ω L := by
  have hev (p : Pol2) (ω : Ω) : ev x y p ω = ev (x ω) (y ω) p := by
    have : (Pi.evalRingHom (fun _ => K) ω).comp (ev x y) = ev (x ω) (y ω) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · refine DFunLike.congr_fun (f := ((Pi.evalRingHom (fun _ => K) ω).comp (ev x y)).comp
          Polynomial.C) (g := (ev (x ω) (y ω)).comp Polynomial.C) ?_ a
        refine Polynomial.ringHom_ext (fun n => ?_) ?_
        · simp
        · change ev x y px ω = ev (x ω) (y ω) px
          rw [ev_px, ev_px]
      · change ev x y py ω = ev (x ω) (y ω) py
        rw [ev_py, ev_py]
    exact DFunLike.congr_fun this p
  have hsum (T : Terms) (U κ : ℕ) (ω : Ω) :
      T.sum (fun L ω => I ω L) x y U κ ω = T.sum (I ω) (x ω) (y ω) U κ := by
    induction T with
    | nil => rfl
    | lin s a T ih => simp only [Terms.sum, Pi.add_apply, Pi.mul_apply, hev, ih]
    | pw s a k T ih => simp only [Terms.sum, Pi.add_apply, Pi.mul_apply, hev, ih]
  have hs : S.Sound G (fun L ω => I ω L) x y :=
    ⟨fun o κ ho => funext fun ω => by rw [hsum, (hS ω).rel o κ ho]; rfl,
      fun L hL hz => funext fun ω => (hS ω).zero L hL hz⟩
  obtain ⟨f, h1, h2⟩ := h.reduction hF hQ hs
  refine ⟨f, h1, fun ω => ?_⟩
  have hl (l : List (Nat × Side)) (ω : Ω) : sidesVal P (fun L ω => I ω L) x y l ω =
      sidesVal P (I ω) (x ω) (y ω) l := by
    have hp (p : Poly) : Poly.eval x y p ω = Poly.eval (x ω) (y ω) p := by
      induction p with
      | nil => rfl
      | cons u p ih =>
        simp only [Poly.eval, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
        rw [ih]
        simp
    have hb (b : Side) : (b.map fun u => Poly.eval x y u.2 * fun ω => I ω u.1).sum ω =
        (b.map fun u => Poly.eval (x ω) (y ω) u.2 * I ω u.1).sum := by
      induction b with
      | nil => rfl
      | cons u b ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply, hp, ih]
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [sidesVal, List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply, hev,
        hb] at ih ⊢
      rw [ih]
  rw [← Finset.sum_congr rfl fun i _ => hl (l i) ω, ← Finset.sum_apply, h2]
  simp only [Finsupp.sum, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, hev]

end QED.Algebra.RowCert
