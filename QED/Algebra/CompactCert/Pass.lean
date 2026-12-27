/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Link
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# Compact certificates: soundness of the pass over the columns

`arithOk` finds the multipliers, checks every column once, and keeps the multipliers in trees of
literals. This module proves that if it accepts, then there is one bank of multipliers for which
`colOk` accepts all columns and for which the check of the two sides holds
(`QED.Algebra.CompactCert.arithOkC_sound`). Nothing is used about the way in which a multiplier is
found: each stored number is the normalized residue `Cfg.norm g` of some `g`.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

/-! ### Trees of values -/

/-- The tree with the entries `f w`. -/
def Tree.map (f : ℕ → ℕ) : Tree → Tree
  | .leaf w => .leaf (f w)
  | .node m a b => .node m (a.map f) (b.map f)

theorem Tree.toList_map (f : ℕ → ℕ) : ∀ t : Tree, (t.map f).toList = t.toList.map f
  | .leaf w => rfl
  | .node m a b => by rw [Tree.map, Tree.toList, a.toList_map f, b.toList_map f, Tree.toList,
      List.map_append]

theorem Tree.wf_node {m : ℕ} {a b : Tree} : (Tree.node m a b).wf = true ↔
    m = a.toList.length ∧ a.wf = true ∧ b.wf = true := by
  have : (Tree.node m a b).wf = (Nat.beq m (a.sum fun _ => 1) && (a.wf && b.wf)) := rfl
  rw [this, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Tree.size_eq]

theorem Tree.wf_map (f : ℕ → ℕ) : ∀ t : Tree, t.wf = true → (t.map f).wf = true
  | .leaf w, _ => rfl
  | .node m a b, h => by
    obtain ⟨h1, h2, h3⟩ := Tree.wf_node.1 h
    exact Tree.wf_node.2 ⟨by rw [Tree.toList_map, List.length_map]; exact h1, a.wf_map f h2,
      b.wf_map f h3⟩

/-- The entry of index `i` of a list of stored multipliers. -/
def lookL (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0 >>> 64

theorem look_eq {e : Tree} (h : e.wf = true) {i : ℕ} (hi : i < e.toList.length) :
    look e i = lookL e.toList i := by
  have h1 := congrArg (fun l => l.getD i 0) (e.map_get (fun w => w) h)
  simp only [List.map_id', List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some] at h1
  have h2 : look e i = (e.get (fun w => w) i) >>> 64 := rfl
  rw [h2, h1, lookL, List.getD_eq_getElem?_getD]

/-! ### Sums over the entries -/

theorem dot_succ (T : ℕ → Fn) (v : ℕ → ℕ) (n e : ℕ) :
    dot T v (n + 1) e = term T v e + dot T v n (eNext e) := rfl

/-- The sum for an environment. -/
theorem dotE_eq (T : ℕ → Fn) (t : Tree) : ∀ n e, dotE T t n e = dot T (look t) n e
  | 0, _ => rfl
  | n + 1, e => by
    have h : termE T t e = term T (look t) e := by
      unfold termE term
      simp only [force_eq]
      cases T (eCode e) with
      | mk f =>
        have h : t.get Bx.mk (eId e) = Bx.mk (t.get (fun w => w) (eId e)) := t.get_map _ _
        rw [h]; rfl
    rw [dot_succ, ← h, ← dotE_eq T t n (eNext e)]
    rfl

theorem dot_congr (T : ℕ → Fn) {v v' : ℕ → ℕ} : ∀ (n e : ℕ),
    (∀ u ∈ ents n e, v u.2 = v' u.2) → dot T v n e = dot T v' n e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    rw [dot_succ, dot_succ, term_eq, term_eq, h (eCode e, eId e) List.mem_cons_self,
      dot_congr T n _ fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- The row numbers after the second entry of a column are at most that of the second entry. -/
def Dec (w : ℕ) : Prop :=
  ∀ n, cLen w = n + 2 → ∀ u ∈ ents (n + 1) (eNext (cEnt w)), u.2 ≤ eId (eNext (cEnt w))

theorem linkEnts_head {N : ℕ} {ts : List Term} {keys cs : ℕ → ℕ} {l n b e : ℕ}
    (h : linkEnts N ts keys cs l (n + 1) b e = true) :
    linkEnts N ts keys cs l n (eId e) (eNext e) = true := by
  have h' : force (eId e) (fun i => (cif Nat.blt i b then
    cif (force (keys i + lim N - l) fun d =>
      Option.rec (motive := fun _ => Bool) false
        (fun t => Nat.beq (t.codeAt N (keys i)) (force (eCode e) cs)) (findT N ts d))
    then linkEnts N ts keys cs l n i (eNext e) else false else false : Bool)) = true := h
  rw [force_eq, rec_eq, rec_eq] at h'
  split_ifs at h'
  exact h'

theorem dec_of_link {N : ℕ} {ts : List Term} {zs : List ℕ} {keys cs : ℕ → ℕ} {R a : ℕ}
    (h : linkCol N ts zs keys cs R a = true) : Dec a := by
  intro n hn u hu
  have h1 := (linkCol_sound h).2.2
  rw [hn] at h1
  have h2 := linkEnts_head (linkEnts_head h1)
  rcases List.mem_cons.1 hu with rfl | hu
  · exact le_rfl
  · exact ((linkEnts_sound _ _ _ h2).1 u hu).1.le

/-- The products of a column cancel, for a list of stored multipliers. -/
def ColGood (c : Cfg) (T : ℕ → Fn) (L : List ℕ) (a : ℕ) : Prop :=
  dot T (lookL L) (cLen a) (cEnt a) % c.M = 0

/-- The stored numbers are normalized residues. -/
def Good (c : Cfg) (L : List ℕ) : Prop := ∀ x ∈ L, ∃ g, x >>> 64 = c.norm g

section

variable {c : Cfg} {P Q : ℕ → ℕ} {T : ℕ → Fn}

theorem tag_shift (w v : ℕ) : tag w v >>> 64 = v := by
  have h : tag w v = v <<< 64 + w % 2305843009213693951 := rfl
  have h1 : w % 2305843009213693951 < 2 ^ 64 :=
    (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  rw [h, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, add_comm,
    Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt h1, zero_add]

theorem mapF_eq (f : ℕ → ℕ) : ∀ (t : Tree) (k : Tree → Bool),
    mapF c f t k = k (t.map fun w => tag w (c.norm (f w)))
  | .leaf w, k => force_eq (tag w (c.norm (f w))) fun v => k (.leaf v)
  | .node m a b, k => by
    have : mapF c f (.node m a b) k =
      mapF c f a fun a' => mapF c f b fun b' => k (.node m a' b') := rfl
    rw [this, mapF_eq f a, mapF_eq f b]; rfl

/-- The stored multiplier of a new column. -/
noncomputable def newS (c : Cfg) (P Q : ℕ → ℕ) (T : ℕ → Fn) (e : Tree) (w : ℕ) : ℕ :=
  tag w (c.norm (newVal c P Q T e w))

theorem mapS_sound (e : Tree) (n : ℕ) : ∀ (t : Tree) (i : ℕ) (k : Tree → Bool), t.wf = true →
    mapS c P Q T e n t i k = true →
      (∀ j w, t.toList[j]? = some w → newOk c T e n (i + j) w (newS c P Q T e w) = true) ∧
        k (t.map (newS c P Q T e)) = true
  | .leaf w, i, k, _, h => by
    have h' : force (newS c P Q T e w) (fun v =>
      (cif newOk c T e n i w v then k (.leaf v) else false : Bool)) = true := h
    rw [force_eq, rec_eq] at h'
    split_ifs at h' with h1
    refine ⟨fun j x hx => ?_, h'⟩
    rcases j with _ | j
    · obtain rfl : w = x := by simpa [Tree.toList] using hx
      exact h1
    · simp [Tree.toList] at hx
  | .node m a b, i, k, hw, h => by
    obtain ⟨hm, ha, hb⟩ := Tree.wf_node.1 hw
    have h' : mapS c P Q T e n a i (fun a' =>
      mapS c P Q T e n b (i + m) fun b' => k (.node m a' b')) = true := h
    obtain ⟨h1, h2⟩ := mapS_sound e n a i _ ha h'
    obtain ⟨h3, h4⟩ := mapS_sound e n b (i + m) _ hb h2
    refine ⟨fun j w hj => ?_, h4⟩
    rw [Tree.toList, List.getElem?_append] at hj
    split_ifs at hj with hlt
    · exact h1 j w hj
    · have := h3 _ w hj
      rwa [show i + m + (j - a.toList.length) = i + j by omega] at this

/-! ### The stack -/

/-- The entries of a stack. -/
def Stk.flat : Stk → List ℕ
  | .nil => []
  | .cons _ t s => s.flat ++ t.toList

/-- The sizes in a stack are right, and its trees are well formed. -/
def Stk.wf : Stk → Prop
  | .nil => True
  | .cons n t s => n = t.toList.length ∧ t.wf = true ∧ s.wf

theorem carry_sound (g : Stk → Bool) : ∀ (k n : ℕ) (t : Tree) (s : Stk), s.wf → t.wf = true →
    n = t.toList.length → carry k n t s g = true →
      ∃ s', s'.wf ∧ s'.flat = s.flat ++ t.toList ∧ g s' = true
  | 0, n, t, s, hs, ht, hn, h => ⟨.cons n t s, ⟨hn, ht, hs⟩, rfl, h⟩
  | k + 1, n, t, .nil, _, _, _, h => absurd (show false = true from h) (by simp)
  | k + 1, n, t, .cons m u s, hs, ht, hn, h => by
    have h' : force (m + n) (fun q => carry k q (.node m u t) s g) = true := h
    rw [force_eq] at h'
    obtain ⟨hm, hu, hs⟩ := hs
    obtain ⟨s', h1, h2, h3⟩ := carry_sound g k (m + n) (.node m u t) s hs
      (Tree.wf_node.2 ⟨hm, hu, ht⟩) (by rw [Tree.toList, List.length_append, ← hm, ← hn]) h'
    exact ⟨s', h1, by rw [h2, Tree.toList, Stk.flat, List.append_assoc], h3⟩

/-- The trees of the stack `s` are merged into `t`. -/
noncomputable def envAux (s : Stk) (g : Tree → Bool) : Tree → Bool :=
  Stk.rec (motive := fun _ => Tree → Bool) g (fun m u _ ih t => ih (.node m u t)) s

theorem envAux_sound (g : Tree → Bool) : ∀ (s : Stk) (t : Tree), s.wf → t.wf = true →
    envAux s g t = true → ∃ e : Tree, e.wf = true ∧ e.toList = s.flat ++ t.toList ∧ g e = true
  | .nil, t, _, ht, h => ⟨t, ht, rfl, h⟩
  | .cons m u s, t, hs, ht, h => by
    obtain ⟨hm, hu, hs⟩ := hs
    obtain ⟨e, h1, h2, h3⟩ := envAux_sound g s (.node m u t) hs (Tree.wf_node.2 ⟨hm, hu, ht⟩) h
    exact ⟨e, h1, by rw [h2, Tree.toList, Stk.flat, List.append_assoc], h3⟩

theorem env_sound (g : Tree → Bool) (s : Stk) (hs : s.wf) (h : env s g = true) :
    ∃ e : Tree, e.wf = true ∧ e.toList = s.flat ∧ g e = true := by
  cases s with
  | nil => exact absurd (show false = true from h) (by simp)
  | cons n t s => exact envAux_sound g s t hs.2.2 hs.2.1 h

/-! ### The columns with a new multiplier -/

theorem mulF_eq (a v : ℕ) : mulF T a v = (T a).fn v := by
  unfold mulF; cases T a; rfl

theorem lookL_append_left {L L' : List ℕ} {i : ℕ} (h : i < L.length) :
    lookL (L ++ L') i = lookL L i := by
  rw [lookL, lookL, List.getD_append _ _ _ _ h]

/-- A new column is good for every list which extends the environment and the new multipliers. -/
theorem newOk_sound {e : Tree} (he : e.wf = true) {n i w v : ℕ} (hn : n = e.toList.length)
    (h : newOk c T e n i w v = true) (hd : Dec w) {L : List ℕ}
    (hL : ∀ j < n, lookL L j = lookL e.toList j) (hv : lookL L i = v >>> 64) :
    ColGood c T L w := by
  have h' : (cif Nat.beq (eId (cEnt w)) i then
    cif Nat.ble 1 (cLen w) then
      cif Nat.ble (cLen w) 1 then
        Nat.beq ((force (eCode (cEnt w)) (fun a => mulF T a (v >>> 64)) +
          dotE T e (cLen w - 1) (eNext (cEnt w)) % c.M) % c.M) 0
      else cif Nat.blt (eId (eNext (cEnt w))) n then
        Nat.beq ((force (eCode (cEnt w)) (fun a => mulF T a (v >>> 64)) +
          dotE T e (cLen w - 1) (eNext (cEnt w)) % c.M) % c.M) 0
      else false
    else false
  else false : Bool) = true := h
  simp only [rec_eq] at h'
  have key : 1 ≤ cLen w → eId (cEnt w) = i →
      (∀ u ∈ ents (cLen w - 1) (eNext (cEnt w)), u.2 < n) →
      Nat.beq ((force (eCode (cEnt w)) (fun a => mulF T a (v >>> 64)) +
          dotE T e (cLen w - 1) (eNext (cEnt w)) % c.M) % c.M) 0 = true →
      ColGood c T L w := by
    intro h1 h2 h3 h4
    have h5 := Nat.eq_of_beq_eq_true h4
    rw [force_eq, mulF_eq, Nat.add_mod_mod, ← hv, ← h2, dotE_eq] at h5
    rw [dot_congr T (v' := lookL L) _ _ fun u hu => by
      rw [look_eq he (by rw [← hn]; exact h3 u hu), hL _ (h3 u hu)]] at h5
    unfold ColGood
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
    rw [hk] at h5 ⊢
    rw [dot_succ, term_eq]
    exact h5
  split_ifs at h' with h1 h2 h3 h4
  · refine key (by simpa using h2) (Nat.eq_of_beq_eq_true h1) ?_ h'
    have : cLen w - 1 = 0 := by have : cLen w ≤ 1 := by simpa using h3
                                omega
    rw [this]; simp [ents]
  · refine key (by simpa using h2) (Nat.eq_of_beq_eq_true h1) ?_ h'
    have h5 : ¬ cLen w ≤ 1 := by simpa using h3
    have h6 : eId (eNext (cEnt w)) < n := by simpa using h4
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ cLen w by omega)
    intro u hu
    rw [show cLen w - 1 = k + 1 by omega] at hu
    exact (hd k hk u hu).trans_lt h6

/-! ### The pass -/

theorem layersOk_cons {l : ℕ × ℕ × Tree} {ls : Layers} (h : layersOk (l :: ls) = true) :
    l.2.2.wf = true ∧ l.2.1 = l.2.2.toList.length ∧ layersOk ls = true := by
  have h' : ((l.2.2.wf && Nat.beq (l.2.2.sum fun _ => 1) l.2.1) && layersOk ls) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Tree.size_eq] at h'
  exact ⟨h'.1.1, h'.1.2.symm, h'.2⟩

/-- The columns of the layers. -/
def layerCols (ls : Layers) : List ℕ := ls.flatMap fun l => l.2.2.toList

theorem run_sound (fin : ℕ → Tree → Bool) : ∀ (ls : Layers) (n : ℕ) (s : Stk), s.wf →
    n = s.flat.length → Good c s.flat → layersOk ls = true → (∀ w ∈ layerCols ls, Dec w) →
    run c P Q T fin ls n s = true →
      ∃ (e : Tree) (L' : List ℕ), e.wf = true ∧ e.toList = s.flat ++ L' ∧ Good c e.toList ∧
        (∀ w ∈ layerCols ls, ColGood c T e.toList w) ∧ fin e.toList.length e = true
  | [], n, s, hs, hn, hg, _, _, h => by
    obtain ⟨e, h1, h2, h3⟩ := env_sound _ s hs h
    exact ⟨e, [], h1, by rw [h2, List.append_nil], h2 ▸ hg, by simp [layerCols],
      by rw [h2, ← hn]; exact h3⟩
  | l :: ls, n, s, hs, hn, hg, hl, hd, h => by
    obtain ⟨hw, hsz, hls⟩ := layersOk_cons hl
    have h' : env s (fun e => mapS c P Q T e n l.2.2 n fun t =>
      carry l.1 l.2.1 t s (force (n + l.2.1) (run c P Q T fin ls))) = true := h
    obtain ⟨e₀, h1, h2, h3⟩ := env_sound _ s hs h'
    obtain ⟨h4, h5⟩ := mapS_sound e₀ n l.2.2 n _ hw h3
    rw [force_eq] at h5
    set V := l.2.2.map (newS c P Q T e₀) with hV
    have hVl : V.toList = l.2.2.toList.map (newS c P Q T e₀) := Tree.toList_map _ _
    obtain ⟨s', h6, h7, h8⟩ := carry_sound _ l.1 l.2.1 V s hs (Tree.wf_map _ _ hw)
      (by rw [hVl, List.length_map]; exact hsz) h5
    have hg' : Good c s'.flat := by
      rw [h7]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg x hx
      · rw [hVl] at hx
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨_, tag_shift _ _⟩
    have hd' : ∀ w ∈ l.2.2.toList, Dec w := fun w hw =>
      hd w (by rw [layerCols, List.flatMap_cons]; exact List.mem_append_left _ hw)
    have hd'' : ∀ w ∈ layerCols ls, Dec w := fun w hw =>
      hd w (by rw [layerCols, List.flatMap_cons]; exact List.mem_append_right _ hw)
    obtain ⟨e, L', h9, h10, h11, h12, h13⟩ := run_sound fin ls (n + l.2.1) s' h6
      (by rw [h7, List.length_append, ← hn, hVl, List.length_map, hsz]) hg' hls hd'' h8
    refine ⟨e, V.toList ++ L', h9, by rw [h10, h7, List.append_assoc], h11, fun w hw => ?_, h13⟩
    rw [layerCols, List.flatMap_cons] at hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
      have hjl : j < l.2.2.toList.length := (List.getElem?_eq_some_iff.1 hj).1
      refine newOk_sound h1 (by rw [h2]; exact hn) (h4 j w hj) (hd' w hw) (fun i hi => ?_) ?_
      · rw [h10, h7, List.append_assoc, h2, lookL_append_left (by omega)]
      · rw [h10, h7, lookL_append_left (by
          rw [List.length_append, hVl, List.length_map]; omega), lookL,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn,
          Nat.add_sub_cancel_left, hVl, List.getElem?_map, hj]
        rfl
    · exact h12 w hw

theorem toList_colsOf (rest : Tree) : ∀ ls : Layers,
    (colsOf ls rest).toList = layerCols ls ++ rest.toList
  | [] => rfl
  | l :: ls => by
    have : (colsOf (l :: ls) rest).toList = l.2.2.toList ++ (colsOf ls rest).toList := rfl
    rw [this, toList_colsOf rest ls, layerCols, layerCols, List.flatMap_cons, List.append_assoc]

end

theorem Cfg.norm_eq (c : Cfg) (g : ℕ) : c.norm g = (c.mask &&& g) + c.comp := rfl

/-- **Soundness of the pass.** If `arithOkC` accepts, there is a bank of multipliers for which every
column is accepted by `colOk`, and which satisfies the check of the two sides. The hypothesis on the
columns is what `linkCol` checks: the row numbers are below `R` and decrease in a column. -/
theorem arithOkC_sound {c : Cfg} {codes : Tree} {f : ℕ → ℕ} {an : Tree} {ls : Layers} {rest : Tree}
    {R : ℕ} {side : (ℕ → ℕ) → Bool} (h : arithOkC c codes f an ls rest R side = true)
    (hcols : ∀ a ∈ (colsOf ls rest).toList, Dec a ∧ ∀ u ∈ cEnts a, u.2 < R) :
    ∃ v : ℕ → ℕ, (∀ a ∈ (colsOf ls rest).toList, colOk c (codes.get c.fn) v a = true) ∧
      side v = true := by
  rw [arithOkC, Bool.and_eq_true, Bool.and_eq_true, mapF_eq, Tree.size_eq] at h
  obtain ⟨⟨han, hls⟩, h⟩ := h
  rw [toList_colsOf] at hcols ⊢
  set b := an.map fun w => tag w (c.norm (f w)) with hb
  have hbl : b.toList = an.toList.map fun w => tag w (c.norm (f w)) := Tree.toList_map _ _
  have hlen : an.toList.length = b.toList.length := by rw [hbl, List.length_map]
  have hflat : (Stk.cons an.toList.length b .nil).flat = b.toList := rfl
  obtain ⟨e, L', h1, h2, h3, h4, h5⟩ := run_sound (c := c) _ ls _
    (.cons an.toList.length b .nil) ⟨hlen, Tree.wf_map _ _ han, trivial⟩ (by rw [hflat, hlen])
    (by
      rw [hflat, hbl]
      intro x hx
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, tag_shift _ _⟩) hls
    (fun w hw => (hcols w (List.mem_append_left _ hw)).1) h
  simp only [rec_eq] at h5
  split_ifs at h5 with h6 h7
  have hR : e.toList.length = R := Nat.eq_of_beq_eq_true h6
  -- the bank
  have hv : ∀ i < R, c.norm (look e i - c.comp) = lookL e.toList i := by
    intro i hi
    have hi' : i < e.toList.length := hR ▸ hi
    rw [look_eq h1 hi']
    obtain ⟨g, hg⟩ := h3 (e.toList[i]) (List.getElem_mem hi')
    have e1 : lookL e.toList i = c.norm g := by
      rw [← hg, lookL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    rw [e1, c.norm_eq g, Nat.add_sub_cancel, c.norm_eq, ← Nat.and_assoc, Nat.and_self]
  refine ⟨fun i => look e i - c.comp, fun a ha => ?_, h5⟩
  have hids := (hcols a ha).2
  have e3 : colOk c (codes.get c.fn) (fun i => look e i - c.comp) a =
    Nat.beq (dot (codes.get c.fn) (fun i => c.norm (look e i - c.comp)) (cLen a)
      (cEnt a) % c.M) 0 := rfl
  rw [e3, dot_congr _ (v' := lookL e.toList) _ _ fun u hu => hv u.2 (hids u hu), Nat.beq_eq]
  rcases List.mem_append.1 ha with ha | ha
  · exact h4 a ha
  · have h8 := (rest.all_iff _).1 h7 a ha
    have h9 := Nat.eq_of_beq_eq_true h8
    rw [← h9, dotE_eq]
    exact congrArg (· % c.M) (dot_congr _ _ _ fun u hu =>
      (look_eq h1 (hR ▸ hids u hu)).symm)

/-- `arithOkC_sound` for the constants of a box. -/
theorem arithOk_sound {P : Box} {codes : Tree} {f : ℕ → ℕ} {an : Tree} {ls : Layers} {rest : Tree}
    {R : ℕ} {side : (ℕ → ℕ) → Bool} (h : arithOk P codes f an ls rest R side = true)
    (hcols : ∀ a ∈ (colsOf ls rest).toList, Dec a ∧ ∀ u ∈ cEnts a, u.2 < R) :
    ∃ v : ℕ → ℕ, (∀ a ∈ (colsOf ls rest).toList, colOk P.cfg (codes.get P.cfg.fn) v a = true) ∧
      side v = true :=
  arithOkC_sound h hcols

/-! ### Two halves of the pass

The check may be divided between two theorems, each of which treats a part of the columns without a
new multiplier. Both compute the same multipliers, since the pass does not depend on what is done
with its result. -/

section

variable (c : Cfg) (P Q : ℕ → ℕ) (T : ℕ → Fn)

theorem mapS_elim (e : Tree) (n : ℕ) : ∀ (t : Tree) (i : ℕ), ∃ r : Option Tree,
    ∀ k : Tree → Bool, mapS c P Q T e n t i k = r.elim false k
  | .leaf w, i => by
    by_cases h : newOk c T e n i w (tag w (c.norm (newVal c P Q T e w))) = true
    · refine ⟨some (.leaf (tag w (c.norm (newVal c P Q T e w)))), fun k => ?_⟩
      change force _ (fun v => (cif newOk c T e n i w v then k (.leaf v) else false : Bool)) = _
      rw [force_eq, h]; rfl
    · refine ⟨none, fun k => ?_⟩
      change force _ (fun v => (cif newOk c T e n i w v then k (.leaf v) else false : Bool)) = _
      rw [force_eq, Bool.eq_false_iff.2 h]; rfl
  | .node m a b, i => by
    obtain ⟨r, hr⟩ := mapS_elim e n a i
    obtain ⟨r', hr'⟩ := mapS_elim e n b (i + m)
    have h : ∀ k, mapS c P Q T e n (.node m a b) i k = mapS c P Q T e n a i fun a =>
      mapS c P Q T e n b (i + m) fun b => k (.node m a b) := fun k => rfl
    cases r with
    | none => exact ⟨none, fun k => by rw [h, hr]; rfl⟩
    | some a' =>
      exact ⟨r'.map (.node m a'), fun k => by
        rw [h, hr, Option.elim_some, hr']; cases r' <;> rfl⟩

theorem carry_elim : ∀ (k n : ℕ) (t : Tree) (s : Stk), ∃ r : Option Stk,
    ∀ g : Stk → Bool, carry k n t s g = r.elim false g
  | 0, n, t, s => ⟨some (.cons n t s), fun _ => rfl⟩
  | _ + 1, _, _, .nil => ⟨none, fun _ => rfl⟩
  | k + 1, n, t, .cons m u s => by
    obtain ⟨r, hr⟩ := carry_elim k (m + n) (.node m u t) s
    refine ⟨r, fun g => ?_⟩
    rw [← hr]
    exact force_eq (m + n) fun q => carry k q (.node m u t) s g

theorem env_elim : ∀ s : Stk, ∃ r : Option Tree, ∀ g : Tree → Bool, env s g = r.elim false g
  | .nil => ⟨none, fun _ => rfl⟩
  | .cons _ t s => by
    have h : ∀ (s : Stk) (t : Tree), ∃ r : Tree, ∀ g : Tree → Bool,
        (Stk.rec (motive := fun _ => Tree → Bool) g (fun m u _ ih t => ih (.node m u t)) s t :
          Bool) = g r := by
      intro s
      induction s with
      | nil => exact fun t => ⟨t, fun _ => rfl⟩
      | cons m u s ih => exact fun t => ih (.node m u t)
    obtain ⟨r, hr⟩ := h s t
    exact ⟨some r, fun g => hr g⟩

theorem run_elim : ∀ (ls : Layers) (n : ℕ) (s : Stk), ∃ r : Option (ℕ × Tree),
    ∀ fin : ℕ → Tree → Bool, run c P Q T fin ls n s = r.elim false fun p => fin p.1 p.2
  | [], n, s => by
    obtain ⟨r, hr⟩ := env_elim s
    exact ⟨r.map fun e => (n, e), fun fin => (hr (fin n)).trans (by cases r <;> rfl)⟩
  | l :: ls, n, s => by
    have h : ∀ fin, run c P Q T fin (l :: ls) n s = env s fun e => mapS c P Q T e n l.2.2 n fun t =>
      carry l.1 l.2.1 t s (force (n + l.2.1) (run c P Q T fin ls)) := fun _ => rfl
    simp only [force_eq] at h
    obtain ⟨r, hr⟩ := env_elim s
    cases r with
    | none => exact ⟨none, fun fin => by rw [h, hr]; rfl⟩
    | some e =>
      obtain ⟨r, hr'⟩ := mapS_elim c P Q T e n l.2.2 n
      cases r with
      | none => exact ⟨none, fun fin => by rw [h, hr, Option.elim_some, hr']; rfl⟩
      | some t =>
        obtain ⟨r, hr''⟩ := carry_elim l.1 l.2.1 t s
        cases r with
        | none =>
          exact ⟨none, fun fin => by rw [h, hr, Option.elim_some, hr', Option.elim_some, hr'']; rfl⟩
        | some s' =>
          obtain ⟨r, h3⟩ := run_elim ls (n + l.2.1) s'
          exact ⟨r, fun fin => by
            rw [h, hr, Option.elim_some, hr', Option.elim_some, hr'', Option.elim_some, h3]⟩

/-- Two checks with parts of the columns without a new multiplier give the check with all of
them. -/
theorem arithOkC_join {c : Cfg} {codes : Tree} {f : ℕ → ℕ} {an : Tree} {ls : Layers} {m : ℕ}
    {rest rest' : Tree} {R : ℕ} {side side' : (ℕ → ℕ) → Bool}
    (h : arithOkC c codes f an ls rest R side = true)
    (h' : arithOkC c codes f an ls rest' R side' = true) :
    arithOkC c codes f an ls (.node m rest rest') R (fun v => side v && side' v) = true := by
  rw [arithOkC, Bool.and_eq_true, mapF_eq] at h h' ⊢
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 := h'.2
  obtain ⟨r, hr⟩ := run_elim c (codes.get fun a => Nat.sub (c.pos a) (c.neg a))
    (codes.get fun a => Nat.sub (c.neg a) (c.pos a)) (codes.get c.fn) ls
    (an.sum fun _ => nat_lit 1)
    (.cons (an.sum fun _ => nat_lit 1) (an.map fun w => tag w (c.norm (f w))) .nil)
  rw [hr] at h1 h2 ⊢
  cases r with
  | none => exact h1
  | some p =>
    simp only [Option.elim_some, rec_eq] at h1 h2 ⊢
    split_ifs at h1 h2 with h3 h4 h5
    have h6 : restOk c (codes.get c.fn) p.2 (.node m rest rest') = true := by
      unfold restOk at h4 h5 ⊢
      rw [Tree.all_node, h4, h5]; rfl
    rw [ite_eq_left h3, ite_eq_left h6, h1, h2]; rfl

end

end QED.Algebra.CompactCert
