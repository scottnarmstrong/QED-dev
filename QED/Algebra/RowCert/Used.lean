/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Main

/-!
# Certificates by rows: the labels in the remainder

The conditions on the relations are needed only for the rows of the certificate. Often a
coefficient that contains `y` occurs only at the seed itself, for instance for the relations of
integration by parts with `y = d - 4`. Then the labels in the remainder are seeds of rows of the
certificate which have such a coefficient, and labels of the blocks (`Checks.reduction_seeds`).
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force_eq rec_eq)

/-- The number of the relation of a row. -/
def Row.op : Row → ℕ
  | st o _ _ => o
  | pv o _ _ => o

/-- The seed of a row. -/
def Row.seed : Row → ℕ
  | st _ κ _ => κ
  | pv _ κ _ => κ

/-- The system in which only the seeds with `A o κ` are admitted. -/
noncomputable def Sys.restrict (S : Sys) (A : ℕ → ℕ → Prop) : Sys :=
  open Classical in { S with ok := fun o κ => S.ok o κ && decide (A o κ) }

variable {S : Sys} {A : ℕ → ℕ → Prop}

theorem Sys.restrict_ok {o κ : ℕ} (h : A o κ) : (S.restrict A).ok o κ = S.ok o κ := by
  classical
  simp [Sys.restrict, h]

theorem Sys.restrict_iff {o κ : ℕ} :
    (S.restrict A).ok o κ = true ↔ S.ok o κ = true ∧ A o κ := by
  classical
  simp [Sys.restrict]

theorem Cfg.put_restrict (c : Cfg) (L0 r L v : ℕ) (ih : Bool → R → (R → Bool) → Bool)
    (b : Bool) (t : R) (k : R → Bool) :
    c.put (S.restrict A) L0 r L v ih b t k = c.put S L0 r L v ih b t k := by
  have hz : (S.restrict A).zero = S.zero := rfl
  rw [Cfg.put, Cfg.put, hz]

theorem Cfg.addT_restrict (c : Cfg) (κ L0 r y y' : ℕ) (g : Terms) :
    c.addT (S.restrict A) κ L0 r y y' g = c.addT S κ L0 r y y' g := by
  have hU : (S.restrict A).U = S.U := rfl
  induction g with
  | nil => funext b t k; rw [Cfg.addT_nil, Cfg.addT_nil]
  | lin s a g ih => funext b t k; rw [Cfg.addT_lin, Cfg.addT_lin, ih, hU, Cfg.put_restrict]
  | pw s a j g ih => funext b t k; rw [Cfg.addT_pw, Cfg.addT_pw, ih, hU, Cfg.put_restrict]

theorem Cfg.row_restrict (c : Cfg) {w : Row} (h : A w.op w.seed) (t : R) (k : R → Bool) :
    c.row (S.restrict A) w t k = c.row S w t k := by
  have hT : (S.restrict A).T = S.T := rfl
  have hU : (S.restrict A).U = S.U := rfl
  cases w with
  | st o κ g =>
    have e1 (S : Sys) : c.row S (.st o κ g) t k = _ := rec_eq (S.ok o κ) _ _
    rw [e1, e1, Sys.restrict_ok (show A o κ from h), hT]
    simp only [c.addT_restrict]
  | pv o κ p =>
    have e1 (S : Sys) : c.row S (.pv o κ p) t k = _ := rec_eq (S.ok o κ) _ _
    rw [e1, e1, Sys.restrict_ok (show A o κ from h), hT, hU]
    simp only [c.addT_restrict]

theorem Cfg.run_restrict (c : Cfg) {k : R → Bool} : ∀ (l : List Row) (t : R),
    (∀ w ∈ l, A w.op w.seed) → c.run (S.restrict A) l t k = c.run S l t k
  | [], _, _ => rfl
  | w :: l, t, h => by
    have e1 (S : Sys) : c.run S (w :: l) t k = c.row S w t fun t => c.run S l t k := rfl
    rw [e1, e1, c.row_restrict (h w List.mem_cons_self)]
    exact congrArg _ (funext fun t => c.run_restrict l t fun v hv =>
      h v (List.mem_cons_of_mem _ hv))

theorem Cfg.runs_restrict (c : Cfg) {k : R → Bool} : ∀ (l : List (List Row)) (t : R),
    (∀ w ∈ l.flatten, A w.op w.seed) → c.runs (S.restrict A) l t k = c.runs S l t k
  | [], _, _ => rfl
  | b :: l, t, h => by
    have e1 (S : Sys) : c.runs S (b :: l) t k = c.run S b t fun t => c.runs S l t k := rfl
    rw [List.flatten_cons] at h
    rw [e1, e1, c.run_restrict b t fun w hw => h w (List.mem_append_left _ hw)]
    exact congrArg _ (funext fun t => c.runs_restrict l t fun v hv =>
      h v (List.mem_append_right _ hv))

theorem Cfg.side_restrict (c : Cfg) (y y' : ℕ) {k : R → Bool} : ∀ (l : Side) (t : R),
    c.side (S.restrict A) y y' l t k = c.side S y y' l t k
  | [], _ => rfl
  | u :: l, t => by
    have e1 (S : Sys) : c.side S y y' (u :: l) t k = _ := rec_eq (S.zero u.1) _ _
    have hz : (S.restrict A).zero = S.zero := rfl
    rw [e1, e1, hz]

theorem Cfg.sides_restrict (c : Cfg) {k : R → Bool} : ∀ (l : List (ℕ × Side)) (t : R),
    c.sides (S.restrict A) l t k = c.sides S l t k
  | [], _ => rfl
  | b :: l, t => by
    have e1 (S : Sys) : c.sides S (b :: l) t k = CompactCert.force (c.norm b.1) fun y =>
      c.side S y (Nat.sub c.M2 y) b.2 t fun t => c.sides S l t k := rfl
    rw [e1, e1, force_eq, force_eq, c.side_restrict]
    exact congrArg _ (funext fun t => c.sides_restrict l t)

/-- The relation `o` is used at the seed `κ` in one of the first `m` pieces. -/
def Used (m : ℕ) (r : ℕ → List (List Row)) (o κ : ℕ) : Prop :=
  ∃ i < m, ∃ w ∈ (r i).flatten, w.op = o ∧ w.seed = κ

variable {P : Box} {l : ℕ → List (ℕ × Side)} {m n : ℕ} {r : ℕ → List (List Row)} {s : ℕ → R}

/-- A certificate stays a certificate if only its own seeds are admitted. -/
theorem Checks.restrict (h : Checks P S l m n r s) :
    Checks P (S.restrict (Used m r)) l m n r s where
  box := h.box
  side := h.side
  norm := h.norm
  first := h.first
  len := h.len
  last := h.last
  part i hi := by
    have e : (fun t => P.cfg.runs (S.restrict (Used m r)) (r i) t fun t =>
        P.cfg.same t (s (i + 1))) = fun t => P.cfg.runs S (r i) t fun t =>
          P.cfg.same t (s (i + 1)) :=
      funext fun t => Cfg.runs_restrict _ _ t fun w hw => ⟨i, hi, w, hw, rfl, rfl⟩
    rw [Cfg.part, Cfg.sides_restrict, e]
    exact h.part i hi

/-- A term of the relation has a coefficient that contains `y`. -/
def Terms.HasY : Terms → Prop
  | nil => False
  | lin _ a t => digY a ≠ 32768 ∨ t.HasY
  | pw _ _ _ t => t.HasY

/-- The conditions on the terms, where a coefficient that contains `y` stands only at the seed. -/
structure Sys.FitsAt (S : Sys) (P : Box) (G : ℕ → Prop) : Prop where
  /-- The number of terms. -/
  len : ∀ o κ, S.ok o κ = true → (S.T o κ).len ≤ 1024
  /-- The labels and the degrees. -/
  all : ∀ o κ, S.ok o κ = true → (S.T o κ).All
    (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
      (digY a ≠ 32768 → κ + s - S.U = κ))
    fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S

/-- The labels which can be in the remainder: the seeds of rows which pass the test of the seeds
and have a coefficient that contains `y`, and the labels of the blocks. -/
def Rem (S : Sys) (l : ℕ → List (ℕ × Side)) (m : ℕ) (r : ℕ → List (List Row)) (L : ℕ) : Prop :=
  (∃ o, Used m r o L ∧ S.ok o L = true ∧ (S.T o L).HasY) ∨
    ∃ i < m, ∃ b ∈ l i, ∃ u ∈ b.2, u.1 = L

theorem Sys.FitsAt.fits {G : ℕ → Prop} (h : S.FitsAt P G) (l : ℕ → List (ℕ × Side)) (m : ℕ)
    (r : ℕ → List (List Row)) : (S.restrict (Used m r)).Fits P G (Rem S l m r) where
  len o κ ho := h.len o κ (Sys.restrict_iff.1 ho).1
  all o κ ho := by
    obtain ⟨h1, h2⟩ := Sys.restrict_iff.1 ho
    have key : ∀ T : Terms, (T.HasY → (S.T o κ).HasY) → T.All
        (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
          (digY a ≠ 32768 → κ + s - S.U = κ)) (fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S) →
        T.All (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
          (digY a ≠ 32768 → Rem S l m r (κ + s - S.U)))
          fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S := by
      intro T
      induction T with
      | nil => exact fun _ _ => trivial
      | lin s a T ih =>
        refine fun hy hT => ⟨fun ha => ?_, ih (fun h => hy (.inr h)) hT.2⟩
        obtain ⟨k1, k2, k3⟩ := hT.1 ha
        refine ⟨k1, k2, fun hd => ?_⟩
        rw [k3 hd]
        exact .inl ⟨o, h2, h1, hy (.inl hd)⟩
      | pw s a k T ih => exact fun hy hT => ⟨hT.1, ih hy hT.2⟩
    exact key _ id (h.all o κ h1)

/-- **An accepted certificate proves the reduction**, for all members of a family of values, with
one remainder. Its labels are seeds of rows of the certificate with a coefficient that contains
`y`, or labels of the blocks. -/
theorem Checks.reduction_seeds {K : Type*} [CommRing K] {Ω : Type*} {G : ℕ → Prop}
    (h : Checks P S l m n r s) (hF : S.FitsAt P G)
    (hG : ∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1) {I : Ω → ℕ → K} {x y : Ω → K}
    (hS : ∀ ω, S.Sound G (I ω) (x ω) (y ω)) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, Rem S l m r L) ∧ ∀ ω,
      ∑ i ∈ Finset.range m, sidesVal P (I ω) (x ω) (y ω) (l i) =
      y ω ^ P.E * f.sum fun L p => ev (x ω) (y ω) p * I ω L :=
  h.restrict.reduction_family (hF.fits l m r) (fun i hi b hb u hu =>
    ⟨hG i hi b hb u hu, .inr ⟨i, hi, b, hb, u, hu, rfl⟩⟩) fun ω =>
    ⟨fun o κ ho => (hS ω).rel o κ (Sys.restrict_iff.1 ho).1, (hS ω).zero⟩

end QED.Algebra.RowCert
