/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceColsLine

/-!
# A line with all insertions: what follows it

A list of steps changes four families of states. What follows is given by four functions (`Rests`),
one for each family. A line with all insertions changes these functions to `lineRests`.

* `Kills.add`, `Local.add`, ...: sums of such functions;
* `prR`, `ltR`, `cpR`: the product with the numerator of a line, with the matrix of a letter, and
  with the component of the momentum in its place;
* `Fits`: the four functions vanish on matrices that do not contribute if at most `g` factors
  follow, and no family but the last is used if `g = 0`;
* `GoodQ`: the four families are legal, with the letters at the sites in `P` still to come;
* `tot_lineC`: **the value of the four families after a line with all insertions**.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect Cols Quad compC cutC Data)

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  [Invertible (2 : R)] {τ : A →ₗ[R] R} {V : ℕ → Fin D → R} {i₀ : Fin D} {P : Finset ℕ}

/-! ### Sums -/

theorem Kills.add {g : ℕ} {F F' : Rest R A D} (h : Kills G τ g F) (h' : Kills G τ g F') :
    Kills G τ g (F + F') := fun r β x hx => by
  change F r β x + F' r β x = 0
  rw [h r β x hx, h' r β x hx, add_zero]

theorem Kills.smul {g : ℕ} {F : Rest R A D} (c : R) (h : Kills G τ g F) :
    Kills G τ g (c • F) := fun r β x hx => by
  change c • F r β x = 0
  rw [h r β x hx, smul_zero]

omit [Invertible (2 : R)] in
theorem Local.add {F F' : Rest R A D} (h : Local F) (h' : Local F') : Local (F + F') :=
  fun r β β' hr hβ => by
    change F r β + F' r β = F r β' + F' r β'
    rw [h r β β' hr hβ, h' r β β' hr hβ]

omit [Invertible (2 : R)] in
theorem Local.smul {F : Rest R A D} (c : R) (h : Local F) : Local (c • F) :=
  fun r β β' hr hβ => by
    change c • F r β = c • F r β'
    rw [h r β β' hr hβ]

omit [Invertible (2 : R)] in
theorem cols_sub (X Y : Cols R) : X - Y = X + (-1 : R) • Y := by
  ext r c
  simp [sub_eq_add_neg]

/-! ### The steps on the functions -/

/-- The product with the numerator of the line `i`. -/
noncomputable def prR (G : Gammas R A D) (Q : ℕ → Fin D → R) (m : R) (i : ℕ) (F : Rest R A D) :
    Rest R A D := fun r β => F r β ∘ₗ LinearMap.mulRight R (m • (1 : A) - G.slash (Q i))

/-- The product with the matrix of the letter at the site `s`. -/
noncomputable def ltR (G : Gammas R A D) (W : ℕ → Fin D → R) (s : ℕ) (F : Rest R A D) :
    Rest R A D := after s (mulLetter G W) F

/-- The product with the component of the momentum of the line `i` in place of the letter. -/
noncomputable def cpR (W Q : ℕ → Fin D → R) (i s : ℕ) (F : Rest R A D) : Rest R A D :=
  after s (fun z β => dotLetter W (Q i) z β • LinearMap.id) F

/-- Four functions, for the families without insertion, with `u`, with `ρ`, and with both. -/
structure Rests (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (D : ℕ) where
  /-- No insertion. -/
  f0 : Rest R A D
  /-- The site `u` is inserted. -/
  f1 : Rest R A D
  /-- The site `ρ` is inserted. -/
  f2 : Rest R A D
  /-- Both are inserted. -/
  f3 : Rest R A D

/-- What follows before a line with all insertions. -/
noncomputable def lineRests (G : Gammas R A D) (W Q : ℕ → Fin D → R) (m x : R) (i : ℕ)
    (F : Rests R A D) : Rests R A D :=
  let pr := prR G Q m i
  let lt := ltR G W
  let cp := cpR W Q i
  ⟨x • pr F.f0 + x • lt 3 F.f1 + (2 : R) • pr (cp 3 F.f1) + x • lt 4 F.f2 +
      (2 : R) • pr (cp 4 F.f2) + lt 3 (lt 4 (pr F.f3)) + (-1 : R) • lt 4 (lt 3 (pr F.f3)) +
        (2 : R) • lt 4 (cp 3 F.f3) + (-2 : R) • lt 3 (cp 4 F.f3),
    x • pr F.f1 + x • lt 4 F.f3 + (2 : R) • pr (cp 4 F.f3),
    x • pr F.f2 + (-x) • lt 3 F.f3 + (-2 : R) • pr (cp 3 F.f3), x • pr F.f3⟩

/-- The same step on all four functions. -/
def Rests.map (f : Rest R A D → Rest R A D) (F : Rests R A D) : Rests R A D :=
  ⟨f F.f0, f F.f1, f F.f2, f F.f3⟩

variable (G τ V i₀)

/-- The four functions fit to `g` factors that follow. -/
structure Fits (g : ℕ) (F : Rests R A D) : Prop where
  k0 : Kills G τ (g + 2) F.f0
  k1 : Kills G τ (g + 1) F.f1
  k2 : Kills G τ (g + 1) F.f2
  k3 : Kills G τ g F.f3
  l0 : Local F.f0
  l1 : Local F.f1
  l2 : Local F.f2
  l3 : Local F.f3
  none : g = 0 → F.f0 = 0 ∧ F.f1 = 0 ∧ F.f2 = 0

/-- The value of the four families. -/
noncomputable def totQ (F : Rests R A D) (X : Quad R) : R :=
  tot G V i₀ F.f0 X.s0 + tot G V i₀ F.f1 X.s1 + tot G V i₀ F.f2 X.s2 + tot G V i₀ F.f3 X.s3

/-- The four families are legal, and the letters at the sites in `P` are still to come. -/
structure GoodQ (P : Finset ℕ) (X : Quad R) : Prop where
  g0 : Good (insert 3 (insert 4 P)) X.s0
  g1 : Good (insert 4 P) X.s1
  g2 : Good (insert 3 P) X.s2
  g3 : Good P X.s3

variable {G τ V i₀}

theorem kills_pr {g i : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (Q : ℕ → Fin D → R) (m : R) :
    Kills G τ (g + 1) (prR G Q m i F) := kills_prop hF m (Q i)

theorem kills_lt {g s : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (W : ℕ → Fin D → R) :
    Kills G τ (g + 1) (ltR G W s F) := kills_after_letter hF W s

theorem kills_cp {g i s : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (W Q : ℕ → Fin D → R) :
    Kills G τ g (cpR W Q i s F) := kills_after_dot hF _ s

omit [Invertible (2 : R)] in
theorem local_pr {i : ℕ} {F : Rest R A D} (hF : Local F) (Q : ℕ → Fin D → R) (m : R) :
    Local (prR G Q m i F) := local_prop hF _

omit [Invertible (2 : R)] in
theorem letterAt_dep (W : ℕ → Fin D → R) (z : ℕ) (β β' : ℕ → Fin D) (hz : z ≤ 9)
    (h : ∀ i < 2, z = 8 + i ∨ z = 6 + i → β i = β' i) : letterAt W z β = letterAt W z β' :=
  letterAt_congr W z β β' h hz

omit [Invertible (2 : R)] in
theorem local_lt {s : ℕ} (hs : s < 5) {F : Rest R A D} (hF : Local F) (W : ℕ → Fin D → R) :
    Local (ltR G W s F) :=
  local_after hF hs fun z β β' hz h => by rw [mulLetter, mulLetter, letterAt_dep W z β β' hz h]

omit [Invertible (2 : R)] in
theorem local_cp {i s : ℕ} (hs : s < 5) {F : Rest R A D} (hF : Local F) (W Q : ℕ → Fin D → R) :
    Local (cpR W Q i s F) :=
  local_after hF hs fun z β β' hz h => by rw [dotLetter, dotLetter, letterAt_dep W z β β' hz h]

theorem fits_line {g i : ℕ} {F : Rests R A D} (hF : Fits G τ g F) (W Q : ℕ → Fin D → R)
    (m x : R) : Fits G τ (g + 1) (lineRests G W Q m x i F) where
  k0 := by
    have a := (kills_pr (i := i) hF.k0 Q m).smul x
    have b := (kills_lt (s := 3) hF.k1 W).smul x
    have c := (kills_pr (i := i) (kills_cp (i := i) (s := 3) hF.k1 W Q) Q m).smul 2
    have d := (kills_lt (s := 4) hF.k2 W).smul x
    have e := (kills_pr (i := i) (kills_cp (i := i) (s := 4) hF.k2 W Q) Q m).smul 2
    have f := kills_lt (s := 3) (kills_lt (s := 4) (kills_pr (i := i) hF.k3 Q m) W) W
    have f' := (kills_lt (s := 4) (kills_lt (s := 3) (kills_pr (i := i) hF.k3 Q m) W) W).smul (-1)
    have h := (kills_lt (s := 4) (kills_cp (i := i) (s := 3) hF.k3 W Q) W).smul 2
    have h' := (kills_lt (s := 3) (kills_cp (i := i) (s := 4) hF.k3 W Q) W).smul (-2)
    exact (((((((a.add (b.mono (by omega))).add (c.mono (by omega))).add (d.mono (by omega))).add
      (e.mono (by omega))).add (f.mono (by omega))).add (f'.mono (by omega))).add
        (h.mono (by omega))).add (h'.mono (by omega))
  k1 := by
    have a := (kills_pr (i := i) hF.k1 Q m).smul x
    have b := (kills_lt (s := 4) hF.k3 W).smul x
    have c := (kills_pr (i := i) (kills_cp (i := i) (s := 4) hF.k3 W Q) Q m).smul 2
    exact (a.add (b.mono (by omega))).add (c.mono (by omega))
  k2 := by
    have a := (kills_pr (i := i) hF.k2 Q m).smul x
    have b := (kills_lt (s := 3) hF.k3 W).smul (-x)
    have c := (kills_pr (i := i) (kills_cp (i := i) (s := 3) hF.k3 W Q) Q m).smul (-2)
    exact (a.add (b.mono (by omega))).add (c.mono (by omega))
  k3 := (kills_pr hF.k3 Q m).smul x
  l0 := by
    have p {F : Rest R A D} (h : Local F) : Local (prR G Q m i F) := local_pr h Q m
    have t {F : Rest R A D} {s : ℕ} (hs : s < 5) (h : Local F) : Local (ltR G W s F) :=
      local_lt hs h W
    have c {F : Rest R A D} {s : ℕ} (hs : s < 5) (h : Local F) : Local (cpR W Q i s F) :=
      local_cp hs h W Q
    have h3 : 3 < 5 := by norm_num
    have h4 : 4 < 5 := by norm_num
    exact ((((((((p hF.l0).smul x).add ((t h3 hF.l1).smul x)).add ((p (c h3 hF.l1)).smul 2)).add
      ((t h4 hF.l2).smul x)).add ((p (c h4 hF.l2)).smul 2)).add (t h3 (t h4 (p hF.l3)))).add
        ((t h4 (t h3 (p hF.l3))).smul (-1))).add ((t h4 (c h3 hF.l3)).smul 2) |>.add
          ((t h3 (c h4 hF.l3)).smul (-2))
  l1 := (((local_pr hF.l1 Q m).smul x).add ((local_lt (by norm_num) hF.l3 W).smul x)).add
    ((local_pr (local_cp (by norm_num) hF.l3 W Q) Q m).smul 2)
  l2 := (((local_pr hF.l2 Q m).smul x).add ((local_lt (by norm_num) hF.l3 W).smul (-x))).add
    ((local_pr (local_cp (by norm_num) hF.l3 W Q) Q m).smul (-2))
  l3 := (local_pr hF.l3 Q m).smul x
  none h := absurd h (Nat.succ_ne_zero g)

theorem tot_zero (X : Cols R) : tot G V i₀ (0 : Rest R A D) X = 0 := by
  have h := tot_smul (G := G) (V := V) (i₀ := i₀) (0 : R) (0 : Rest R A D) X
  rwa [zero_smul, zero_mul] at h

/-! ### The line -/

section Line

variable [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
  {W Q : ℕ → Fin D → R} {e : ℕ → ℕ → R} {E : Data R} (hE : IsData V W Q e E)

include hD hτ hE

/-- **The value of the four families after a line with all insertions.** -/
theorem tot_lineC {g i : ℕ} (hi : i < 6) {F : Rests R A D} (hF : Fits G τ g F)
    {X : Quad R} (hX : GoodQ P X) :
    totQ G V i₀ F (E.lineC e i g X) =
      totQ G V i₀ (lineRests G W Q E.mass (E.x i) i F) X := by
  have m3 : 3 ∈ insert 3 (insert 4 P) := by simp
  have m4 : 4 ∈ insert 3 (insert 4 P) := by simp
  have m34 : 4 ∈ (insert 3 (insert 4 P)).erase 3 := by simp
  have m43 : 3 ∈ (insert 3 (insert 4 P)).erase 4 := by simp
  have m1 : 4 ∈ insert 4 P := by simp
  have m2 : 3 ∈ insert 3 P := by simp
  have n3 : 3 < 5 := by norm_num
  have n4 : 4 < 5 := by norm_num
  have pr {f : Rest R A D} {n h : ℕ} (hf : Kills G τ n f) (hn : n ≤ h) {P : Finset ℕ} {Y : Cols R}
      (hY : Good P Y) : tot G V i₀ f (E.propC h i Y) = tot G V i₀ (prR G Q E.mass i f) Y :=
    tot_propC hD hτ hE hi hn hf hY
  have lt {f : Rest R A D} {n h s : ℕ} (hf : Kills G τ n f) (hl : Local f) (hn : n ≤ h)
      (hs : s < 5) {P : Finset ℕ} (hP : s ∈ P) {Y : Cols R} (hY : Good P Y) :
      tot G V i₀ f (E.letterC h s Y) = tot G V i₀ (ltR G W s f) Y :=
    tot_letterC hD hτ hE hs hP hn hf hl hY
  have cp {f : Rest R A D} {n s : ℕ} (hf : Kills G τ n f) (hl : Local f)
      (hs : s < 5) {P : Finset ℕ} (hP : s ∈ P) {Y : Cols R} (hY : Good P Y) :
      tot G V i₀ f (compC (E.line i) (e i) s Y) = tot G V i₀ (cpR W Q i s f) Y :=
    tot_compC hE hi hs hP hf hl hY
  have ct {f : Rest R A D} {n h : ℕ} (hf : Kills G τ n f) (hn : n ≤ h) {P : Finset ℕ} {Y : Cols R}
      (hY : Good P Y) : tot G V i₀ f (cutC h Y) = tot G V i₀ f Y := tot_cutC hD hτ hn hf hY
  have kp {f : Rest R A D} {n : ℕ} (hf : Kills G τ n f) :
      Kills G τ (n + 1) (prR G Q E.mass i f) := kills_pr hf Q E.mass
  have lp {f : Rest R A D} (hf : Local f) : Local (prR G Q E.mass i f) := local_pr hf Q E.mass
  have gp (h : ℕ) {P : Finset ℕ} {Y : Cols R} (hY : Good P Y) : Good P (E.propC h i Y) :=
    good_propC h i hY
  have gt (h : ℕ) {s : ℕ} (hs : s < 5) {P : Finset ℕ} (hP : s ∈ P) {Y : Cols R} (hY : Good P Y) :
      Good (P.erase s) (E.letterC h s Y) := good_letterC G hD hτ hE h hs hP hY
  have gc (h : ℕ) {P : Finset ℕ} {Y : Cols R} (hY : Good P Y) : Good P (cutC h Y) :=
    good_cutC h hY
  obtain ⟨k0, k1, k2, k3, l0, l1, l2, l3, hz⟩ := hF
  obtain ⟨g0, g1, g2, g3⟩ := hX
  have e1 := pr k3 le_rfl g3
  have e2 := lt k3 l3 le_rfl n4 m1 g1
  have e3 := lt k3 l3 le_rfl n3 m2 g2
  have e4 := ((pr k3 le_rfl (gt (g + 1) n4 m34 (gt (g + 3) n3 m3 g0))).trans
    (lt (kp k3) (lp l3) le_rfl n4 m34 (gt (g + 3) n3 m3 g0))).trans
      (lt (kills_lt (kp k3) W) (local_lt n4 (lp l3) W) (by omega) n3 m3 g0)
  have e5 := ((pr k3 le_rfl (gt (g + 1) n3 m43 (gt (g + 3) n4 m4 g0))).trans
    (lt (kp k3) (lp l3) le_rfl n3 m43 (gt (g + 3) n4 m4 g0))).trans
      (lt (kills_lt (kp k3) W) (local_lt n3 (lp l3) W) (by omega) n4 m4 g0)
  have e6 := ((cp k3 l3 n4 m1 (gc g (gp (g + 1) g1))).trans
    (ct (kills_cp k3 W Q) le_rfl (gp (g + 1) g1))).trans (pr (kills_cp k3 W Q) (by omega) g1)
  have e7 := ((cp k3 l3 n3 m2 (gc g (gp (g + 1) g2))).trans
    (ct (kills_cp k3 W Q) le_rfl (gp (g + 1) g2))).trans (pr (kills_cp k3 W Q) (by omega) g2)
  have e8 := ((cp k3 l3 n3 m43 (gc g (gt (g + 3) n4 m4 g0))).trans
    (ct (kills_cp k3 W Q) le_rfl (gt (g + 3) n4 m4 g0))).trans
      (lt (kills_cp k3 W Q) (local_cp n3 l3 W Q) (by omega) n4 m4 g0)
  have e9 := ((cp k3 l3 n4 m34 (gc g (gt (g + 3) n3 m3 g0))).trans
    (ct (kills_cp k3 W Q) le_rfl (gt (g + 3) n3 m3 g0))).trans
      (lt (kills_cp k3 W Q) (local_cp n4 l3 W Q) (by omega) n3 m3 g0)
  have a1 := pr k1 le_rfl g1
  have a2 := (ct k1 le_rfl (gt (g + 3) n3 m3 g0)).trans (lt k1 l1 (by omega) n3 m3 g0)
  have a3 := ((cp k1 l1 n3 m3 (gc (g + 1) (gp (g + 2) g0))).trans
    (ct (kills_cp k1 W Q) le_rfl (gp (g + 2) g0))).trans (pr (kills_cp k1 W Q) (by omega) g0)
  have b1 := pr k2 le_rfl g2
  have b2 := (ct k2 le_rfl (gt (g + 3) n4 m4 g0)).trans (lt k2 l2 (by omega) n4 m4 g0)
  have b3 := ((cp k2 l2 n4 m4 (gc (g + 1) (gp (g + 2) g0))).trans
    (ct (kills_cp k2 W Q) le_rfl (gp (g + 2) g0))).trans (pr (kills_cp k2 W Q) (by omega) g0)
  have c0 := pr k0 le_rfl g0
  by_cases h0 : g = 0
  · obtain ⟨z0, z1, z2⟩ := hz h0
    rw [z0] at c0
    rw [z1] at a1 a2 a3
    rw [z2] at b1 b2 b3
    rw [tot_zero] at c0 a1 a2 a3 b1 b2 b3
    simp only [totQ, Data.lineC, h0, ite_true, lineRests, z0, z1, z2, tot_zero, cols_sub, map_add,
      map_smul, smul_eq_mul, tot_add, tot_smul, ← c0, ← a1, ← a2, ← a3, ← b1, ← b2, ← b3]
    subst h0
    simp only [zero_add] at *
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  · simp only [totQ, Data.lineC, h0, ite_false, lineRests, cols_sub, map_add,
      map_smul, smul_eq_mul, tot_add, tot_smul]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, a1, a2, a3, b1, b2, b3, c0]
    ring

/-- The four families stay legal. -/
theorem good_lineC (hD' : Gammas R A D) {i : ℕ} (hi : i < 6) (g : ℕ) (h3 : 3 ∉ P) (h4 : 4 ∉ P)
    {X : Quad R} (hX : GoodQ P X) : GoodQ P (E.lineC e i g X) := by
  have m3 : 3 ∈ insert 3 (insert 4 P) := by simp
  have m4 : 4 ∈ insert 3 (insert 4 P) := by simp
  have n3 : 3 < 5 := by norm_num
  have n4 : 4 < 5 := by norm_num
  have s1 : P ⊆ ((insert 3 (insert 4 P)).erase 3).erase 4 := by
    intro a ha
    simp only [mem_erase, mem_insert]
    exact ⟨fun h => h4 (h ▸ ha), fun h => h3 (h ▸ ha), .inr (.inr ha)⟩
  have s2 : P ⊆ ((insert 3 (insert 4 P)).erase 4).erase 3 := by rwa [erase_right_comm]
  have s3 : insert 4 P ⊆ (insert 3 (insert 4 P)).erase 3 := by
    intro a ha
    refine mem_erase.2 ⟨?_, mem_insert_of_mem ha⟩
    rcases mem_insert.1 ha with rfl | ha
    · norm_num
    · exact fun h => h3 (h ▸ ha)
  have s4 : insert 3 P ⊆ (insert 3 (insert 4 P)).erase 4 := by
    intro a ha
    simp only [mem_erase, mem_insert] at ha ⊢
    rcases ha with rfl | ha
    · exact ⟨by norm_num, .inl rfl⟩
    · exact ⟨fun h => h4 (h ▸ ha), .inr (.inr ha)⟩
  have s5 : P ⊆ (insert 4 P).erase 4 := by rw [erase_insert h4]
  have s6 : P ⊆ (insert 3 P).erase 3 := by rw [erase_insert h3]
  have m34 : 4 ∈ (insert 3 (insert 4 P)).erase 3 := s3 (mem_insert_self 4 P)
  have m43 : 3 ∈ (insert 3 (insert 4 P)).erase 4 := s4 (mem_insert_self 3 P)
  have m1 : 4 ∈ insert 4 P := mem_insert_self 4 P
  have m2 : 3 ∈ insert 3 P := mem_insert_self 3 P
  have gt (h : ℕ) {s : ℕ} (hs : s < 5) {P : Finset ℕ} (hP : s ∈ P) {Y : Cols R} (hY : Good P Y) :
      Good (P.erase s) (E.letterC h s Y) := good_letterC hD' hD hτ hE h hs hP hY
  have gm {s : ℕ} (hs : s < 5) {P : Finset ℕ} (hP : s ∈ P) {Y : Cols R} (hY : Good P Y) :
      Good (P.erase s) (compC (E.line i) (e i) s Y) := good_compC hD' τ hE hi hs hP hY
  obtain ⟨g0, g1, g2, g3⟩ := hX
  have b1 := good_propC (E := E) (g + 1) i g1
  have b2 := good_propC (E := E) (g + 1) i g2
  have c1 := gt (g + 3) n3 m3 g0
  have c2 := gt (g + 3) n4 m4 g0
  have a0 := good_propC (E := E) (g + 2) i g0
  have a := good_cutC (g + 1) a0
  have t3 : Good P (E.x i • (E.propC g i X.s3 + E.letterC g 4 X.s1 - E.letterC g 3 X.s2) +
      E.propC g i (E.letterC (g + 1) 4 (E.letterC (g + 3) 3 X.s0) -
        E.letterC (g + 1) 3 (E.letterC (g + 3) 4 X.s0)) +
      (2 : R) • (compC (E.line i) (e i) 4 (cutC g (E.propC (g + 1) i X.s1)) -
        compC (E.line i) (e i) 3 (cutC g (E.propC (g + 1) i X.s2)) +
        compC (E.line i) (e i) 3 (cutC g (E.letterC (g + 3) 4 X.s0)) -
        compC (E.line i) (e i) 4 (cutC g (E.letterC (g + 3) 3 X.s0)))) := by
    have u1 := (gt g n4 m1 g1).anti s5
    have u2 := (gt g n3 m2 g2).anti s6
    have u3 := (gt (g + 1) n4 m34 c1).anti s1
    have u4 := (gt (g + 1) n3 m43 c2).anti s2
    have u5 := (gm n4 m1 (good_cutC g b1)).anti s5
    have u6 := (gm n3 m2 (good_cutC g b2)).anti s6
    have u7 := (gm n3 m43 (good_cutC g c2)).anti s2
    have u8 := (gm n4 m34 (good_cutC g c1)).anti s1
    exact ((((good_propC g i g3).add u1).sub u2).smul _).add (good_propC g i (u3.sub u4)) |>.add
      ((((u5.sub u6).add u7).sub u8).smul _)
  rw [Data.lineC]
  split_ifs with h0
  · exact ⟨good_zero, good_zero, good_zero, t3⟩
  · exact ⟨a0.smul _, ((b1.add ((good_cutC (g + 1) c1).anti s3)).smul _).add
      (((gm n3 m3 a).anti s3).smul _), ((b2.add ((good_cutC (g + 1) c2).anti s4)).smul _).add
        (((gm n4 m4 a).anti s4).smul _), t3⟩

end Line

end QED.FourLoop.TraceBlade.Code

end
