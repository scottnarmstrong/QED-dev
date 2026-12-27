/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueRows

/-!
# The main electron loop of the dressed polarization

The integrands of the two-loop graphs and of the nine dressed graphs, written with the trace of the
main electron loop. This trace depends on the loop momentum `x`, on the momentum `q` of the inner
photon and on its two indices. The graphs differ only in the factor that replaces the inner photon.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open Matrix QED.Dirac QED.OneLoop
open QED.TwoLoop.Bridge QED.GradedProof
variable {t G d s : ℕ}

/-! ### Words with four vertices -/

/-- The factor of one electron vertex and the line after it. -/
def packetAt (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (w : Word t G)
    (p : Slot w.length s → CVec) (u : Paint s) (y : Gauge G) (i : Slot w.length s) : Mat :=
  insertion P D (tint u i) y (p i) (rule B w i) * prop P ε (tint u i) (p i)

/-- The factor of the closed loops other than the main one. -/
def sideLoops (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (w : Word t G)
    (p : Slot w.length s → CVec) (u : Paint s) (y : Gauge G) : ℂ :=
  ∑ a : Fin s × Fin 2 → Idx, ∏ j, packetAt P D ε B w p u y (.inr j) (a j) (a (j.1,advance j.2))

/-- The photon lines and photon counterterms. -/
def photonLines (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (q : Row t → CVec)
    (y : Gauge G) : ℂ :=
  (∏ i, photonV P D (q (B.transfer i)) (y (B.tree i 0)) (y (B.tree i 1))) *
    ∏ j, bridge P ε (q (B.wire j)) (y (send j)) (y (take j))

theorem cycle_four {s : ℕ} (M : Slot 4 s → Mat) :
    (∑ a : Indices 4 s, ∏ i, M i (a i) (a (nextSlot i))) =
      (∑ b : Fin s × Fin 2 → Idx, ∏ j, M (.inr j) (b j) (b (j.1,advance j.2))) *
        (M (.inl 0) * M (.inl 1) * M (.inl 2) * M (.inl 3)).trace := by
  let v : Word 1 0 := [⟨none,![0]⟩,⟨none,![1]⟩,⟨none,![2]⟩,⟨none,![3]⟩]
  let K : Step 1 0 → Mat := fun e => if e.offset 0 = 0 then M (.inl 0) else
    if e.offset 0 = 1 then M (.inl 1) else if e.offset 0 = 2 then M (.inl 2) else M (.inl 3)
  have h := slot_sum (s := s) v (by decide) M K (fun j => M (.inr j))
    (fun i => by
      change M (.inl i) = K (v.get i)
      change Fin 4 at i
      fin_cases i <;> rfl) (fun _ => rfl)
  refine h.trans (congrArg _ (congrArg Matrix.trace ?_))
  change K _ * (K _ * (K _ * (K _ * 1))) = _
  rw [mul_one, ← mul_assoc, ← mul_assoc]
  rfl

/-- The integrand of a word with four vertices is a trace. -/
theorem integrand_four (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (a b c e : Step t G)
    (o : Fin 2 → Idx) (p : Slot 4 s → CVec) (q : Row t → CVec) :
    integrand P D ε B [a,b,c,e] o p q = ∑ u : Paint s, coefficient P u *
      ∑ y : PinnedAt G o, photonLines P D ε B q y.1 *
        (sideLoops P D ε B [a,b,c,e] p u y.1 *
          (packetAt P D ε B [a,b,c,e] p u y.1 (.inl (0 : Fin 4)) *
            packetAt P D ε B [a,b,c,e] p u y.1 (.inl (1 : Fin 4)) *
            packetAt P D ε B [a,b,c,e] p u y.1 (.inl (2 : Fin 4)) *
            packetAt P D ε B [a,b,c,e] p u y.1 (.inl (3 : Fin 4))).trace) := by
  refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  have h := cycle_four (packetAt P D ε B [a,b,c,e] p u y.1)
  unfold sideLoops
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [component, photonLines, ← Finset.mul_sum]
  refine congrArg _ ?_
  simp only [packetAt, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rfl

/-! ### Sums over flavours and indices -/

theorem paint_zero (F : Paint 0 → ℂ) : ∑ u, F u = ∑ f : Fields, F (fun _ => f) := by
  let E : Fields ≃ Paint 0 :=
    ⟨fun f _ => f, fun u => u (.inl ()), fun _ => rfl, fun u => by
      funext i; rcases i with i | i
      · rfl
      · exact i.elim0⟩
  exact (E.sum_comp F).symm

theorem paint_one (F : Paint 1 → ℂ) :
    ∑ u, F u = ∑ f : Fields, ∑ g : Fields, F (Sum.elim (fun _ => f) (fun _ => g)) := by
  let E : Fields × Fields ≃ Paint 1 :=
    ⟨fun f => Sum.elim (fun _ => f.1) (fun _ => f.2), fun u => (u (.inl ()), u (.inr 0)),
      fun _ => rfl, fun u => by
      funext i; rcases i with i | i
      · rfl
      · rw [Subsingleton.elim i 0]; rfl⟩
  exact (E.sum_comp F).symm.trans (Fintype.sum_prod_type _)

/-- The indices with one inner photon. -/
def one (o : Fin 2 → Idx) (α β : Idx) : Gauge 1 :=
  Sum.elim o (Sum.elim (fun _ => α) (fun _ => β))

/-- The indices with two inner photon lines: `α`, `β` on the main loop, `α'`, `β'` at the inner
polarization. -/
def two (o : Fin 2 → Idx) (α β α' β' : Idx) : Gauge 2 :=
  Sum.elim o (Sum.elim ![α,β'] ![α',β])

theorem pinned_one (o : Fin 2 → Idx) (F : Gauge 1 → ℂ) :
    ∑ y : PinnedAt 1 o, F y.1 = ∑ α, ∑ β, F (one o α β) := by
  let E : Idx × Idx ≃ PinnedAt 1 o :=
    ⟨fun a => ⟨one o a.1 a.2, fun _ => rfl⟩, fun y => (y.1 (send 0), y.1 (take 0)),
      fun _ => rfl, fun y => by
      apply Subtype.ext
      funext i; rcases i with i | i | i
      · exact (y.2 i).symm
      · rw [Subsingleton.elim i 0]; rfl
      · rw [Subsingleton.elim i 0]; rfl⟩
  exact (E.sum_comp fun y => F y.1).symm.trans (Fintype.sum_prod_type _)

theorem pinned_two (o : Fin 2 → Idx) (F : Gauge 2 → ℂ) :
    ∑ y : PinnedAt 2 o, F y.1 = ∑ α, ∑ β, ∑ α', ∑ β', F (two o α β α' β') := by
  let E : Idx × Idx × Idx × Idx ≃ PinnedAt 2 o :=
    ⟨fun a => ⟨two o a.1 a.2.1 a.2.2.1 a.2.2.2, fun _ => rfl⟩,
      fun y => (y.1 (send 0), y.1 (take 1), y.1 (take 0), y.1 (send 1)),
      fun _ => rfl, fun y => by
      apply Subtype.ext
      funext i; rcases i with i | i | i
      · exact (y.2 i).symm
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl⟩
  refine (E.sum_comp fun y => F y.1).symm.trans ?_
  simp only [Fintype.sum_prod_type]
  rfl

/-! ### The main loop -/

/-- An electron line on the contour, with real shift `r`. -/
def lineAt (P : Params) (f : Fields) (r v : Vec) : Mat := prop P 0 f (bend r v)

/-- The main loop with the external photon `1` before the inner photon. -/
def loop0 (P : Params) (k : Vec) (o : Fin 2 → Idx) (α β : Idx) (f : Fields) (x q : Vec) : ℂ :=
  (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P (o 1) * lineAt P f 0 x) *
    (gaugeV P α * lineAt P f 0 (x+q)) * (gaugeV P β * lineAt P f 0 x)).trace

/-- The main loop with the external photon `1` between the ends of the inner photon. -/
def loop1 (P : Params) (k : Vec) (o : Fin 2 → Idx) (α β : Idx) (f : Fields) (x q : Vec) : ℂ :=
  (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P α * lineAt P f (-k) (x+q)) *
    (gaugeV P (o 1) * lineAt P f 0 (x+q)) * (gaugeV P β * lineAt P f 0 x)).trace

/-- The main loop with the external photon `1` after the inner photon. -/
def loop2 (P : Params) (k : Vec) (o : Fin 2 → Idx) (α β : Idx) (f : Fields) (x q : Vec) : ℂ :=
  (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P α * lineAt P f (-k) (x+q)) *
    (gaugeV P β * lineAt P f (-k) x) * (gaugeV P (o 1) * lineAt P f 0 x)).trace

/-- The three traces, indexed by the position of the external photon `1`. -/
def loopAt : Fin 3 → Params → Vec → (Fin 2 → Idx) → Idx → Idx → Fields → Vec → Vec → ℂ :=
  ![loop0, loop1, loop2]

/-- The sum over the flavours of the main loop. -/
def mainLoop (j : Fin 3) (P : Params) (k : Vec) (o : Fin 2 → Idx) (α β : Idx) (x q : Vec) : ℂ :=
  ∑ f, ((flavors P).coeff f : ℂ) * loopAt j P k o α β f x q

/-- The inner electron loop of one flavour, with loop momentum `l`. -/
def innerAt (P : Params) (q l : Vec) (α β : Idx) (f : Fields) : ℂ :=
  (gaugeV P α * lineAt P f 0 l * (gaugeV P β * lineAt P f 0 (q+l))).trace

/-- The inner electron loop, with loop momentum `l`. -/
def innerLoop (P : Params) (α β : Idx) (q l : Vec) : ℂ :=
  ∑ f, ((flavors P).coeff f : ℂ) * innerAt P q l α β f

/-! ### The integrands -/

section
variable (P : Params) (D : Ct) (k : Vec) (o : Fin 2 → Idx)

theorem wire1_zero (x : Loops 2) : atWire x (![0] : Row 1) = 0 := by simp [atWire, realize]
theorem wire1_one (x : Loops 2) : atWire x (![1] : Row 1) = x 1 := by
  simp [atWire, realize, Fin.tail]
theorem wire1_neg (x : Loops 2) : atWire x (![-1] : Row 1) = -x 1 := by
  simp [atWire, realize, Fin.tail]
theorem wire2_00 (x : Loops 3) : atWire x (![0,0] : Row 2) = 0 := by
  simp [atWire, realize, Fin.sum_univ_two]
theorem wire2_10 (x : Loops 3) : atWire x (![1,0] : Row 2) = x 1 := by
  simp [atWire, realize, Fin.tail, Fin.sum_univ_two]
theorem wire2_01 (x : Loops 3) : atWire x (![0,1] : Row 2) = x 2 := by
  simp [atWire, realize, Fin.tail, Fin.sum_univ_two]
theorem wire2_11 (x : Loops 3) : atWire x (![1,1] : Row 2) = x 1 + x 2 := by
  simp [atWire, realize, Fin.tail, Fin.sum_univ_two]

theorem coefficient_zero (f : Fields) :
    coefficient (s := 0) P (fun _ => f) = ((flavors P).coeff f : ℂ) := by
  simp [coefficient]

theorem coefficient_one (f g : Fields) :
    coefficient (s := 1) P (Sum.elim (fun _ => f) (fun _ => g)) =
      ((flavors P).coeff f : ℂ) * ((flavors P).coeff g : ℂ) := by
  simp [coefficient]

theorem side_zero (B : Env t G d 0) (w : Word t G) (p : Slot w.length 0 → CVec)
    (u : Paint 0) (y : Gauge G) : sideLoops P D 0 B w p u y = 1 := by
  unfold sideLoops
  rw [Fintype.sum_unique]
  exact Finset.prod_of_isEmpty _

theorem side_one (B : Env t G d 1) (w : Word t G) (p : Slot w.length 1 → CVec)
    (u : Paint 1) (y : Gauge G) : sideLoops P D 0 B w p u y =
      (packetAt P D 0 B w p u y (.inr (0,0)) * packetAt P D 0 B w p u y (.inr (0,1))).trace := by
  unfold sideLoops
  let E : Idx × Idx ≃ (Fin 1 × Fin 2 → Idx) :=
    ⟨fun a => fun j => ![a.1,a.2] j.2, fun a => (a (0,0), a (0,1)), fun _ => rfl, fun a => by
      funext ⟨i,j⟩
      rw [Subsingleton.elim i 0]
      fin_cases j <;> rfl⟩
  rw [← E.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_unique, Fin.prod_univ_two]
  rfl

/-- The sum over flavours and indices with one inner photon. -/
theorem gather_one (A : Gauge 1 → ℂ) (R T : Paint 0 → Gauge 1 → ℂ) (Y : Idx → Idx → ℂ)
    (L : Idx → Idx → Fields → ℂ) (hA : ∀ α β, A (one o α β) = Y α β) (hR : ∀ u y, R u y = 1)
    (hT : ∀ α β f, T (fun _ => f) (one o α β) = L α β f) :
    (∑ u : Paint 0, coefficient P u * ∑ y : PinnedAt 1 o, A y.1 * (R u y.1 * T u y.1)) =
      ∑ α, ∑ β, Y α β * ∑ f, ((flavors P).coeff f : ℂ) * L α β f := by
  rw [paint_zero]
  simp_rw [hR, one_mul, coefficient_zero]
  have h (f : Fields) : (∑ y : PinnedAt 1 o, A y.1 * T (fun _ => f) y.1) =
      ∑ α, ∑ β, Y α β * L α β f := by
    rw [pinned_one o (fun y => A y * T (fun _ => f) y)]
    simp only [hA, hT]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _

/-- The sum over flavours and indices with two photon lines and no inner loop. -/
theorem gather_two (A : Gauge 2 → ℂ) (R T : Paint 0 → Gauge 2 → ℂ) (Y : Idx → Idx → Idx → Idx → ℂ)
    (L : Idx → Idx → Fields → ℂ) (hA : ∀ α β α' β', A (two o α β α' β') = Y α β α' β')
    (hR : ∀ u y, R u y = 1) (hT : ∀ α β α' β' f, T (fun _ => f) (two o α β α' β') = L α β f) :
    (∑ u : Paint 0, coefficient P u * ∑ y : PinnedAt 2 o, A y.1 * (R u y.1 * T u y.1)) =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β') * ∑ f, ((flavors P).coeff f : ℂ) * L α β f := by
  rw [paint_zero]
  simp_rw [hR, one_mul, coefficient_zero]
  have h (f : Fields) : (∑ y : PinnedAt 2 o, A y.1 * T (fun _ => f) y.1) =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β') * L α β f := by
    rw [pinned_two o (fun y => A y * T (fun _ => f) y)]
    simp only [hA, hT, Finset.sum_mul]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _

/-- The sum over flavours and indices with two photon lines and an inner loop. -/
theorem gather_loop (A : Gauge 2 → ℂ) (R T : Paint 1 → Gauge 2 → ℂ)
    (Y : Idx → Idx → Idx → Idx → ℂ) (Q : Idx → Idx → Fields → ℂ) (L : Idx → Idx → Fields → ℂ)
    (hA : ∀ α β α' β', A (two o α β α' β') = Y α β α' β')
    (hR : ∀ α β α' β' f g, R (Sum.elim (fun _ => f) (fun _ => g)) (two o α β α' β') = Q α' β' g)
    (hT : ∀ α β α' β' f g, T (Sum.elim (fun _ => f) (fun _ => g)) (two o α β α' β') = L α β f) :
    (∑ u : Paint 1, coefficient P u * ∑ y : PinnedAt 2 o, A y.1 * (R u y.1 * T u y.1)) =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β' * ∑ g, ((flavors P).coeff g : ℂ) * Q α' β' g) *
        ∑ f, ((flavors P).coeff f : ℂ) * L α β f := by
  rw [paint_one]
  simp_rw [coefficient_one]
  have h (f g : Fields) : (∑ y : PinnedAt 2 o, A y.1 *
      (R (Sum.elim (fun _ => f) (fun _ => g)) y.1 * T (Sum.elim (fun _ => f) (fun _ => g)) y.1)) =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β' * Q α' β' g) * L α β f := by
    rw [pinned_two o (fun y => A y * (R (Sum.elim (fun _ => f) (fun _ => g)) y *
      T (Sum.elim (fun _ => f) (fun _ => g)) y))]
    simp only [hA, hR, hT, Finset.sum_mul, mul_assoc]
  have hq (α β : Idx) : (∑ α', ∑ β', Y α β α' β' * ∑ g, ((flavors P).coeff g : ℂ) * Q α' β' g) =
      ∑ g, ((flavors P).coeff g : ℂ) * ∑ α', ∑ β', Y α β α' β' * Q α' β' g := by
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _
  simp_rw [h, hq, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  have hc (F : Fields → Fields → Idx → Idx → ℂ) :
      ∑ f, ∑ g, ∑ α, ∑ β, F f g α β = ∑ α, ∑ β, ∑ g, ∑ f, F f g α β := by
    calc _ = ∑ f, ∑ α, ∑ β, ∑ g, F f g α β := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ f, ∑ g, F f g α β := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
  rw [hc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
  ring

theorem reduce_one (B : Env 1 1 0 0) (a b c e : Step 1 1) (p : Slot 4 0 → CVec) (q : Row 1 → CVec)
    (Y : Idx → Idx → ℂ) (L : Idx → Idx → Fields → ℂ)
    (hA : ∀ α β, photonLines P D 0 B q (one o α β) = Y α β)
    (hT : ∀ α β f, (packetAt P D 0 B [a,b,c,e] p (fun _ => f) (one o α β) (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (one o α β) (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (one o α β) (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (one o α β) (.inl (3 : Fin 4))).trace = L α β f) :
    integrand P D 0 B [a,b,c,e] o p q =
      ∑ α, ∑ β, Y α β * ∑ f, ((flavors P).coeff f : ℂ) * L α β f :=
  (integrand_four P D 0 B a b c e o p q).trans
    (gather_one P o (photonLines P D 0 B q) (sideLoops P D 0 B [a,b,c,e] p)
      (fun u y => (packetAt P D 0 B [a,b,c,e] p u y (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (3 : Fin 4))).trace) Y L hA
      (fun _ _ => side_zero _ _ _ _ _ _ _) hT)

theorem reduce_two (B : Env 1 2 1 0) (a b c e : Step 1 2) (p : Slot 4 0 → CVec) (q : Row 1 → CVec)
    (Y : Idx → Idx → Idx → Idx → ℂ) (L : Idx → Idx → Fields → ℂ)
    (hA : ∀ α β α' β', photonLines P D 0 B q (two o α β α' β') = Y α β α' β')
    (hT : ∀ α β α' β' f,
      (packetAt P D 0 B [a,b,c,e] p (fun _ => f) (two o α β α' β') (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (two o α β α' β') (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (two o α β α' β') (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (fun _ => f) (two o α β α' β') (.inl (3 : Fin 4))).trace =
          L α β f) :
    integrand P D 0 B [a,b,c,e] o p q =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β') * ∑ f, ((flavors P).coeff f : ℂ) * L α β f :=
  (integrand_four P D 0 B a b c e o p q).trans
    (gather_two P o (photonLines P D 0 B q) (sideLoops P D 0 B [a,b,c,e] p)
      (fun u y => (packetAt P D 0 B [a,b,c,e] p u y (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (3 : Fin 4))).trace) Y L hA
      (fun _ _ => side_zero _ _ _ _ _ _ _) hT)

theorem reduce_loop (B : Env 2 2 0 1) (a b c e : Step 2 2) (p : Slot 4 1 → CVec)
    (q : Row 2 → CVec) (Y : Idx → Idx → Idx → Idx → ℂ) (Q L : Idx → Idx → Fields → ℂ)
    (hA : ∀ α β α' β', photonLines P D 0 B q (two o α β α' β') = Y α β α' β')
    (hR : ∀ α β α' β' f g,
      (packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inr (0,0)) *
        packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inr (0,1))).trace = Q α' β' g)
    (hT : ∀ α β α' β' f g, (packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p (Sum.elim (fun _ => f) (fun _ => g))
          (two o α β α' β') (.inl (3 : Fin 4))).trace =
          L α β f) :
    integrand P D 0 B [a,b,c,e] o p q =
      ∑ α, ∑ β, (∑ α', ∑ β', Y α β α' β' * ∑ g, ((flavors P).coeff g : ℂ) * Q α' β' g) *
        ∑ f, ((flavors P).coeff f : ℂ) * L α β f :=
  (integrand_four P D 0 B a b c e o p q).trans
    (gather_loop P o (photonLines P D 0 B q) (sideLoops P D 0 B [a,b,c,e] p)
      (fun u y => (packetAt P D 0 B [a,b,c,e] p u y (.inl (0 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (1 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (2 : Fin 4)) *
        packetAt P D 0 B [a,b,c,e] p u y (.inl (3 : Fin 4))).trace) Y Q L hA
      (fun α β α' β' f g => (side_one _ _ _ _ _ _ _).trans (hR α β α' β' f g)) hT)

theorem contour_single_0 (x : Loops 2) :
    onContour P D env_single single_0 shift0 k o x =
      ∑ α, ∑ β, bridge P 0 (bend 0 (x 1)) α β * mainLoop 0 P k o α β (x 0) (x 1) := by
  refine (reduce_one P D o _ _ _ _ _ _ _ _ (loopAt 0 P k o · · · (x 0) (x 1))
    (fun α β => ?_) fun α β f => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
    change bridge P 0 (bend 0 (atWire x ![1])) α β = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_single_1 (x : Loops 2) :
    onContour P D env_single single_1 shift1 k o x =
      ∑ α, ∑ β, bridge P 0 (bend 0 (x 1)) α β * mainLoop 1 P k o α β (x 0) (x 1) := by
  refine (reduce_one P D o _ _ _ _ _ _ _ _ (loopAt 1 P k o · · · (x 0) (x 1))
    (fun α β => ?_) fun α β f => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
    change bridge P 0 (bend 0 (atWire x ![1])) α β = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_single_2 (x : Loops 2) :
    onContour P D env_single single_2 shift2 k o x =
      ∑ α, ∑ β, bridge P 0 (bend 0 (x 1)) α β * mainLoop 2 P k o α β (x 0) (x 1) := by
  refine (reduce_one P D o _ _ _ _ _ _ _ _ (loopAt 2 P k o · · · (x 0) (x 1))
    (fun α β => ?_) fun α β f => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
    change bridge P 0 (bend 0 (atWire x ![1])) α β = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact0_0 (x : Loops 2) :
    onContour P D env_contact0 mark_contact0_0 shift0 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (x 1)) α' β' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 0 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 0 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![1])) α' β' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact0_1 (x : Loops 2) :
    onContour P D env_contact0 mark_contact0_1 shift1 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (x 1)) α' β' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 1 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 1 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![1])) α' β' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact0_2 (x : Loops 2) :
    onContour P D env_contact0 mark_contact0_2 shift2 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (x 1)) α' β' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 2 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 2 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![1])) α' β' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact1_0 (x : Loops 2) :
    onContour P D env_contact1 mark_contact1_0 shift0 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (-x 1)) β' α' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 0 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 0 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![-1])) β' α' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_neg, wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact1_1 (x : Loops 2) :
    onContour P D env_contact1 mark_contact1_1 shift1 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (-x 1)) β' α' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 1 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 1 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![-1])) β' α' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_neg, wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_contact1_2 (x : Loops 2) :
    onContour P D env_contact1 mark_contact1_2 shift2 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', photonV P D (bend 0 (-x 1)) β' α' *
        (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β)) *
          mainLoop 2 P k o α β (x 0) (x 1) := by
  refine (reduce_two P D o _ _ _ _ _ _ _ _ (loopAt 2 P k o · · · (x 0) (x 1))
    (fun α β α' β' => ?_) fun α β α' β' f => ?_)
  · simp only [photonLines, Fin.prod_univ_one, Fin.prod_univ_two]
    change photonV P D (bend 0 (atWire x ![-1])) β' α' *
      (bridge P 0 (bend 0 (atWire x ![1])) α α' * bridge P 0 (bend 0 (atWire x ![1])) β' β) = _
    rw [wire1_neg, wire1_one]
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1]))) *
      (gaugeV P β * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0])))).trace = _
    rw [wire1_zero, wire1_one]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_double_0 (x : Loops 3) :
    onContour P D env_double mark_double_0 shift0 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β) *
        innerLoop P α' β' (x 1) (x 2)) * mainLoop 0 P k o α β (x 0) (x 1) := by
  refine (reduce_loop P D o _ _ _ _ _ _ _ _ (innerAt P (x 1) (x 2))
      (loopAt 0 P k o · · · (x 0) (x 1))
      (fun α β α' β' => ?_) (fun α β α' β' f g => ?_) fun α β α' β' f g => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_two]
    change bridge P 0 (bend 0 (atWire x ![1,0])) α α' *
      bridge P 0 (bend 0 (atWire x ![1,0])) β' β = _
    rw [wire2_10]
  · change (gaugeV P α' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![0,1])) *
      (gaugeV P β' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![1,1])))).trace = _
    rw [wire2_01, wire2_11, zero_smul]
    rfl
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0,0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0,0]))) *
      (gaugeV P α * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1,0]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0,0])))).trace = _
    rw [wire2_00, wire2_10]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_double_1 (x : Loops 3) :
    onContour P D env_double mark_double_1 shift1 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β) *
        innerLoop P α' β' (x 1) (x 2)) * mainLoop 1 P k o α β (x 0) (x 1) := by
  refine (reduce_loop P D o _ _ _ _ _ _ _ _ (innerAt P (x 1) (x 2))
      (loopAt 1 P k o · · · (x 0) (x 1))
      (fun α β α' β' => ?_) (fun α β α' β' f g => ?_) fun α β α' β' f g => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_two]
    change bridge P 0 (bend 0 (atWire x ![1,0])) α α' *
      bridge P 0 (bend 0 (atWire x ![1,0])) β' β = _
    rw [wire2_10]
  · change (gaugeV P α' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![0,1])) *
      (gaugeV P β' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![1,1])))).trace = _
    rw [wire2_01, wire2_11, zero_smul]
    rfl
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0,0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1,0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![1,0]))) *
      (gaugeV P β * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0,0])))).trace = _
    rw [wire2_00, wire2_10]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

theorem contour_double_2 (x : Loops 3) :
    onContour P D env_double mark_double_2 shift2 k o x =
      ∑ α, ∑ β, (∑ α', ∑ β', (bridge P 0 (bend 0 (x 1)) α α' * bridge P 0 (bend 0 (x 1)) β' β) *
        innerLoop P α' β' (x 1) (x 2)) * mainLoop 2 P k o α β (x 0) (x 1) := by
  refine (reduce_loop P D o _ _ _ _ _ _ _ _ (innerAt P (x 1) (x 2))
      (loopAt 2 P k o · · · (x 0) (x 1))
      (fun α β α' β' => ?_) (fun α β α' β' f g => ?_) fun α β α' β' f g => ?_)
  · simp only [photonLines, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_two]
    change bridge P 0 (bend 0 (atWire x ![1,0])) α α' *
      bridge P 0 (bend 0 (atWire x ![1,0])) β' β = _
    rw [wire2_10]
  · change (gaugeV P α' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![0,1])) *
      (gaugeV P β' * prop P 0 g (bend ((0 : ℤ) • k) (atWire x ![1,1])))).trace = _
    rw [wire2_01, wire2_11, zero_smul]
    rfl
  · change ((gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0,0]))) *
      (gaugeV P α * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![1,0]))) *
      (gaugeV P β * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![0,0]))) *
      (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![0,0])))).trace = _
    rw [wire2_00, wire2_10]
    simp only [neg_one_smul, zero_smul, add_zero]
    rfl

end

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
