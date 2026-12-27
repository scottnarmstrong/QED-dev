/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsTotal
public import QED.FourLoop.SetThree.LongRowsTable

/-!
# The longitudinal photon at all places

For `n ≤ 2` the total of the words `placeList n` is `e ^ 2` times `Blocks.graphs n` for the
irreducible graphs `lineBlocks` (`placeList_total`).

`Env.Nice` contains the assumptions: the vertex and kinetic counterterms agree, the external momenta
and the momentum of the longitudinal photon are on the rotated contour with admissible energy
offsets, and the words with `Dia.check` are integrable.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

/-- The assumptions on the data. -/
structure Env.Nice (E : Env) : Prop where
  equal : ∀ l ≤ 1, E.D.d₁ electron l = E.D.d₂ electron l
  contour : ∃ (b : Bool → ℝ) (e : ℝ) (x : Bool → Pt) (z : Pt), E.X.Offsets 2 b e ∧
    E.q = pair b x ∧ E.κ = turn e z
  fine : ∀ d : Dia, d.check = true → E.Fine d

/-- The data with the momentum of the side `o` on both sides of the external photon, and with the
index `0`, for the graphs without external photon. -/
def Env.at (E : Env) (o : Bool) : Env := { E with q := fun _ => E.q o, μ := 0 }

/-- The atom is not the vertex of the external photon. -/
def Atom.closed {c : ℕ} : Atom c → Bool
  | .gauge a => a.isSome
  | .current _ a => a.isSome
  | _ => true

/-- The external photon does not occur in a self-energy. -/
theorem closed_self : ∀ n ≤ 2, ∀ x ∈ selfList n, (atoms x).all Atom.closed = true := by
  decide +kernel

namespace Env
variable {E : Env}

/-! ### The words of the graphs -/

theorem port_index (x : LineGraph) (μ : Id) (t : Fin x.c → Duo) (a : Option (Fin x.c × Fin 2)) :
    port μ t a = x.index μ t a := by
  rcases a with _ | ⟨k, e⟩ <;> rfl

theorem factors_atoms (x : LineGraph) (t : Fin x.c → Duo) (y : Fin x.c → Pt) :
    E.factors (fun j => turn E.X.d (y j)) t (atoms x) =
      (slots x E.P E.D (x.index E.μ t)).map (Slot.factor E.X.d E.q y) := by
  have hm (j : Fin x.m) : (∑ k, if x.under j k = true then turn E.X.d (y k) else 0) =
      ∑ k ∈ above x j, turn E.X.d (y k) := by rw [above, Finset.sum_filter]
  rw [factors, atoms, slots, map_alt, map_alt]
  congr 1
  · funext i
    simp only [Function.comp_apply]
    generalize x.step i = s
    cases s with
    | gauge a => simp only [stepAtom, factor, stepSlot, Slot.factor, port_index]
    | current l a =>
      simp only [stepAtom, factor, stepSlot, Slot.factor, ct₁, ofReal_mul, port_index]
    | kinetic l =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [stepAtom, factor, stepSlot, Slot.factor, ct₂, ctm, before, bare, Ward.mom]
      · simp only [stepAtom, factor, stepSlot, Slot.factor, ct₂, ctm, before, Fin.cons_succ,
          Ward.mom, hm]
  · funext j
    simp only [Function.comp_apply, factor, Slot.factor, Ward.mom, hm]

/-- The product of an alternating list of numbers. -/
theorem prod_alt : ∀ (n : ℕ) (g : Fin (n + 1) → ℂ) (z : ℂ),
    (alt n g fun _ => z).prod = z ^ n * ∏ i, g i
  | 0, g, z => by simp [alt]
  | n + 1, g, z => by
    rw [alt, List.prod_append, prod_alt n (fun i => g i.succ) z, Fin.prod_univ_succ (fun i => g i)]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ring

theorem scale_atoms (x : LineGraph) : scale (atoms x) = Ward.scale x := by
  rw [scale, atoms, map_alt, Ward.scale]
  refine (congrArg List.prod (congrArg (fun g => alt x.m g fun _ => 1 / I)
    (funext fun i => ?_))).trans (prod_alt x.m (fun i => weightOf (x.step i)) (1 / I))
  simp only [Function.comp_apply]
  cases x.step i <;> rfl

theorem factors_side {c : ℕ} (o : Bool) (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo)
    {L : List (Atom c)} (hL : L.all Atom.closed = true) :
    E.factors w t (L.map (Atom.onSide o)) = (E.at o).factors w t L := by
  rw [factors, factors, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  have hc := List.all_eq_true.mp hL a ha
  cases a with
  | gauge a =>
    cases a with
    | none => cases hc
    | some p => rfl
  | current l a =>
    cases a with
    | none => cases hc
    | some p => rfl
  | line o v S => rfl
  | kinetic l o v S => rfl
  | slash => rfl
  | slashCt l => rfl

theorem scale_side {c : ℕ} (o : Bool) (L : List (Atom c)) :
    scale (L.map (Atom.onSide o)) = scale L := by
  rw [scale, scale, List.map_map]
  exact congrArg _ (List.map_congr_left fun a _ => by cases a <;> rfl)

theorem Nice.at (h : E.Nice) (o : Bool) : ∃ (b : Bool → ℝ) (e : ℝ) (x : Bool → Pt) (z : Pt),
    E.X.Offsets 2 b e ∧ (E.at o).q = pair b x ∧ E.κ = turn e z := by
  obtain ⟨b, e, x, z, ho, hq, hκ⟩ := h.contour
  refine ⟨fun _ => b o, e, fun _ => x o, z, Blocks.both ho o, ?_, hκ⟩
  funext s
  change E.q o = _
  rw [hq]
  rfl

theorem ready_of {x : LineGraph} (hs : Sound 2 x = true) (hp : (atoms x).all Atom.plain = true)
    (hd : ∀ l ≤ 1, E.D.d₁ electron l = E.D.d₂ electron l)
    (hc : ∃ (b : Bool → ℝ) (e : ℝ) (x : Bool → Pt) (z : Pt), E.X.Offsets 2 b e ∧
      E.q = pair b x ∧ E.κ = turn e z) (t : Fin x.c → Duo) (y : Fin x.c → Pt) :
    ∀ a ∈ atoms x, Ready E (fun j => turn E.X.d (y j)) t a := by
  obtain ⟨b, e, x', z, ho, hq, hκ⟩ := hc
  intro a ha
  refine ⟨List.all_eq_true.mp hp a ha, hd, ?_⟩
  have h1 : E.factor (fun j => turn E.X.d (y j)) t a ∈
      E.factors (fun j => turn E.X.d (y j)) t (atoms x) := List.mem_map_of_mem ha
  rw [factors_atoms, hq] at h1
  rw [hκ]
  exact ho.regular x' z ((good_toGraph hs E.P E.D 1 E.μ).1.under t) y _ h1

theorem ready_side {c : ℕ} {w : Fin c → Fin 4 → ℂ} {t : Fin c → Duo} {o : Bool} {a : Atom c}
    (h : Ready (E.at o) w t a) : Ready E w t (a.onSide o) := by
  refine ⟨?_, h.equal, ?_⟩
  · have := h.plain
    cases a <;> exact this
  · have := h.regular
    cases a <;> exact this

/-! ### The totals of the irreducible graphs -/

theorem norm_pow (c : ℕ) : Mixed.norm c = Mixed.norm 1 ^ c := by
  rw [Mixed.norm, Mixed.norm, inv_pow, ← ofReal_pow, ← pow_mul, mul_one]

/-- The words of a list of graphs and the integral of the corresponding function of the word. -/
theorem lift_total (F : ∀ {c}, List (Atom c) → List (List (Atom c))) {G : List Factor → Mat}
    {C ρ : ℂ} {q : Bool → Fin 4 → ℂ} {ν : Id} : ∀ {B : List LineGraph}, (∀ d ∈ lift F B, E.Fine d) →
    (∀ x ∈ B, ∀ (y : Fin x.c → Pt) (t : Fin x.c → Duo),
      E.sum (fun j => turn E.X.d (y j)) t (F (atoms x)) = (Ward.scale x * C) •
        G ((slots x E.P E.D (x.index ν t)).map (Slot.factor E.X.d q y))) →
    ρ • E.total (lift F B) = C • tot E.X G q (B.map fun x => toGraph x E.P E.D ρ ν)
  | [], _, _ => by simp [lift, total, tot]
  | x :: B, hf, h => by
    have ih := lift_total F (C := C) (ρ := ρ) (B := B) (fun d hd =>
      hf d (List.mem_append_right _ hd)) fun y hy => h y (.tail _ hy)
    have h1 := (sum_val (F (atoms x)) fun L hL =>
      hf _ (List.mem_append_left _ (List.mem_map_of_mem hL))).2
    have h2 : (fun y : Fin x.c → Pt => ρ • ∑ t, E.light y t •
        E.sum (fun j => turn E.X.d (y j)) t (F (atoms x))) =
          fun y => C • (toGraph x E.P E.D ρ ν).integrand E.X G q y := by
      funext y
      change _ = C • ∑ t : Fin x.c → Duo, ((∏ s, E.X.D (y s)) *
        (ρ * (I ^ x.c * Mixed.norm x.c * Ward.scale x) *
          ∏ k, (Minkowski.metric (t k).1 (t k).2 : ℂ))) •
            G ((slots x E.P E.D (x.index ν t)).map (Slot.factor E.X.d q y))
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [h x (.head _) y t, smul_smul, smul_smul, smul_smul]
      congr 1
      simp only [light, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, norm_pow x.c]
      ring
    have h3 : ρ • E.total ((F (atoms x)).map fun L => (⟨x.c, L⟩ : Dia)) =
        C • (toGraph x E.P E.D ρ ν).int E.X G q := by
      rw [h1, ← matInt_const_smul]
      exact (congrArg (matInt volume) h2).trans (matInt_const_smul C _)
    rw [List.map_cons, tot_cons, smul_add, ← ih, ← h3, ← smul_add, ← total_append]
    rfl

variable {n : ℕ}

theorem ready_vert (h : E.Nice) (hn : n ≤ 2) {x : LineGraph} (hx : x ∈ vertList n)
    (t : Fin x.c → Duo) (y : Fin x.c → Pt) :
    ∀ a ∈ atoms x, Ready E (fun j => turn E.X.d (y j)) t a :=
  ready_of (sound_vertList n x hx) ((plain_list n hn).1 x hx) h.equal h.contour t y

theorem ready_self (h : E.Nice) (hn : n ≤ 2) (o : Bool) {x : LineGraph} (hx : x ∈ selfList n)
    (t : Fin x.c → Duo) (y : Fin x.c → Pt) :
    ∀ a ∈ atoms x, Ready (E.at o) (fun j => turn E.X.d (y j)) t a :=
  ready_of (E := E.at o) (sound_selfList n x hx) ((plain_list n hn).2 x hx) h.equal (h.at o) t y

theorem ready_moved (h : E.Nice) (hn : n ≤ 2) (o : Bool) {x : LineGraph} (hx : x ∈ selfList n)
    (t : Fin x.c → Duo) (y : Fin x.c → Pt) :
    ∀ a ∈ (atoms x).map (Atom.onSide o), Ready E (fun j => turn E.X.d (y j)) t a := by
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  exact ready_side (ready_self h hn o hx t y a' ha')

/-- The irreducible graphs of the data. -/
noncomputable abbrev blocks (E : Env) : Blocks 2 := lineBlocks E.P E.D E.μ

theorem total_vertLeave (h : E.Nice) (hn : n ≤ 2) : E.total (vertLeave n) =
    (E.P.e : ℂ) • tot E.X (leaveF E.X E.κ (E.q true)) E.q (E.blocks.vert n) := by
  rw [← one_smul ℂ (E.total _)]
  refine lift_total (C := E.P.e) (ρ := 1) (q := E.q)
    (G := leaveF E.X E.κ (E.q true))
    (leaveLeg true) (fun d hd => h.fine d ((check_vert n hn).1 d hd))
    fun x hx y t => ?_
  rw [leaveLeg_sum (ready_vert h hn hx t y), factors_atoms, scale_atoms]

theorem total_vertEnter (h : E.Nice) (hn : n ≤ 2) : E.total (vertEnter n) =
    (E.P.e : ℂ) • tot E.X (enterF E.X E.κ (E.q false)) E.q (E.blocks.vert n) := by
  rw [← one_smul ℂ (E.total _)]
  refine lift_total (C := E.P.e) (ρ := 1) (q := E.q)
    (G := enterF E.X E.κ (E.q false))
    (enterLeg false) (fun d hd => h.fine d ((check_vert n hn).2.1 d hd))
    fun x hx y t => ?_
  rw [enterLeg_sum (ready_vert h hn hx t y), factors_atoms, scale_atoms]

theorem total_vertMoved (h : E.Nice) (hn : n ≤ 2) : E.total (vertMoved n) =
    tot E.X (Graph.movF E.X E.κ) E.q (E.blocks.vert n) := by
  rw [← one_smul ℂ (E.total _),
    ← one_smul ℂ (tot E.X (Graph.movF E.X E.κ) E.q (E.blocks.vert n))]
  refine lift_total (C := 1) (ρ := 1) (q := E.q)
    (G := Graph.movF E.X E.κ)
    (fun L => [L.map Atom.move])
    (fun d hd => h.fine d ((check_vert n hn).2.2.1 d hd)) fun x hx y t => ?_
  rw [sum_cons, sum_nil, add_zero, prod_moved (ready_vert h hn hx t y), factors_atoms,
    scale_atoms, mul_one]
  rfl

theorem total_vertBoth (h : E.Nice) (hn : n ≤ 2) : E.total (vertBoth n) =
    (E.P.e : ℂ) ^ 2 • tot E.X (pairF E.X E.κ (E.q true) (E.q false)) E.q (E.blocks.vert n) := by
  rw [← one_smul ℂ (E.total _)]
  refine lift_total (C := (E.P.e : ℂ) ^ 2) (ρ := 1) (q := E.q)
    (G := pairF E.X E.κ (E.q true) (E.q false))
    bothLeg (fun d hd => h.fine d ((check_vert n hn).2.2.2 d hd))
    fun x hx y t => ?_
  rw [bothLeg_sum (ready_vert h hn hx t y), factors_atoms, scale_atoms]

theorem total_selfLeave (h : E.Nice) (hn : n ≤ 2) : (1 / I) • E.total (selfLeave n) =
    (E.P.e : ℂ) • tot E.X (leaveF E.X E.κ (E.q true)) (fun _ => E.q true) (E.blocks.self n) := by
  refine lift_total (C := E.P.e) (ρ := 1 / I) (q := fun _ => E.q true)
    (G := leaveF E.X E.κ (E.q true))
    (fun L => leaveLeg true (L.map (Atom.onSide true)))
    (fun d hd => h.fine d ((check_self n hn).1 d hd)) fun x hx y t => ?_
  rw [leaveLeg_sum (ready_moved h hn true hx t y),
    factors_side _ _ _ (closed_self n hn x hx), scale_side, scale_atoms]
  exact congrArg (fun L => _ • leaveF E.X E.κ (E.q true) L) (factors_atoms (E := E.at true) x t y)

theorem total_selfEnter (h : E.Nice) (hn : n ≤ 2) : (1 / I) • E.total (selfEnter n) =
    (E.P.e : ℂ) • tot E.X (enterF E.X E.κ (E.q false)) (fun _ => E.q false)
      (E.blocks.self n) := by
  refine lift_total (C := E.P.e) (ρ := 1 / I) (q := fun _ => E.q false)
    (G := enterF E.X E.κ (E.q false))
    (fun L => enterLeg false (L.map (Atom.onSide false)))
    (fun d hd => h.fine d ((check_self n hn).2.1 d hd)) fun x hx y t => ?_
  rw [enterLeg_sum (ready_moved h hn false hx t y),
    factors_side _ _ _ (closed_self n hn x hx), scale_side, scale_atoms]
  exact congrArg (fun L => _ • enterF E.X E.κ (E.q false) L)
    (factors_atoms (E := E.at false) x t y)

theorem fine_selfMoved (h : E.Nice) (hn : n ≤ 2) (o : Bool) : ∀ d ∈ selfMoved o n, E.Fine d := by
  cases o
  · exact fun d hd => h.fine d ((check_self n hn).2.2.2 d hd)
  · exact fun d hd => h.fine d ((check_self n hn).2.2.1 d hd)

theorem total_selfMoved (h : E.Nice) (hn : n ≤ 2) (o : Bool) :
    (1 / I) • E.total (selfMoved o n) =
      tot E.X (Graph.movF E.X E.κ) (fun _ => E.q o) (E.blocks.self n) := by
  rw [← one_smul ℂ (tot E.X (Graph.movF E.X E.κ) (fun _ => E.q o) (E.blocks.self n))]
  refine lift_total (C := 1) (ρ := 1 / I) (q := fun _ => E.q o)
    (G := Graph.movF E.X E.κ)
    (fun L => [(L.map (Atom.onSide o)).map Atom.move]) (fine_selfMoved h hn o)
    fun x hx y t => ?_
  rw [sum_cons, sum_nil, add_zero, prod_moved (ready_moved h hn o hx t y),
    factors_side _ _ _ (closed_self n hn x hx), scale_side, scale_atoms, mul_one]
  exact congrArg (fun L => _ • Graph.movF E.X E.κ L) (factors_atoms (E := E.at o) x t y)

/-! ### The chains -/

theorem fine_link (h : E.Nice) (o : Bool) : ∀ d ∈ link o, E.Fine d :=
  fun d hd => h.fine d (check_link o d hd)

theorem total_link (o : Bool) :
    E.total (link o) = (1 / I) • epC E.X.m 0 (E.q o + E.κ) := by
  have e : E.amp ⟨0, [.line o true bare]⟩ =
      fun _ => (1 / I) • epC E.X.m 0 (E.q o + E.κ) := by
    funext y
    simp [amp, light, prod, mat, mom]
  rw [link, total_cons, total_nil, add_zero, val]
  refine (congrArg (matInt volume) e).trans (Matrix.ext fun i j => ?_)
  change ∫ _ : Fin 0 → Pt, _ = _
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]

/-- **The chains of self-energies.** -/
theorem chainAll_total (h : E.Nice) (o : Bool) (hn : n ≤ 2) :
    (∀ d ∈ chainAll o n, E.Fine d) ∧ E.total (chainAll o n) = (1 / I) •
      chain (epC E.X.m 0 (E.q o + E.κ))
        (fun j => tot E.X (Graph.movF E.X E.κ) (fun _ => E.q o) (E.blocks.self j)) n := by
  have hl := fine_link h o
  have h1 := fine_selfMoved h (n := 1) (by norm_num) o
  have h2 := fine_selfMoved h (n := 2) le_rfl o
  have a1 := fine_mulAll hl h1
  have a2 := fine_mulAll hl h2
  have b1 := fine_mulAll a1 hl
  have c1 := fine_mulAll b1 h1
  have t1 := total_selfMoved h (n := 1) (by norm_num) o
  have t2 := total_selfMoved h (n := 2) le_rfl o
  interval_cases n
  · exact ⟨hl, by rw [chainAll, total_link, chain_zero]⟩
  · refine ⟨b1, ?_⟩
    rw [chainAll, total_mulAll a1 hl, total_mulAll hl h1, total_link, chain_one, ← t1]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  · refine ⟨fun d hd => (List.mem_append.mp hd).elim (fine_mulAll a2 hl d) (fine_mulAll c1 hl d),
      ?_⟩
    rw [chainAll, total_append, total_mulAll a2 hl, total_mulAll hl h2, total_mulAll c1 hl,
      total_mulAll b1 h1, total_mulAll a1 hl, total_mulAll hl h1, total_link, chain_two,
      ← t1, ← t2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]

/-! ### All places -/

/-- The products with `n` photons. -/
theorem orders_total {F G : ℕ → List Dia} (hF : ∀ i ≤ n, ∀ d ∈ F i, E.Fine d)
    (hG : ∀ i ≤ n, ∀ d ∈ G i, E.Fine d) : (∀ d ∈ orders n F G, E.Fine d) ∧
      E.total (orders n F G) =
        ∑ p ∈ Finset.antidiagonal n, E.total (F p.1) * E.total (G p.2) := by
  have hle {p : ℕ × ℕ} (hp : p ∈ List.Nat.antidiagonal n) : p.1 ≤ n ∧ p.2 ≤ n := by
    have := List.Nat.mem_antidiagonal.mp hp
    omega
  constructor
  · intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    exact fine_mulAll (hF _ (hle hp).1) (hG _ (hle hp).2) d h
  · have key : ∀ A : List (ℕ × ℕ), (∀ p ∈ A, p.1 ≤ n ∧ p.2 ≤ n) →
        E.total (A.flatMap fun p => mulAll (F p.1) (G p.2)) =
          (A.map fun p => E.total (F p.1) * E.total (G p.2)).sum := by
      intro A
      induction A with
      | nil => intro _; rfl
      | cons p A ih =>
        intro h
        have hp := h p (.head _)
        rw [List.flatMap_cons, total_append, ih fun r hr => h r (.tail _ hr),
          total_mulAll (hF _ hp.1) (hG _ hp.2), List.map_cons, List.sum_cons]
    exact key _ fun p hp => hle hp

/-- **The longitudinal photon at all places** of the graphs with `n ≤ 2` other photons. -/
theorem placeList_total (h : E.Nice) (hn : n ≤ 2) :
    E.total (placeList n) = (E.P.e : ℂ) ^ 2 • E.blocks.graphs E.X n E.κ E.q := by
  have fl (i) (hi : i ≤ 2) := fun d hd => h.fine d ((check_vert i hi).1 d hd)
  have fe (i) (hi : i ≤ 2) := fun d hd => h.fine d ((check_vert i hi).2.1 d hd)
  have fm (i) (hi : i ≤ 2) := fun d hd => h.fine d ((check_vert i hi).2.2.1 d hd)
  have gl (i) (hi : i ≤ 2) := fun d hd => h.fine d ((check_self i hi).1 d hd)
  have ge (i) (hi : i ≤ 2) := fun d hd => h.fine d ((check_self i hi).2.1 d hd)
  have ch (o) (i) (hi : i ≤ 2) := chainAll_total h o hi
  have o1 (m) (hm : m ≤ 2) := orders_total (n := m) (fun i hi => fl i (hi.trans hm))
    fun i hi => (ch false i (hi.trans hm)).1
  have o2 (m) (hm : m ≤ 2) := orders_total (n := m) (fun i hi => gl i (hi.trans hm))
    fun i hi => (ch true i (hi.trans hm)).1
  have o3 (m) (hm : m ≤ 2) := orders_total (n := m) (fun i hi => (o2 i (hi.trans hm)).1)
    fun i hi => fm i (hi.trans hm)
  have o4 (m) (hm : m ≤ 2) := orders_total (n := m) (fun i hi => (o3 i (hi.trans hm)).1)
    fun i hi => (ch false i (hi.trans hm)).1
  have s1 := (orders_total (n := n) (fun i hi => (o1 i (hi.trans hn)).1)
    fun i hi => ge i (hi.trans hn)).2
  have s2 := (orders_total (n := n) (fun i hi => (o2 i (hi.trans hn)).1)
    fun i hi => fe i (hi.trans hn)).2
  have s3 := (orders_total (n := n) (fun i hi => (o4 i (hi.trans hn)).1)
    fun i hi => ge i (hi.trans hn)).2
  have le {m : ℕ} (hm : m ≤ 2) {p : ℕ × ℕ} (hp : p ∈ Finset.antidiagonal m) :
      p.1 ≤ 2 ∧ p.2 ≤ 2 := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  have hI : (1 / I : ℂ) ≠ 0 := by simp
  have r1 (i) (hi : i ≤ 2) : E.total (selfLeave i) = (1 / I)⁻¹ • ((E.P.e : ℂ) •
      tot E.X (leaveF E.X E.κ (E.q true)) (fun _ => E.q true) (E.blocks.self i)) := by
    rw [← total_selfLeave h hi, inv_smul_smul₀ hI]
  have r2 (i) (hi : i ≤ 2) : E.total (selfEnter i) = (1 / I)⁻¹ • ((E.P.e : ℂ) •
      tot E.X (enterF E.X E.κ (E.q false)) (fun _ => E.q false) (E.blocks.self i)) := by
    rw [← total_selfEnter h hi, inv_smul_smul₀ hI]
  rw [placeList, total_append, total_append, total_append, s1, s2, s3, total_vertBoth h hn,
    Blocks.graphs]
  simp only [smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p1, p2⟩ := le hn hp
    rw [(o1 _ p1).2, r2 _ p2, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨t1, t2⟩ := le p1 ht
    rw [total_vertLeave h t1, (ch false _ t2).2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p1, p2⟩ := le hn hp
    rw [(o2 _ p1).2, total_vertEnter h p2, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨t1, t2⟩ := le p1 ht
    rw [r1 _ t1, (ch true _ t2).2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p1, p2⟩ := le hn hp
    rw [(o4 _ p1).2, r2 _ p2, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨t1, t2⟩ := le p1 ht
    rw [(o3 _ t1).2, (ch false _ t2).2]
    simp only [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨v1, v2⟩ := le t1 hv
    rw [(o2 _ v1).2, total_vertMoved h v2]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨s1, s2⟩ := le v1 hs
    rw [r1 _ s1, (ch true _ s2).2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp

end Env

end QED.FourLoop.SetThree.Ward.Long

end
