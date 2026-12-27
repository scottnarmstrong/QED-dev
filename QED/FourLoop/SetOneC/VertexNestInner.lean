/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestStrip
public import QED.FourLoop.SetOneC.VertexNestRoute

/-!
# The amplitude of a polarization graph at external energies in the strip

Every line of a polarization graph carries an integer multiple of the external momentum. After the
expansion of the Pauli-Villars sums the regulated amplitude is a finite sum of polynomials in the
external momentum times products of line factors, so it extends to the strip. This holds for every
connected polarization graph, at every number of loops.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.PowerCounting QED.TwoLoop QED.WickModel QED.Graded QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Bridge QED.ChainProof.SetALinkV
open scoped Classical

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ}
  {a₀ a₁ : Wick.PhotonSlot κ}

attribute [-instance] QED.FourLoop.decidablePartner

/-! ### External momenta -/

theorem width_multiple {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (c : ι → ℝ) (k : Vec)
    (hk : |k 0| < 1) : width ε (fun i => (fun _ => c i : Vec)) ≤ width ε fun i => c i • k := by
  unfold width
  refine min_le_min_left _ (div_le_div_of_nonneg_left hε.le (by positivity) ?_)
  refine mul_le_mul_of_nonneg_left (by
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
    beta_reduce
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg (k 0)]) (by norm_num)

theorem exists_multiple (h : Legs B a₀ a₁) (f : Line B) :
    ∃ c : ℤ, ∀ k : Vec, extPart B ![] ![] ![k, -k] f = (c : ℝ) • k := by
  unfold extPart
  split_ifs with hf
  · exact ⟨0, fun k => by simp⟩
  · refine ⟨∑ v ∈ edgeSide (QED.TwoLoop.Enumeration.lineData B) (edgeOf f),
      ((if a₀.1 = v then 1 else 0) - (if a₁.1 = v then 1 else 0)), fun k => ?_⟩
    rw [Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [external_inner h]
    split_ifs <;> simp

theorem photon_multiple (a : Wick.PhotonSlot κ) :
    ∃ c : ℝ, ∀ k : Vec, photonMomentum₂ B ![k, -k] 0 a = c • k := by
  refine ⟨(if B.1.2 (.inl 0) = .inr a then 1 else 0) - (if B.1.2 (.inl 1) = .inr a then 1 else 0),
    fun k => ?_⟩
  simp only [photonMomentum₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, ite_self, sub_self, Finset.sum_const_zero, add_zero]
  split_ifs <;> simp

theorem poly_prod {ι : Type*} (S : Finset ι) (f : ι → Vec → ℂ) (h : ∀ i, ∃ d, AffPoly d (f i)) :
    ∃ d, AffPoly d fun k => ∏ i ∈ S, f i k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using AffPoly.const 1⟩
  | @insert a S ha ih =>
    obtain ⟨d, hd⟩ := h a
    obtain ⟨d', hd'⟩ := ih
    exact ⟨d + d', by simpa only [Finset.prod_insert ha] using hd.mul hd'⟩

variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)

theorem boundary_poly (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (μ : Fin 2 → Fin 4) :
    ∃ d, AffPoly d fun k : Vec => boundary P Φ D g α β lor ![] ![k, -k] ![] ![] μ B := by
  obtain ⟨d, hd⟩ := poly_prod (Finset.univ.image (side (C := B)))ᶜ
    (fun a (k : Vec) => lightAt (C := B) P Φ D g α β lor ![k, -k] 0 a) fun a => by
      obtain ⟨c, hc⟩ := photon_multiple (B := B) a
      refine ⟨lightDegree a, ?_⟩
      simp only [lightAt, hc]
      exact slot_poly P Φ D g α β lor a c
  refine ⟨d, ?_⟩
  unfold boundary lightBoundary outside
  exact (hd.const_mul _).const_mul _

/-! ### The amplitude -/

variable [Fintype F] [DecidableEq F]

/-- The regulated amplitude of a polarization graph at external momentum `k` and loop momenta
`q`. -/
def innerAt (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
    (B : Contraction 0 2 κ) (u v : Fin 4) (k : Vec) (q : Loops (loopCount B)) : ℂ :=
  Graded.regulatedAmplitude P Φ D B g ![] ![k, -k] (lineMomentum₂ B ![] ![] ![k, -k] q) ![] ![]
    ![u, v]

variable {P Φ D g}

omit [DecidableEq F] in
theorem extends_piece (hc : External B) (hv : PV Φ.mass Φ.coeff) (hε : 0 < P.ε)
    {c : Line B → ℤ} (hm : ∀ f, ∀ k : Vec, extPart B ![] ![] ![k, -k] f = (c f : ℝ) • k) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hw : ∀ i, s * (c i : ℝ) ^ 2 ≤ P.ε / 4)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4) :
    ∃ G, Continued s (fun k (q : Loops (loopCount B)) =>
      term P Φ D g α β lor (lineMomentum₂ B ![] ![] ![k, -k] q)) G := by
  by_cases ha : Permitted α β B
  · obtain ⟨W⟩ := closed Φ hv (massCount (C := B) α β) (parity α β)
    have hh (r : W.ι') : ∃ G, Continued s (fun k (q : Loops (loopCount B)) =>
        W.weight r * ∏ i, (numerators P Φ D g α β lor B i
          (momentum (coefficients B i) ((c i : ℝ) • k) q) *
          dProd P.ε (full P (particle Φ (W.den r)) i)
            (momentum (coefficients B i) ((c i : ℝ) • k) q))) G := by
      obtain ⟨G, hG⟩ := extends_lines c (coefficients B) (full P (particle Φ (W.den r)))
        (degrees α β B) (numerators P Φ D g α β lor B) (polynomial P Φ D g α β lor)
        (proper P α β ha (paid_map Φ (W.pass r)))
        (both hc (adequate P α β ha (paid_map Φ (W.pass r)))).2 hε hs hs1 hw
      obtain ⟨Nc, h⟩ := hG.poly (AffPoly.const (W.weight r))
      exact ⟨_, h⟩
    choose G hG using hh
    refine ⟨_, (Continued.sum Finset.univ fun r _ => hG r).congr fun k q => ?_⟩
    rw [term, value_real Φ W hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, pieces]
    simp only [momentum_eq, hm]
  · refine ⟨_, (Continued.zero (L := loopCount B)).congr fun k q => ?_⟩
    rw [term, skeleton, forbidden P Φ D g α β lor ha
      (fun f => lineMomentum₂ B ![] ![] ![k, -k] q (.inl f)), zero_mul, zero_mul]

/-- **The amplitude of a polarization graph extends to the strip**, and at small real external
energies its inner loops can be tilted with the same `s`. -/
theorem extends_inner (hc : External B) (hd : PowerCounting.Shared Φ D g B) (hv : PV Φ.mass Φ.coeff)
    (hε : 0 < P.ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u v,
      (∃ G, Continued s (innerAt P Φ D g B u v) G) ∧
      ∀ k : Vec, |k 0| < 1 → Rotates s (innerAt P Φ D g B u v k) := by
  obtain ⟨a₀, a₁, h⟩ := exists_legs hc.attached
  choose c hm using exists_multiple h
  have h0 := width_pos hε fun i => (fun _ => (c i : ℝ) : Vec)
  filter_upwards [Ioo_mem_nhdsGT h0] with s hs u v
  have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left _ _)
  have hw (i : Line B) : s * (c i : ℝ) ^ 2 ≤ P.ε / 4 :=
    sq_le_shift (fun i => (fun _ => (c i : ℝ) : Vec)) hε hs.2.le i
  constructor
  · choose G hG using extends_piece (D := D) (g := g) hc hv hε hm hs.1 hs1 hw
    choose d hd' using boundary_poly (B := B) P Φ D g
    choose Nc hN using fun α β lor => (hG α β lor).poly (hd' α β lor ![u, v])
    refine ⟨_, (Continued.sum Finset.univ fun α _ => Continued.sum Finset.univ fun β _ =>
      Continued.sum Finset.univ fun lor _ => hN α β lor).congr fun k q => ?_⟩
    exact combine P Φ D g ![] ![k, -k] _ ![] ![] ![u, v] hd hε.ne'
  · intro k hk
    refine rotation P Φ D g ![] ![k, -k] ![] ![] ![u, v] ![] hc hd hv hε hs.1 (hs.2.trans_le ?_)
    rw [show extPart B ![] ![] ![k, -k] = fun i => (c i : ℝ) • k from funext fun i => hm i k]
    exact width_multiple hε _ k hk

end

end QED.FourLoop.DressedLoop.Nest

end
