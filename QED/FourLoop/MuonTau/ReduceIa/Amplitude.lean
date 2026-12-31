module

public import QED.FourLoop.MuonTau.ReduceIa.Routing

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Matrix QED.WickModel QED.OneLoop QED.Dirac
open QED.ChainProof.HCBB2 QED.ChainProof.HCValue QED.TwoLoop.NestedVP
open QED.ChainProof QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen
open QED.PowerCounting (coloring)

namespace QED.ChainPilot.Spectral.Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d} {X : Data C n d}

/-- A bubble propagator pair with its mass supplied independently of the open line. -/
def massFloop (P : Params) (k q : Vec) (M : ℝ) (x : Four) :=
  (1/I)*electronPropagator M P.ε (q+k) x.2.2.2 x.2.2.1 *
    ((1/I)*electronPropagator M P.ε q x.2.1 x.1)

/-- The corresponding traced bubble with both gauge factors. -/
def massLoop (P : Params) (k q : Vec) (a : Pair) (M : ℝ) :=
  (I*P.e)^2*(1/I)^2 * Matrix.trace (electronPropagator M P.ε (q+k) * gamma a.1 *
    electronPropagator M P.ε q * gamma a.2)

theorem massLoop_eq (P : Params) (k q : Vec) (a : Pair) (M : ℝ) :
    ∑ x, Vloop P.e a x * massFloop P k q M x = massLoop P k q a M :=
  loop_sum { P with M₁ := M } k q a 1

/-- Factor the spinor sum with an independent mass at each loop site. -/
theorem mass_factor_sum (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (μ i j u v : Index) (a : Assign) (M : Fin n → ℝ) (c : ℂ) :
    (∑ y, ∑ x : Quartet n,
      Vopen P.e μ u v i j y * (∏ r, Vloop P.e (a (S.bubble r)) (x r)) * counter P (a ∘ S.ct) (ℓ 0) *
      (Fopen P p' p (ℓ 0) y * ∏ r, massFloop P (ℓ 0) (ℓ r.succ) (M r) (x r)) * c) =
      op P p' p (ℓ 0) μ i j u v * c * counter P (a ∘ S.ct) (ℓ 0) *
        ∏ r, massLoop P (ℓ 0) (ℓ r.succ) (a (S.bubble r)) (M r) := by
  simp only [← op_sum, ← massLoop_eq, Fintype.prod_sum]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- A normalized bubble with the full finite flavour sum kept inside the integrand. -/
def flavorBubble {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F)
    (k q : Vec) (a : Pair) : ℂ :=
  (-1) * norm4 * ∑ f, (Φ.coeff f : ℂ) * massLoop P k q a (Φ.mass f)

theorem flavorBubble_prod {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F)
    (ℓ : Fin (n+1) → Vec) (b : Fin n → Pair) :
    (∏ i, flavorBubble P Φ (ℓ 0) (ℓ i.succ) (b i)) = (-1)^n * norm4^n * ∑ f : Fin n → F,
      (∏ r, (Φ.coeff (f r) : ℂ)) * ∏ r, massLoop P (ℓ 0) (ℓ r.succ) (b r) (Φ.mass (f r)) := by
  simp only [flavorBubble, Finset.prod_mul_distrib, Fintype.prod_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The routed chain, with the same signed outer factor as the three-bubble electron chain. -/
def flavorRaw {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F) (S : Shape n d)
    (p' p : Vec) (μ i j : Index) (ℓ : Fin (n+1) → Vec) : ℂ :=
  ∑ u, ∑ v, ∑ a : Assign, kap P.e * spinor P p' p (ℓ 0) μ i j u v *
    strand (prop P P.ε (ℓ 0)) u v a * (1/I)^3 *
    (∏ r, flavorBubble P Φ (ℓ 0) (ℓ r.succ) (a (S.bubble r))) * counter P (a ∘ S.ct) (ℓ 0)

namespace Valid
variable (h : Valid X S) {F : Type} (Φ : Lepton.Flavors F)
include h

/-- The only dependence on the colours is in the closed-loop propagator pairs. -/
theorem flavor_electron_product (P : Params) (hm : Φ.mass Φ.openLine = P.m)
    (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (f : Fin n → F) (i j : Index) (y : Four) (x : Quartet n) [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator
      (Φ.mass ((coloring Φ (h.loopColor f)) e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) (h.B j y x e.1) (h.A i y x e.tail)) =
      Fopen P p' p (ℓ 0) y * ∏ r, massFloop P (ℓ 0) (ℓ r.succ) (Φ.mass (f r)) (x r) := by
  rw [h.prod_e, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [Fintype.prod_bool, h.head, h.tail, h.mom_e, h.A_eval, h.B_eval]
  simp only [near, h.color_at_open, h.color_at_bubble, hm]
  rfl

/-- The routed amplitude with independently coloured closed loops. The vertex and photon
products are those of the original chain witnesses. -/
theorem flavor_traced (P : Params) (hm : Φ.mass Φ.openLine = P.m)
    (p' p : Vec) (ℓ : Fin (n+1) → Vec) (μ i j : Index) (f : Fin n → F) :
    Lepton.contractionAmplitude₂ P Φ C (h.liftFlavor Φ (coloring Φ (h.loopColor f)))
        (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ) (fun _ => i) (fun _ => j) (fun _ => μ) =
      ∑ u, ∑ v, ∑ a : Assign,
        op P p' p (ℓ 0) μ i j u v * ((1/I)^4 * strand (prop P P.ε (ℓ 0)) u v a) *
        counter P (a ∘ S.ct) (ℓ 0) * ∏ r, massLoop P (ℓ 0) (ℓ r.succ) (a (S.bubble r)) (Φ.mass (f r)) := by
  unfold Lepton.contractionAmplitude₂
  rw [h.constrain]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [← mass_factor_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [h.vertex_product, h.photon_lines]
  change _ * (∏ e : FermionLine C, (1/I) * electronPropagator (Φ.mass
    ((coloring Φ (h.loopColor f)) e.1)) P.ε _ _ _) * _ = _
  rw [h.flavor_electron_product Φ P hm]

variable [Fintype F] [DecidableEq F]

/-- Identification of the signed full-flavour Wick integrand in the verified routing. -/
theorem flavor_integrand (P : Params) (hm : Φ.mass Φ.openLine = P.m)
    (p' p : Vec) (ℓ : Fin (n+1) → Vec) (μ i j : Index) :
    (-1:ℂ)^n * ((((2 * Real.pi) ^ (4 * (n+1)) : ℝ) : ℂ)⁻¹ *
      Lepton.regulatedAmplitude₂ P Φ C (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
        (fun _ => i) (fun _ => j) (fun _ => μ)) = flavorRaw P Φ S p' p μ i j ℓ := by
  classical
  have hpow : (((2 * Real.pi) ^ (4 * (n+1)) : ℝ) : ℂ)⁻¹ = norm4^n * norm4 := by
    rw [pow_mul, ofReal_pow, ← inv_pow, pow_succ]
    rfl
  rw [hpow, Lepton.regulatedAmplitude₂, h.sum_colors Φ (fun φ =>
    Lepton.contractionAmplitude₂ P Φ C φ (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
      (fun _ => i) (fun _ => j) (fun _ => μ))]
  simp only [h.flavor_traced Φ P hm, Finset.mul_sum]
  rw [move, flavorRaw]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [flavorBubble_prod]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold op kap norm4
  ring

/-- Reroute the joint integral of the actual row without separating its PV copies. -/
theorem flavor_value (hl : loopCount C = n+1) (hs : fermionSign C = (-1)^n)
    (P : Params) (hm : Φ.mass Φ.openLine = P.m) (p' p : Vec) (μ i j : Index) :
    (fermionSign C : ℂ) * Lepton.contractionValue₂ P Φ C (fun _ => p') (fun _ => p)
      (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ) =
      TwoLoop.jointEnergyFirstIntegral (n+1) (flavorRaw P Φ S p' p μ i j) := by
  rw [hs, Lepton.contractionValue₂, hl, pull_const, ← reroute p (flavorRaw P Φ S p' p μ i j)]
  refine congrArg (TwoLoop.jointEnergyFirstIntegral _) (funext fun r => ?_)
  rw [h.forced, ← h.flavor_integrand Φ P hm]
  push_cast
  rfl

end Valid
end QED.ChainPilot.Spectral.Path
end
end
