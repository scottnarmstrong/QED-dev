module

public import QED.FourLoop.MuonTau.ShellShares.BlockHost
public import QED.FourLoop.MuonTau.ShellShares.HostColors

/-! Local factors of a photon element with arbitrary fermion colours. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel
open Graded
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own sorted mass_sorted coeff_sorted)
open OrderNine (Ct Fields lower flavors)
open ChainPilot ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt indices)
open TwoLoop.Insertion TwoLoop.Bridge Dirac OneLoop

noncomputable section

variable {F : Type} [Fintype F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)

/-- The factor at a fermion vertex, before summation over the colour. -/
def flavourNode {A : Piece} (f : F) (l : A.Photon → Id) (k : Momentum)
    (i j : Id) : A.Rule → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e ^ 2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => -I * fermionCtMatrix (P.e ^ 2 * D.d₂ f 0) (P.e ^ 2 * D.dm f 0) (Φ.mass f) k i j

/-- The local factor of a photon counterterm. -/
def flavourCt (g : ℕ) (k : Momentum) (a : Duo) : ℂ :=
  photonCtFactor (P.e ^ (2 * (g + 1)) * D.d₃ g) k a.1 a.2

/-- Product of the vertex factors of one marked piece. -/
def flavourSites (A : Piece) (k : Momentum) (q : Fin A.d → Momentum)
    (a : Duo) (f : Fin A.n → F) (s : Cell A) : ℂ :=
  (∏ i, flavourNode P Φ D (f (A.cycle i)) (indices a s.1) (A.electron k q i)
    (s.2.1 i) (s.2.2 i) (A.rule i)) * ∏ _ : Fin A.c, flavourCt P D A.grade k a

/-- The internal fermion factors of one marked piece. -/
def flavourSpins (A : Piece) (k : Momentum) (q : Fin A.d → Momentum)
    (f : Fin A.n → F) (s : Cell A) : ℂ :=
  ∏ i, (1 / I) * electronPropagator (Φ.mass (f (A.cycle i))) P.ε
    (A.electron k q i) (s.2.2 i) (s.2.1 (A.next i))

/-- The piece with its fermion colours still fixed. -/
def flavourPiece (A : Piece) (k : Momentum) (q : Fin A.d → Momentum)
    (a : Duo) (f : Fin A.n → F) (s : Cell A) : ℂ :=
  flavourSites P Φ D A k q a f s * flavourSpins P Φ A k q f s * Mixed.internalTerm P A k q s

/-- The full colour sum with its normalization. -/
def flavourInner (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (a : Duo) : ℂ :=
  (-1 : ℂ) ^ A.n * (1 / I) * Mixed.norm A.d *
    ∑ f : Fin A.n → F, (∏ i, (Φ.coeff (f i) : ℂ)) *
      ∑ s, flavourPiece P Φ D A k q a f s

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct}

private theorem same_node (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) {A : Piece} (b : Option (Fin n)) (f : Fields)
    (l : A.Photon → Id) (k : Momentum) (i j : Id) (u : A.Rule) :
    flavourNode P (leptonFlavors P H) D (sorted (b,f)) l k i j u =
      Mixed.node (own P H b) (E b) f l k i j u := by
  obtain ⟨h₁,h₂,hₘ⟩ := block_fermion_terms hp hd b (he b) f
  have hE : (own P H b).e = P.e := by cases b <;> rfl
  cases u <;> simp only [flavourNode, Mixed.node, mass_sorted, h₁, h₂, hₘ, hE]

private theorem same_piece (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) {A : Piece} (ha : A.c = 0) (b : Option (Fin n))
    (f : Fields) (k : Momentum) (q : Fin A.d → Momentum) (a : Duo) (s : Cell A) :
    flavourPiece P (leptonFlavors P H) D A k q a (fun _ => sorted (b,f)) s =
      Mixed.pieceTerm (own P H b) (E b) A k q a (fun _ => f) s := by
  have hε : (own P H b).ε = P.ε := by cases b <;> rfl
  have hγ : (own P H b).mγ = P.mγ := by cases b <;> rfl
  have hΛ : (own P H b).Λ = P.Λ := by cases b <;> rfl
  simp only [flavourPiece, Mixed.pieceTerm, flavourSites, flavourSpins,
    Mixed.siteTerm, Mixed.spinTerm, Mixed.internalTerm, Mixed.light, same_node hp hd he,
    mass_sorted, hε, hγ, hΛ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ha,
    pow_zero, mul_one]

private theorem sum_one_colour {m : ℕ} (Φ : Lepton.Flavors (Flavour n))
    (G : (Fin m → Flavour n) → ℂ) (hm : m = 1) :
    (∑ x, (∏ i, (Φ.coeff (x i) : ℂ)) * G x) = ∑ f, (Φ.coeff f : ℂ) * G (fun _ => f) := by
  subst m
  rw [Mixed.sum_pi_one]
  simp only [Fin.prod_univ_one]

private theorem nonTree_inner (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) {A : Piece} (hn : A.n = 1) (hc : A.c = 0)
    (k : Momentum) (q : Fin A.d → Momentum) (a : Duo) :
    flavourInner P (leptonFlavors P H) D A k q a = blockInner P H E A k q a := by
  unfold flavourInner blockInner Mixed.inner Mixed.weight
  rw [sum_one_colour _ _ hn, ← sorted.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Mixed.sum_flavor _ _ hn]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coeff_sorted]
  congr 1
  exact Finset.sum_congr rfl fun s _ => same_piece hp hd he hc b f k q a s

/-- The two local photon subtractions add in exactly the same way as their
closed-loop terms. -/
theorem flavourInner_blocks (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) (A : Piece) (hgrade : A.grade ≤ 1)
    (k : Momentum) (q : Fin A.d → Momentum) (a : Duo) :
    flavourInner P (leptonFlavors P H) D A k q a = blockInner P H E A k q a := by
  cases A with
  | tree g j =>
    have hg : g = 0 ∨ g = 1 := by change g ≤ 1 at hgrade; omega
    have hD : D.d₃ g = ∑ b, (E b).d₃ g := by
      rcases hg with rfl | rfl
      · exact block_photon_zero hp hd he
      · exact block_photon_one hp hd he
    simp only [flavourInner, flavourPiece, flavourSites, flavourSpins, blockInner, Mixed.tree_eq,
      Mixed.internalTerm, Fintype.sum_prod_type, Piece.n, Piece.d, Piece.h, Piece.r, Piece.c,
      Piece.grade, Mixed.sum_pi_null, Fin.prod_univ_zero, Fin.prod_univ_one, Mixed.norm,
      Nat.add_zero, mul_zero, pow_zero, ofReal_one, inv_one, mul_one, one_mul, flavourCt, Mixed.ctTerm]
    have hE (b : Option (Fin n)) : (own P H b).e = P.e := by cases b <;> rfl
    simp only [hE, hD, photonCtFactor, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul]
  | _ => exact nonTree_inner hp hd he rfl rfl k q a

end
end QED.FourLoop.MuonTau

end
