module

public import QED.FourLoop.MuonTau.ShellShares.FlavourPiece

/-! Combine the colour, spin and slot sums once the local host factors have
been identified. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel Graded PowerCounting
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own)
open ChainPilot ChainPilot.Marked
open Mixed (Ends Piece Cell Duo)
open OrderNine (Ct lower)
open ChainProof.SetANest

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct} {B : Host}

/-- The colours of a single piece, extracted from the host colouring. -/
def pieceColors (x : Loops B → Flavour n) (i : Fin B.r) : Fin (B.A i).n → Flavour n :=
  fun j => x ⟨i,j⟩

/-- The weighted contribution of one piece can be summed independently. -/
theorem hostSum_piece (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) (hgrade : ∀ i, (B.A i).grade ≤ 1)
    (p' p : Momentum) (ℓ : Fin B.l → Momentum) (d : Keys B) (t : Ends) :
    (∏ i, (-1 : ℂ) ^ (B.A i).n * Mixed.norm (B.A i).d) *
      (∑ x : Loops B → Flavour n, (∏ j, ((leptonFlavors P H).coeff (x j) : ℂ)) *
        (onHost P (E none) B p' p ℓ t d * ∏ i,
          ∑ w, flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i)
            (d.2 i) (pieceColors x i) w)) =
      onHost P (E none) B p' p ℓ t d * ∏ i,
        I * blockInner P H E (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) := by
  let G (i : Fin B.r) (f : Fin (B.A i).n → Flavour n) :=
    (∏ j, ((leptonFlavors P H).coeff (f j) : ℂ)) * ∑ w,
      flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) f w
  have hG : (∑ x : Loops B → Flavour n, ∏ i, G i (pieceColors x i)) = ∏ i, ∑ f, G i f := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.piCurry (fun (i : Fin B.r) (_ : Fin (B.A i).n) => Flavour n))
      _ _ (fun _ => rfl)
  have hx : (∑ x : Loops B → Flavour n, (∏ j, ((leptonFlavors P H).coeff (x j) : ℂ)) *
      (onHost P (E none) B p' p ℓ t d * ∏ i,
          ∑ w, flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i)
            (d.2 i) (pieceColors x i) w)) =
      onHost P (E none) B p' p ℓ t d * ∏ i, ∑ f, G i f := by
    rw [← hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sigma]
    simp only [G, pieceColors, Finset.prod_mul_distrib]
    ring
  have hblock (i : Fin B.r) : I * blockInner P H E (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) =
      (-1 : ℂ) ^ (B.A i).n * Mixed.norm (B.A i).d * ∑ f, G i f := by
    rw [← flavourInner_blocks hp hd he _ (hgrade i), flavourInner]
    unfold G
    field_simp
  rw [hx, Finset.prod_congr rfl fun i _ => hblock i]
  simp only [Finset.prod_mul_distrib]
  ring

/-- Finite host factorization into a single open line and the independent
inner elements, given the row's amplitude factorization. -/
theorem hostSum_routed {N na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 na κ}
    {g : Grading κ} (hp : Physical P H) (hd : Lower P H D)
    (he : ∀ b, lower (own P H b) (E b)) (hgrade : ∀ i, (B.A i).grade ≤ 1)
    (p' p : Momentum) (ℓ : Fin B.l → Momentum) (t : Ends) (qIn : Fin na → Momentum)
    (μ : Fin na → Fin 4) (k : Line C → Momentum) (e : Loops B ≃ ClosedLoop C)
    (hsign : (fermionSign C : ℂ) = ∏ i, (-1 : ℂ) ^ (B.A i).n)
    (hnorm : Mixed.norm B.l = Mixed.norm B.s * ∏ i, Mixed.norm (B.A i).d)
    (hamp : ∀ x : Loops B → Flavour n,
      contractionAmplitude P (leptonFlavors P H) D C (hostColoring (leptonFlavors P H) e x) g
        (fun _ => p) qIn k (fun _ => t.1) (fun _ => t.2.1) μ =
      ∑ d, onHost P (E none) B p' p ℓ t d * ∏ i,
        ∑ w, flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i)
          (d.2 i) (pieceColors x i) w) :
    (fermionSign C : ℂ) * routedIntegrand P (leptonFlavors P H) D C g B.l (fun _ => p) qIn k
      (fun _ => t.1) (fun _ => t.2.1) μ = blockRaw P H E B p' p t ℓ := by
  rw [routedIntegrand, Graded.regulatedAmplitude, hostColor_sum _ e, hsign]
  change _ * (Mixed.norm B.l * _) = _
  simp only [hnorm, hamp, blockRaw]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := hostSum_piece hp hd he hgrade p' p ℓ d t
  calc
    _ = Mixed.norm B.s * ((∏ i, (-1 : ℂ) ^ (B.A i).n * Mixed.norm (B.A i).d) *
      (∑ x : Loops B → Flavour n, (∏ j, ((leptonFlavors P H).coeff (x j) : ℂ)) *
        (onHost P (E none) B p' p ℓ t d * ∏ i,
          ∑ w, flavourPiece P (leptonFlavors P H) D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i)
            (d.2 i) (pieceColors x i) w))) := by
      simp only [Finset.prod_mul_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by rw [h]; ring

end
end QED.FourLoop.MuonTau

end
