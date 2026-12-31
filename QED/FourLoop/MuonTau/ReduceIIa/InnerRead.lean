module

public import QED.FourLoop.MuonTau.ReduceIIa.FactorRead

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded
open QED.OrderNine (Fields Ct flavors lower)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Duo Cell)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {F : Type}

/-- The sole cycle of a loop polarization determines its painted label.
A local photon vertex has no cycle and may use the default label. -/
def pickLabel (Φ : Lepton.Flavors F) (A : Piece) (x : Fin A.n → F) : F :=
  if h : 0 < A.n then x ⟨0,h⟩ else Φ.openLine

theorem pickLabel_eq (Φ : Lepton.Flavors F) (A : Piece) (x : Fin A.n → F)
    (j : Fin A.n) : pickLabel Φ A x = x j := by
  have h : A.n ≤ 1 := by cases A <;> simp
  have hn : 0 < A.n := Nat.zero_lt_of_lt j.isLt
  simp only [pickLabel, dite_eq_left hn]
  congr 1
  exact Fin.ext (by omega)

/-- The painted spin sum is independent of the auxiliary label for a local
photon vertex, and reads the selected label for a fermion-loop piece. -/
theorem painted_cell_eq (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (A : Piece) (x : Fin A.n → F) (a : F) (ha : ∀ j, x j = a)
    (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) (s : Cell A) :
    Mixed.pieceTerm (paintParams P Φ a) (paintTerms Φ D a) A k q b (fun _ => .inl 1) s =
      Mixed.pieceTerm (paintParams P Φ (pickLabel Φ A x)) (paintTerms Φ D (pickLabel Φ A x))
        A k q b (fun _ => .inl 1) s := by
  by_cases hn : 0 < A.n
  · rw [pickLabel_eq Φ A x ⟨0, hn⟩, ha]
  · cases A <;> simp_all [Mixed.pieceTerm, Mixed.siteTerm, Mixed.spinTerm, Mixed.internalTerm,
      Mixed.ctTerm, paintParams, paintTerms]

/-- A painted polarization integrand keeps the flavour and spin sums grouped. -/
def paintedInner [Fintype F] (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) :=
  (-1 : ℂ) ^ A.n * (1 / I) * Mixed.norm A.d *
    ∑ x : Fin A.n → F, (∏ j, (Φ.coeff (x j) : ℂ)) *
      ∑ w, Mixed.pieceTerm (paintParams P Φ (pickLabel Φ A x)) (paintTerms Φ D (pickLabel Φ A x))
        A k q b (fun _ => .inl 1) w

/-- The complete flavour table is the disjoint union of its physical blocks. -/
theorem sum_block_copy (G : Flavour n → ℂ) :
    ∑ f, G f = ∑ i : Option (Fin n), ∑ j : Fin 3, G (blockCopy i j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option]
  rfl

/-- A function on a one-element cycle set is exactly one free flavour label. -/
theorem sum_painted [Fintype F] {A : Piece} (hn : A.n = 1) (Φ : Lepton.Flavors F)
    (G : F → ℂ) :
    ∑ x : Fin A.n → F, (∏ j, (Φ.coeff (x j) : ℂ)) * G (pickLabel Φ A x) =
      ∑ a : F, (Φ.coeff a : ℂ) * G a := by
  classical
  let : Unique (Fin A.n) := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (by simp [hn]))
  refine Fintype.sum_equiv (Equiv.funUnique (Fin A.n) F) _ _ fun x => ?_
  rw [Fintype.prod_unique, pickLabel_eq Φ A x default]
  rfl

/-- The ordinary one-block polarization integrand similarly has one free label
when there is a closed fermion loop. -/
theorem inner_single (P : Params) (D : Ct) (A : Piece) (hn : A.n = 1)
    (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) :
    Mixed.inner P D A k q b = (-1 : ℂ) ^ A.n * (1 / I) * Mixed.norm A.d *
      ∑ j : Fin 3, (P.loopCoeff j : ℂ) *
        ∑ w, Mixed.pieceTerm P D A k q b (fun _ => .inl j) w := by
  classical
  let : Unique (Fin A.n) := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (by simp [hn]))
  unfold Mixed.inner Mixed.weight
  congr 1
  rw [← (Equiv.funUnique (Fin A.n) Fields).symm.sum_comp, Fintype.sum_sum_type]
  simp only [Fintype.prod_unique, Equiv.funUnique_symm_apply, flavors, Lepton.leptonFlavors]
  have he (f : Fields) : (uniqueElim f : Fin A.n → Fields) = fun _ => f :=
    funext fun i => uniqueElim_const f i
  simp [he]

/-- The full painted fermion-loop integrand is the sum of its complete blocks. -/
theorem painted_inner_loop (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    (A : Piece) (hn : A.n = 1) (hc : A.c = 0) (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) :
    paintedInner P (leptonFlavors P H) D A k q b =
      ∑ i, Mixed.inner (blockParamsIIa P H i) (E i) A k q b := by
  unfold paintedInner
  rw [sum_painted hn (leptonFlavors P H) (fun a => ∑ w,
    Mixed.pieceTerm (paintParams P (leptonFlavors P H) a) (paintTerms (leptonFlavors P H) D a)
      A k q b (fun _ => .inl 1) w), sum_block_copy]
  simp only [inner_single _ _ A hn, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [block_coeff]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun w _ => ?_)
  exact block_piece hp hd i j (E i) (hE i) A hc k q b w

/-- With no cycle the local photon integrand is just its photon vertex. -/
theorem inner_treeIIa (P : Params) (D : Ct) (j : Fin 2) (k : Momentum)
    (q : Fin (Piece.tree 1 j).d → Momentum) (b : Duo) :
    Mixed.inner P D (.tree 1 j) k q b = (1 / I) * Mixed.ctTerm P D 1 k b := by
  simp [Mixed.inner, Mixed.weight, Mixed.pieceTerm, Mixed.siteTerm, Mixed.spinTerm, Mixed.internalTerm,
    Mixed.norm, Piece.grade]

/-- The local photon counterterm, too, is the sum of the physical blocks. -/
theorem painted_inner_tree (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    (j : Fin 2) (k : Momentum) (q : Fin (Piece.tree 1 j).d → Momentum) (b : Duo) :
    paintedInner P (leptonFlavors P H) D (.tree 1 j) k q b =
      ∑ i, Mixed.inner (blockParamsIIa P H i) (E i) (.tree 1 j) k q b := by
  have hL : paintedInner P (leptonFlavors P H) D (.tree 1 j) k q b =
      (1 / I) * QED.TwoLoop.Insertion.photonCtFactor (P.e ^ 4 * D.d₃ 1) k b.1 b.2 := by
    simp [paintedInner, Mixed.pieceTerm, Mixed.siteTerm, Mixed.spinTerm, Mixed.internalTerm,
      Mixed.norm, Piece.grade, Mixed.ctTerm, paintParams, paintTerms]
  rw [hL]
  simp only [inner_treeIIa, ← Finset.mul_sum]
  apply congrArg ((1 / I) * ·)
  have he (i : Option (Fin n)) : (blockParamsIIa P H i).e = P.e := by cases i <;> rfl
  simp only [Mixed.ctTerm, he, QED.TwoLoop.Insertion.photonCtFactor,
    photon_ct_blocks hp hd E hE]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

end QED.FourLoop.MuonTau

end
end
