module

public import QED.FourLoop.MuonTau.ReduceIb.Blocks

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine
open QED.ChainPilot.Mixed QED.ChainPilot.Spectral
open QED.LeptonFamilies (own share)
open QED.TwoLoop QED.TwoLoop.NestedVP
open QED.ChainProof.SetANest
open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}
variable (E : Option (Fin n) → Ct)

def pieceParams (P : Params) (H : Fin n → Lepton.HeavyLepton)
    (A : Piece) (b : Option (Fin n)) : Params :=
  if A.n = 0 then P else own P H b

def pieceTerms (D : Terms n) (A : Piece) (b : Option (Fin n)) : Ct :=
  if A.n = 0 then share D none else E b

def pieceCoeff (A : Piece) (b : Option (Fin n)) : ℂ :=
  if A.n = 0 then if b = none then 1 else 0 else 1

def blockLeg (P : Params) (H : Fin n → Lepton.HeavyLepton) (D : Terms n)
    (A : Piece) (b : Option (Fin n)) (a : Duo) : Legs A.d :=
  realLeg (pieceParams P H A b) (pieceTerms E D A b) A a

theorem blockLeg_sum (h : Physical P H) (hd : Lower P H D)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b))
    (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (a : Duo) :
    innerWith (Lepton.leptonFlavors P H) P D A k q a =
      ∑ b : Option (Fin n), pieceCoeff A b * blockLeg E P H D A b a k q := by
  by_cases hn : A.n = 0
  · cases A <;> try contradiction
    rename_i g j
    rw [inner_tree]
    simp [blockLeg, pieceParams, pieceTerms, pieceCoeff, Piece.n, realLeg, Fintype.sum_option]
  · have hn' : A.n = 1 := by cases A <;> simp_all [Piece.n]
    have hc : A.c = 0 := by cases A <;> simp_all [Piece.n, Piece.c]
    rw [inner_split P H D A hn']
    simp only [blockLeg, pieceParams, pieceTerms, pieceCoeff, hn, ↓reduceIte, one_mul, realLeg]
    exact Finset.sum_congr rfl fun b _ => inner_agree _ (h.own_agree hd b _ (hE b)) A hc k q a

private theorem local_change {d : ℕ} {X Y : Params} {G : Clegs d}
    (he : X.ε = Y.ε) (h : Local X G) : Local Y G := by
  refine ⟨h.diff, ?_⟩
  intro Z _ _ _ _ _ _ hd V B k q K Q hk hq
  let T : Track X V Z := ⟨B.rel, B.plus, B.neg, fun hr => by
    obtain ⟨a,b,c⟩ := B.est hr
    exact ⟨by simpa only [he] using a,b,by simpa only [he] using c⟩⟩
  exact h.bound hd T (q := q) (Q := Q) hk hq

private theorem own_epsilon (b : Option (Fin n)) : (own P H b).ε = P.ε := by
  cases b <;> rfl

private theorem piece_epsilon (A : Piece) (b : Option (Fin n)) :
    (pieceParams P H A b).ε = P.ε := by
  unfold pieceParams
  split
  · rfl
  · exact own_epsilon b

theorem blockLocal (h : Physical P H) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b))
    (A : Piece) (b : Option (Fin n)) (a : Duo) :
    ∃ G : Clegs A.d, Local P G ∧ blockLeg E P H D A b a = ChainPilot.Mixed.realPart G := by
  by_cases hn : A.n = 0
  · cases A <;> try contradiction
    rename_i g j
    refine ⟨_, ⟨contact_diff P (share D none) g a, contact_control P (share D none) g a⟩, ?_⟩
    simpa only [blockLeg, pieceParams, pieceTerms, Piece.n, ↓reduceIte] using
      contact_real P (share D none) g j a
  · have hh : PositiveData (own P H b) (E b) :=
      ⟨h.own_physical b, hE b, (own_epsilon (P := P) (H := H) b).symm ▸ he,
        (own_epsilon (P := P) (H := H) b).symm ▸ ht⟩
    obtain ⟨G,hG,hg⟩ := local_lift hh A a
    exact ⟨G, local_change (own_epsilon b) hG, by
      simpa only [blockLeg, pieceParams, pieceTerms, hn, ↓reduceIte] using hg⟩

theorem blockFixed (h : Physical P H) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b)) (i : Fin 3)
    (b : Option (Fin n)) (a : Duo) :
    Fixed (blockLeg E P H D (first i) b a) := by
  have hh : PositiveData (own P H b) (E b) :=
    ⟨h.own_physical b, hE b, (own_epsilon (P := P) (H := H) b).symm ▸ he,
      (own_epsilon (P := P) (H := H) b).symm ▸ ht⟩
  fin_cases i
  · exact first_fixed hh 0 a
  · exact tree_fixed P (share D none) 0 0 a
  · exact tree_fixed P (share D none) 0 1 a

theorem blockComplete (h : Physical P H) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b)) (i : Fin 9)
    (b : Option (Fin n)) (a : Duo) :
    Complete (blockLeg E P H D (second i) b a) := by
  have hh : PositiveData (own P H b) (E b) :=
    ⟨h.own_physical b, hE b, (own_epsilon (P := P) (H := H) b).symm ▸ he,
      (own_epsilon (P := P) (H := H) b).symm ▸ ht⟩
  fin_cases i
  · exact second_complete hh 0 a
  · exact second_complete hh 1 a
  · exact second_complete hh 2 a
  · exact second_complete hh 3 a
  · exact second_complete hh 4 a
  · exact second_complete hh 5 a
  · exact second_complete hh 6 a
  · exact tree_complete P (share D none) 1 0 a
  · exact tree_complete P (share D none) 1 1 a


/-- Exchange the two inner energies with the outer energy for either ordered pair of blocks. -/
theorem blockReduce (h : Physical P H) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b))
    (p' p : Momentum) (t : Ends) (j : Label) (d : Keys) (b c : Option (Fin n)) :
    Reduces (stitch (along P p' p t d)
      (blockLeg E P H D (left j) b d.2.1) (blockLeg E P H D (right j) c d.2.2))
      (contracted (along P p' p t d)
      (blockLeg E P H D (left j) b d.2.1) (blockLeg E P H D (right j) c d.2.2)) := by
  obtain ⟨F,hf,e₁⟩ := blockLocal E (D := D) h he ht hE (left j) b d.2.1
  obtain ⟨G,hg,e₂⟩ := blockLocal E (D := D) h he ht hE (right j) c d.2.2
  obtain ⟨u,hu,hu1,ho⟩ := outside he (frame p' p t d) (leader P d)
  have hj : jointEnergyFirstIntegrable (L (left j) (right j))
      (stitch (along P p' p t d) (blockLeg E P H D (left j) b d.2.1)
        (blockLeg E P H D (right j) c d.2.2)) := by
    rw [along_eq,e₁,e₂]
    exact both_stages ho hf hg he hu hu1
  have co : Continuous (along P p' p t d) := by rw [along_eq]; exact ho.regular hu
  have ca := e₁ ▸ hf.regular
  have cb := e₂ ▸ hg.regular
  apply exchange_contract hj
  intro w
  obtain ⟨r,i,l⟩ := j
  cases r
  · exact exchange_legs co ca cb (outer_growth he p' p t d)
      (blockFixed E (D := D) h he ht hE i b d.2.1)
      (blockComplete E (D := D) h he ht hE l c d.2.2) w
  · exact (exchange_legs co cb ca (outer_growth he p' p t d)
      (blockFixed E (D := D) h he ht hE i c d.2.2)
      (blockComplete E (D := D) h he ht hE l b d.2.1) w).flip

/-- The finite block sum of the individually integrated insertions. -/
def blockInput (P : Params) (H : Fin n → Lepton.HeavyLepton) (D : Terms n)
    (A : Piece) (k : Momentum) (a : Duo) : ℂ :=
  ∑ b, pieceCoeff A b * jointEnergyFirstIntegral A.d (blockLeg E P H D A b a k)

theorem reduceWith (h : Physical P H) (hd : Lower P H D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b))
    (p' p : Momentum) (t : Ends) (j : Label) :
    Reduces (rawWith (Lepton.leptonFlavors P H) P D (left j) (right j) p' p t)
      (fun k => ∑ d, along P p' p t d k *
        blockInput E P H D (left j) k d.2.1 *
        blockInput E P H D (right j) k d.2.2) := by
  let F (d : Keys) (b c : Option (Fin n)) :=
    blockLeg E P H D (left j) b d.2.1
  let G (d : Keys) (b c : Option (Fin n)) :=
    blockLeg E P H D (right j) c d.2.2
  let w (b c : Option (Fin n)) := pieceCoeff (left j) b * pieceCoeff (right j) c
  have hsum := Reduces.sum (f := fun d : Keys => fun ℓ =>
      ∑ b : Option (Fin n), ∑ c : Option (Fin n),
        w b c * stitch (along P p' p t d) (F d b c) (G d b c) ℓ)
    (g := fun d k => ∑ b : Option (Fin n), ∑ c : Option (Fin n),
        w b c * contracted (along P p' p t d) (F d b c) (G d b c) k)
    (fun d => Reduces.sum fun b => Reduces.sum fun c =>
      (blockReduce E (D := D) h he ht hE p' p t j d b c).mul (w b c))
  convert hsum using 1
  · funext ℓ
    unfold rawWith along
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [blockLeg_sum E h hd hE,blockLeg_sum E h hd hE]
    simp only [Finset.mul_sum, Finset.sum_mul, stitch, along, F, G, w]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · funext k
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [blockInput, Finset.mul_sum, Finset.sum_mul, contracted, F, G, w]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring

end

end QED.FourLoop.MuonTau

end
