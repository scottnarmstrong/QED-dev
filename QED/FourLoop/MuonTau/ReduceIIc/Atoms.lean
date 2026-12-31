module

public import QED.FourLoop.MuonTau.ReduceIIc.Selection
public import QED.TotalProof.LeptonBPauli
public import QED.FourLoop.SetTwo.SpectraZero

/-! Reuse the decomposition of a signed loop measure into admissible electron parameter sets. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine (Ct flavors noHeavy lower)
open QED.TotalProof.LeptonB
open QED.GradedProof.X2 (hmParams hm_conditions)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem Physical.base (hp : Physical P H) : Base P H :=
  ⟨hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.he, hp.ordered, hp.small,
    hp.electron.first, hp.electron.second, hp.electron.charge, hp.electron.mass,
    hp.heavy, fun i => (hp.pairs i).first, fun i => (hp.pairs i).second,
    fun i => (hp.pairs i).charge, fun i => (hp.pairs i).mass⟩

/-- A lower solution fixes the local photon entry by the signed loop measure. -/
theorem Physical.photonEntry (hp : Physical P H) {D : Terms n} (hd : Lower P H D) :
    P.e ^ 2 * D.d₃ 0 = dOf P.e (leptonFlavors P H) := by
  have hbase : Base (hmParams P D) H := ⟨hp.hm, hp.photon, hp.photon.trans hp.ordered,
    hp.he, hp.ordered, hp.small, hp.electron.first, hp.electron.second, hp.electron.charge,
    hp.electron.mass, hp.heavy, fun i => (hp.pairs i).first, fun i => (hp.pairs i).second,
    fun i => (hp.pairs i).charge, fun i => (hp.pairs i).mass⟩
  exact delta3_eq_dOf hbase (hm_conditions P H D hp.hm hp.photon
    (hp.photon.trans hp.ordered) hd).2.2

/-- The one-pair parameter sets use the original open mass and photon regulators. -/
def atomParams (P : Params) (H : Fin n → HeavyLepton) (a : Atom n) : Params :=
  t1Set P (atomMass P H a) (auxX P H)

theorem Physical.atomPhysical (hp : Physical P H) (a : Atom n) :
    ChainPilot.KS.Physical (atomParams P H a) := by
  have ha := admissible_t1Set hp.hm hp.photon (hp.photon.trans hp.ordered) hp.he hp.ordered
    hp.small (atomMass_gt hp.base a) (lt_auxX hp.base).1 (atomMass_lt_auxX hp.base a).ne
  exact ⟨⟨ha.he, ha.hm, ha.hmγ, ha.hmγ.trans ha.hmγΛ, ha.hM₁, ha.hM₂, ha.hPV₁, ha.hPV₂⟩, ha.hmγΛ, ha.hmγm⟩

/-- Choose genuine lower data for the auxiliary one-pair theories. -/
def atomTerms (hp : Physical P H) (a : Atom n) : Ct :=
  Classical.choose (hp.atomPhysical a).toRegulated.lower_exists

theorem atomTerms_lower (hp : Physical P H) (a : Atom n) :
    lower (atomParams P H a) (atomTerms hp a) :=
  Classical.choose_spec (hp.atomPhysical a).toRegulated.lower_exists

/-- The signed sum against any mass test is the finite combination of the auxiliary theories. -/
theorem Physical.sum_atomFlavours {E : Type} [AddCommGroup E] [Module ℝ E]
    (hp : Physical P H) (G : ℝ → E) :
    ∑ f, (leptonFlavors P H).coeff f • G ((leptonFlavors P H).mass f) =
      ∑ a, atomWeight P H a • ∑ j, (flavors (atomParams P H a)).coeff j •
        G ((flavors (atomParams P H a)).mass j) := by
  rw [sum_leptonFlavors_atoms hp.base G]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  unfold nu
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

/-- The order-two local photon entry is linear in this same decomposition. -/
theorem Physical.photonEntry_atoms (hp : Physical P H) {D : Terms n} (hd : Lower P H D) :
    D.d₃ 0 = ∑ a, atomWeight P H a * (atomTerms hp a).d₃ 0 := by
  have hb (a : Atom n) : Physical (atomParams P H a) noHeavy := by
    have hh := hp.atomPhysical a
    exact ⟨⟨hh.he, hh.hm, fun j => j.elim0, ⟨hh.h₁, hh.h₂, hh.ha, hh.hb⟩,
      fun j => j.elim0⟩, hh.hγ, hh.hL, hh.ht⟩
  have he (a : Atom n) : (atomParams P H a).e = P.e := rfl
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.he)
  rw [hp.photonEntry hd, Finset.mul_sum]
  have h (a : Atom n) := (hb a).photonEntry (atomTerms_lower hp a)
  simp only [he] at h
  unfold dOf
  have hsum := hp.sum_atomFlavours (piZero P.e)
  simp only [smul_eq_mul] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh : P.e ^ 2 * (atomTerms hp a).d₃ 0 = ∑ j, (flavors (atomParams P H a)).coeff j *
      piZero P.e ((flavors (atomParams P H a)).mass j) := h a
  rw [← hh]
  ring

end QED.FourLoop.MuonTau

end

end
