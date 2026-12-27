/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayScale
public import QED.FourLoop.SetTwoB.TwinSpaceProved
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Decay of the spectral density

Three bounds of the density for `0 < s < t` with constants which are not computed: by
`(1 + φ(s)) / t` for bounded `s` and large `t`, by `1 / t` for `t > 4 s` and large `s`, and by
`edge (t - s)` for comparable large squares.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section
open QED.ChainPilot.Twin.Space.Local RotMean AverageMean
open QED.TwoLoop.UnitVPLink (photonVar)

variable {s t : ℝ}

/-! ### The local terms -/

/-- The sizes of the four local functions. -/
structure Small (s y : ℝ) : Prop where
  nn : 0 ≤ y
  one : y ≤ 1
  le : s * y ≤ 1
  F : |s * locF s| ≤ 24 * y
  N : |s * locN s| ≤ 24 * y
  X : |s * locX s + 1| ≤ 24 * y
  M : |s * locM s + 3| ≤ 24 * y

theorem small_exists (hs : 0 < s) : ∃ y, Small s y := by
  have h : s ∈ photonVar '' Ioo (0 : ℝ) 1 := by rw [image_shell]; exact hs
  obtain ⟨x, hx, rfl⟩ := h
  have x0 := hx.1
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 : 0 < 2 - x := by linarith [hx.2]
  have n1 := h1.ne'
  have n2 := h2.ne'
  have nx := x0.ne'
  have eF : photonVar x * locF (photonVar x) = -(4 * x * (1 - x) ^ 2 / (2 - x)) := by
    rw [locF, phi₂, phi_shell hx, disc_shell hx, photonVar]
    field_simp
    ring
  have eN : photonVar x * locN (photonVar x) = -(8 * x * (3 - x) * (1 - x) ^ 2 / (2 - x) ^ 3) := by
    rw [locN, phi₂, phi₃, phi_shell hx, disc_shell hx, photonVar]
    field_simp
    ring
  have eX : photonVar x * locX (photonVar x) + 1 =
      4 * (1 + x) * (1 - x) ^ 2 / (2 - x) + (1 - x) ^ 2 := by
    rw [locX, phi₂, phi_shell hx, disc_shell hx, photonVar]
    field_simp
    ring
  have eM : photonVar x * locM (photonVar x) + 3 = (1 - x) * (3 + x) := by
    rw [locM, phi_shell hx, photonVar]
    field_simp
    ring
  have q : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
  refine ⟨1 - x, h1.le, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [photonVar, div_mul_cancel₀ _ n1]; nlinarith [hx.2]
  · rw [eF, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ h2]
    have : 4 * x * (1 - x) ^ 2 ≤ 4 * 1 * (1 - x) := by gcongr; exact hx.2.le
    nlinarith [hx.2]
  · have h3 : 0 < 3 - x := by linarith
    rw [eN, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : 8 * x * (3 - x) * (1 - x) ^ 2 ≤ 8 * 1 * 3 * (1 - x) := by
      gcongr
      · exact hx.2.le
      · linarith
    have h4 : 1 ≤ (2 - x) ^ 3 := one_le_pow₀ (by linarith [hx.2])
    nlinarith
  · rw [eX, abs_of_nonneg (by positivity)]
    have : 4 * (1 + x) * (1 - x) ^ 2 / (2 - x) ≤ 8 * (1 - x) := by
      rw [div_le_iff₀ h2]
      have : 4 * (1 + x) * (1 - x) ^ 2 ≤ 4 * 2 * (1 - x) := by gcongr; linarith [hx.2]
      nlinarith [hx.2]
    linarith
  · rw [eM, abs_of_nonneg (by positivity)]
    nlinarith [hx.2]

theorem abs_four {a b c d e f g h A B C D E F G H : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) (hf : |f| ≤ F) (hg : |g| ≤ G) (hh : |h| ≤ H) :
    |a * b + c * d + e * f + g * h| ≤ A * B + C * D + E * F + G * H := by
  have m {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₁ := abs_add_le (a * b + c * d + e * f) (g * h)
  have h₂ := abs_add_le (a * b + c * d) (e * f)
  have h₃ := abs_add_le (a * b) (c * d)
  linarith [m ha hb, m hc hd, m he hf, m hg hh]

theorem Small.sX {y : ℝ} (h : Small s y) : |s * locX s| ≤ 27 := by
  have := abs_le.1 h.X
  exact abs_le.2 ⟨by linarith [h.one], by linarith [h.one]⟩

theorem Small.sM {y : ℝ} (h : Small s y) : |s * locM s| ≤ 27 := by
  have := abs_le.1 h.M
  exact abs_le.2 ⟨by linarith [h.one], by linarith [h.one]⟩

/-- The local terms for a large second square. -/
theorem local_far (hs : 0 < s) (ht : 0 < t) :
    |s * t * local₂ s t + (s * locF s + 3 * (s * locN s))| ≤ 2592 / t := by
  obtain ⟨x, hx⟩ := small_exists hs
  obtain ⟨y, hy⟩ := small_exists ht
  have e : s * t * local₂ s t + (s * locF s + 3 * (s * locN s)) =
      s * locF s * (t * locX t + 1) + s * locX s * (t * locF t) +
        s * locN s * (t * locM t + 3) + s * locM s * (t * locN t) := by
    rw [local₂]; ring
  have n₁ : |s * locF s| ≤ 27 := hx.F.trans (by linarith [hx.one])
  have n₂ : |s * locN s| ≤ 27 := hx.N.trans (by linarith [hx.one])
  have h := abs_four n₁ hy.X hx.sX hy.F n₂ hy.M hx.sM hy.N
  rw [e, le_div_iff₀ ht]
  have := hy.le
  calc _ ≤ (27 * (24 * y) + 27 * (24 * y) + 27 * (24 * y) + 27 * (24 * y)) * t := by gcongr
    _ = 2592 * (t * y) := by ring
    _ ≤ 2592 := by linarith

/-- The local terms for `s ≤ t`. -/
theorem local_near (hs : 0 < s) (h : s ≤ t) : |s * t * local₂ s t| ≤ 2592 / s := by
  obtain ⟨x, hx⟩ := small_exists hs
  obtain ⟨y, hy⟩ := small_exists (hs.trans_le h)
  have e : s * t * local₂ s t = s * locF s * (t * locX t) + s * locX s * (t * locF t) +
        s * locN s * (t * locM t) + s * locM s * (t * locN t) := by
    rw [local₂]; ring
  have h := abs_four hx.F hy.sX hx.sX hy.F hx.N hy.sM hx.sM hy.N
  rw [e, le_div_iff₀ hs]
  have h₁ := hx.le
  have h₂ : s * y ≤ 1 := (mul_le_mul_of_nonneg_right ‹s ≤ t› hy.nn).trans hy.le
  calc _ ≤ (24 * x * 27 + 27 * (24 * y) + 24 * x * 27 + 27 * (24 * y)) * s := by gcongr
    _ = 1296 * (s * x) + 1296 * (s * y) := by ring
    _ ≤ 2592 := by linarith

theorem lead_local (s : ℝ) : 3 * leadL s + 2 * leadS s = -(locF s + 3 * locN s) / 4 := by
  rw [leadL, leadS, locF, locN]
  ring

/-! ### Uniform constants -/

theorem uniform {ι : Type*} (M : List ι) (P : ι → ℝ → Prop)
    (hP : ∀ i a b, a ≤ b → P i a → P i b) (h : ∀ i ∈ M, ∃ K : ℝ, 0 ≤ K ∧ P i K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ∈ M, P i K := by
  induction M with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons i M ih =>
    obtain ⟨a, ha, pa⟩ := h i List.mem_cons_self
    obtain ⟨b, hb, pb⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨a + b, add_nonneg ha hb, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hP _ _ _ (by linarith) pa
    · exact hP _ _ _ (by linarith) (pb j hj)

/-! ### A large second square -/

/-- The seven families, in the order crossed, corner, corner, ladder, ladder, self, self. -/
def tails : List (List (ℕ × Term)) := [plain (crossTerms.map flipT), plain cornerTerms,
  plain (cornerTerms.map flipT), plain ladderTerms, plain (ladderTerms.map flipT), selfFar,
  plain (selfTerms.map flipT)]

theorem tails_fit : ∀ L ∈ tails, FitsAll L ∧ Mild L := by decide +kernel

theorem flip_vanish : Vanish (plain (crossTerms.map flipT)) ∧
    Vanish (plain (cornerTerms.map flipT)) ∧ Vanish (plain (ladderTerms.map flipT)) ∧
    Vanish (plain (selfTerms.map flipT)) := by decide +kernel

theorem tails_still (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    ∀ L ∈ tails, Still L 1 s t ∧ Still L 0 s t := by
  obtain ⟨v₁, v₂, v₃, v₄⟩ := flip_vanish
  have f {G : List Term} (h : Still (plain G) 1 t s) : Still (plain (G.map flipT)) 1 s t := by
    rw [Still, Avg_flip]; exact h
  simp only [tails, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨f (still_cross ht hs h.symm), Avg_vanish v₁ 0 s t⟩,
    ⟨still_corner hs ht h (.inr rfl), still_corner hs ht h (.inl rfl)⟩,
    ⟨f (still_corner ht hs h.symm (.inr rfl)), Avg_vanish v₂ 0 s t⟩,
    ⟨still_ladder hs ht h (.inr rfl), still_ladder hs ht h (.inl rfl)⟩,
    ⟨f (still_ladder ht hs h.symm (.inr rfl)), Avg_vanish v₃ 0 s t⟩,
    ⟨still_selfFar hs ht h (.inr rfl), still_selfFar hs ht h (.inl rfl)⟩,
    ⟨f (still_self ht hs h.symm), Avg_vanish v₄ 0 s t⟩⟩

theorem phi_nn (hs : 0 < s) : 0 ≤ phi s := by
  have := disc_pos hs
  unfold phi
  positivity

/-- The range of a large second square. -/
def Tail (s t : ℝ) : Prop := (s ≤ 16 ∧ 4096 < t) ∨ (16 < s ∧ 144 * s ≤ t)

theorem tails_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ L ∈ tails, ∀ s t : ℝ, 0 < s → Tail s t →
    ‖Avg L 1 1 s t - Avg L 1 0 s t‖ ≤ K * (1 + phi s) / (s * t ^ 2) := by
  refine uniform tails (fun L K => ∀ s t : ℝ, 0 < s → Tail s t →
    ‖Avg L 1 1 s t - Avg L 1 0 s t‖ ≤ K * (1 + phi s) / (s * t ^ 2)) ?_ ?_
  · intro L a b hab h s t hs ht
    have := phi_nn hs
    exact (h s t hs ht).trans (by gcongr)
  · intro L hL
    obtain ⟨hF, hM⟩ := tails_fit L hL
    obtain ⟨K, hK, h⟩ := avg_scale hF hM
    set C : ℝ := 2304 * (Cost L (1 / 4) (1 / 6) 2 (12 / 11) (24 / 13) : ℝ)
    refine ⟨K + |C|, by positivity, fun s t hs ht => ?_⟩
    have hp := phi_nn hs
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine (h s t hs h₁ h₂).trans ?_
      gcongr
      linarith [abs_nonneg C]
    · have ht0 : 0 < t := by linarith
      obtain ⟨a, b⟩ := tails_still hs ht0 (by linarith : s < t).ne L hL
      refine (avg_far hF h₁ h₂ a b).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      change C ≤ _
      nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg hK hp, mul_nonneg (abs_nonneg C) hp]

theorem mid_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ L ∈ tails, ∀ s t : ℝ, 16 < s → 4 * s ≤ t →
    ‖Avg L 1 1 s t‖ ≤ K / (s * (s * t)) := by
  refine uniform tails (fun L K => ∀ s t : ℝ, 16 < s → 4 * s ≤ t →
    ‖Avg L 1 1 s t‖ ≤ K / (s * (s * t))) ?_ ?_
  · intro L a b hab h s t hs ht
    refine (h s t hs ht).trans ?_
    have : 0 < s := by linarith
    have : 0 < t := by linarith
    gcongr
  · intro L hL
    refine ⟨|32 * (Cost L (1 / 4) (1 / 2) 2 (4 / 3) 8 : ℝ)|, abs_nonneg _, fun s t hs ht => ?_⟩
    have : 0 < s := by linarith
    have : 0 < t := by linarith
    refine (avg_mid (tails_fit L hL).1 hs ht
      (tails_still (by linarith) (by linarith) (by linarith : s < t).ne L hL).1).trans ?_
    gcongr
    exact le_abs_self _

/-- The open density as a sum over the seven families. -/
theorem open_tails (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    openDensity s t = 2 * (Avg (plain (crossTerms.map flipT)) 1 1 s t).re +
      2 * ((Avg (plain cornerTerms) 1 1 s t).re + (Avg (plain (cornerTerms.map flipT)) 1 1 s
        t).re) +
      ((Avg (plain ladderTerms) 1 1 s t).re + (Avg (plain (ladderTerms.map flipT)) 1 1 s t).re) +
      2 * ((Avg selfFar 1 1 s t).re + (Avg (plain (selfTerms.map flipT)) 1 1 s t).re) := by
  rw [← levels steps hs ht h, level_there crossTerms s t, level_there cornerTerms s t,
    level_there ladderTerms s t, level_there selfTerms s t, level_here cornerTerms s t,
    level_here ladderTerms s t, level_here selfTerms s t, self_far hs ht h]

theorem abs_seven {a b c d e f g E : ℝ} (ha : |a| ≤ E) (hb : |b| ≤ E) (hc : |c| ≤ E)
    (hd : |d| ≤ E) (he : |e| ≤ E) (hf : |f| ≤ E) (hg : |g| ≤ E) :
    |2 * a + 2 * (b + c) + (d + e) + 2 * (f + g)| ≤ 12 * E := by
  rw [abs_le] at *
  constructor <;> linarith

/-- The density for a large second square. -/
theorem rho_tail : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 0 < s → Tail s t →
    |rho s t| ≤ K * (1 + phi s) / t := by
  obtain ⟨K, hK, h⟩ := tails_bound
  refine ⟨12 * K + 648, by positivity, fun s t hs ht => ?_⟩
  have hst : s < t := by rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  have ht0 := hs.trans hst
  have hp := phi_nn hs
  have b (L) (hL : L ∈ tails) (v : ℝ) (hv : (Avg L 1 0 s t).re = v) :
      |(Avg L 1 1 s t).re - v| ≤ K * (1 + phi s) / (s * t ^ 2) := by
    rw [← hv, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h L hL s t hs ht)
  obtain ⟨v₁, v₂, v₃, v₄⟩ := flip_vanish
  have z {L : List (ℕ × Term)} (h : Vanish L) : (Avg L 1 0 s t).re = 0 := by
    rw [Avg_vanish h, Complex.zero_re]
  have h₇ := abs_seven (b _ (by simp [tails]) 0 (z v₁))
    (b _ (by simp [tails]) _ (lead_corner hs ht0 hst.ne)) (b _ (by simp [tails]) 0 (z v₂))
    (b _ (by simp [tails]) _ (lead_ladder hs ht0 hst.ne)) (b _ (by simp [tails]) 0 (z v₃))
    (b _ (by simp [tails]) _ (lead_self hs ht0 hst.ne)) (b _ (by simp [tails]) 0 (z v₄))
  have hl := local_far hs ht0
  have e₁ := open_tails hs ht0 hst.ne
  have e₂ := lead_local s
  set D := 2 * ((Avg (plain (crossTerms.map flipT)) 1 1 s t).re - 0) +
      2 * (((Avg (plain cornerTerms) 1 1 s t).re - leadL s / t) +
        ((Avg (plain (cornerTerms.map flipT)) 1 1 s t).re - 0)) +
      (((Avg (plain ladderTerms) 1 1 s t).re - leadL s / t) +
        ((Avg (plain (ladderTerms.map flipT)) 1 1 s t).re - 0)) +
      2 * (((Avg selfFar 1 1 s t).re - leadS s / t) +
        ((Avg (plain (selfTerms.map flipT)) 1 1 s t).re - 0)) with hD
  have e₃ : openDensity s t = D + (3 * leadL s + 2 * leadS s) / t := by rw [e₁, hD]; ring
  have e : rho s t = s * t * D -
      (s * t * local₂ s t + (s * locF s + 3 * (s * locN s))) / 4 := by
    rw [rho, e₃, e₂]
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (mul_pos hs ht0), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc _ ≤ s * t * (12 * (K * (1 + phi s) / (s * t ^ 2))) + 2592 / t / 4 := by gcongr
    _ = (12 * K * (1 + phi s) + 648 * (1 + 0)) / t := by field_simp; ring
    _ ≤ (12 * K * (1 + phi s) + 648 * (1 + phi s)) / t := by gcongr
    _ = _ := by ring

/-- The density for `t > 4 s` and large `s`. -/
theorem rho_wide : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 16 < s → 4 * s ≤ t → |rho s t| ≤ K / t := by
  obtain ⟨K₁, h₁, b₁⟩ := rho_tail
  obtain ⟨K₂, h₂, b₂⟩ := mid_bound
  refine ⟨2 * K₁ + 144 * (12 * K₂ + 648), by positivity, fun s t hs ht => ?_⟩
  have hs0 : 0 < s := by linarith
  have hst : s < t := by linarith
  have ht0 := hs0.trans hst
  rcases le_or_gt (144 * s) t with h | h
  · refine (b₁ s t hs0 (.inr ⟨hs, h⟩)).trans ?_
    have hp : phi s ≤ 1 := by
      have := disc_pos hs0
      rw [phi, div_le_one (by positivity)]
      linarith
    gcongr
    nlinarith
  · have b (L) (hL : L ∈ tails) : |(Avg L 1 1 s t).re| ≤ K₂ / (s * (s * t)) :=
      (Complex.abs_re_le_norm _).trans (b₂ L hL s t hs ht)
    have h₇ := abs_seven (b _ (by simp [tails] : plain (crossTerms.map flipT) ∈ tails))
      (b _ (by simp [tails] : plain cornerTerms ∈ tails))
      (b _ (by simp [tails] : plain (cornerTerms.map flipT) ∈ tails))
      (b _ (by simp [tails] : plain ladderTerms ∈ tails))
      (b _ (by simp [tails] : plain (ladderTerms.map flipT) ∈ tails))
      (b _ (by simp [tails] : selfFar ∈ tails))
      (b _ (by simp [tails] : plain (selfTerms.map flipT) ∈ tails))
    rw [← open_tails hs0 ht0 hst.ne] at h₇
    have hl := local_near hs0 hst.le
    have e : rho s t = s * t * openDensity s t - s * t * local₂ s t / 4 := by rw [rho]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (s * t) (openDensity s t), abs_of_pos (mul_pos hs0 ht0), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc _ ≤ s * t * (12 * (K₂ / (s * (s * t)))) + 2592 / s / 4 := by gcongr
      _ = (12 * K₂ + 648) / s := by field_simp; ring
      _ ≤ (144 * (12 * K₂ + 648)) / t := by
        rw [div_le_div_iff₀ hs0 ht0]
        have : 0 ≤ 12 * K₂ + 648 := by positivity
        nlinarith
      _ ≤ _ := by gcongr; linarith

/-! ### Comparable squares -/

/-- The bound near equal squares. -/
def edge (u : ℝ) : ℝ := if u ≤ 1 then 1 / √u else 1 / u

theorem peak_edge (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    max s t * peak s t ≤ 3 * edge |t - s| := by
  have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 h.symm)
  have hm : 0 < max s t := hs.trans_le (le_max_left _ _)
  have hr := sqrt_pos.2 hd
  unfold edge
  split_ifs with h₁
  · have h₂ : √|t - s| ≤ 1 := Real.sqrt_le_one.2 h₁
    calc max s t * peak s t ≤ max s t * ((1 / 4 + 3 * π / 4 / √|t - s|) / max s t) := by
          gcongr; exact peak_near hs ht h
      _ = 1 / 4 + 3 * π / 4 / √|t - s| := by field_simp
      _ ≤ 1 / 4 * (1 / √|t - s|) + 3 * 3.15 / 4 / √|t - s| := by
          have := Real.pi_lt_d2
          have h₃ : 1 ≤ 1 / √|t - s| := by rw [le_div_iff₀ hr]; linarith
          have h₄ : 3 * π / 4 / √|t - s| ≤ 3 * 3.15 / 4 / √|t - s| := by gcongr
          linarith
      _ = 2.6125 * (1 / √|t - s|) := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc max s t * peak s t ≤ max s t * (1 / (max s t * |t - s|)) := by
          gcongr; exact peak_far hs ht h
      _ = 1 / |t - s| := by field_simp
      _ ≤ _ := by linarith [one_div_pos.2 hd]

/-- The four graphs. -/
def graphs : List (List Term) := [crossTerms, cornerTerms, ladderTerms, selfTerms]

theorem graphs_fit : ∀ G ∈ graphs, MassFits (plain G) := by decide +kernel

theorem graphs_close : ∀ G ∈ graphs, ∀ T ∈ G, ∃ M, Matches T M ∧ Close M := by
  have key : (Close ladderNear1 ∧ Close selfNear1 ∧ Close selfNear2 ∧ Close cornerNear1) ∧
      (Close cornerNear2 ∧ Close cornerNear3) ∧
      Close crossNear1 ∧ Close crossNear2 ∧ Close crossNear3 := by decide +kernel
  obtain ⟨⟨l₁, s₁, s₂, c₁⟩, ⟨c₂, c₃⟩, x₁, x₂, x₃⟩ := key
  simp only [graphs, crossTerms, cornerTerms, ladderTerms, selfTerms, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨⟨crossNear1, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, x₁⟩,
      ⟨crossNear2, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, x₂⟩,
      ⟨crossNear3, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, x₃⟩⟩,
    ⟨⟨cornerNear1, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, c₁⟩,
      ⟨cornerNear2, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, c₂⟩,
      ⟨cornerNear3, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, c₃⟩⟩,
    ⟨ladderNear1, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, l₁⟩,
    ⟨selfNear1, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, s₁⟩,
    ⟨selfNear2, ⟨rfl, rfl, rfl, fun μ x => ?_⟩, s₂⟩⟩
  all_goals
    simp only [top, crossNear1, crossNear2, crossNear3, cornerNear1, cornerNear2, cornerNear3,
      ladderNear1, selfNear1, selfNear2, turned, whole, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, massPow, weight, mono, List.prod_cons, List.prod_nil,
      Fin.isValue, Matrix.cons_val, one_pow, mul_one]
    norm_num
    ring

theorem near_level : ∃ K : ℝ, 0 ≤ K ∧ ∀ G ∈ graphs, ∀ a b : ℝ, Pair a b →
    a * b * |level G a b| ≤ K * edge |b - a| := by
  refine uniform graphs (fun G K => ∀ a b : ℝ, Pair a b →
    a * b * |level G a b| ≤ K * edge |b - a|) ?_ ?_
  · intro G K K' hK h a b hp
    refine (h a b hp).trans ?_
    have : 0 ≤ edge |b - a| := by unfold edge; split_ifs <;> positivity
    gcongr
  · intro G hG
    obtain ⟨K, hK, h⟩ := near_avg (graphs_close G hG) (graphs_fit G hG)
    refine ⟨K * 3, by positivity, fun a b hp => ?_⟩
    have ha : 0 < a := by linarith [hp.first]
    have hb : 0 < b := by linarith [hp.second]
    have h₀ : Avg (plain G) 0 1 a b = 0 := by
      have : ∀ G ∈ graphs, Avg (plain G) 0 1 a b = 0 := by
        simp only [graphs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨still_cross ha hb hp.ne, still_corner ha hb hp.ne (.inr rfl),
          still_ladder ha hb hp.ne (.inr rfl), still_self ha hb hp.ne⟩
      exact this G hG
    have h₁ := h a b hp
    rw [h₀, sub_zero] at h₁
    have h₂ : |level G a b| ≤ K * (a⁻¹ * peak a b) := by
      rw [level_here]; exact (Complex.abs_re_le_norm _).trans h₁
    have h₃ : 0 ≤ K * peak a b := by
      have : 0 ≤ K * (a⁻¹ * peak a b) := (abs_nonneg _).trans h₂
      calc 0 ≤ a * (K * (a⁻¹ * peak a b)) := mul_nonneg ha.le this
        _ = _ := by field_simp
    calc a * b * |level G a b| ≤ a * b * (K * (a⁻¹ * peak a b)) := by gcongr
      _ = b * (K * peak a b) := by field_simp
      _ ≤ max a b * (K * peak a b) := by gcongr; exact le_max_right _ _
      _ = K * (max a b * peak a b) := by ring
      _ ≤ K * (3 * edge |b - a|) := mul_le_mul_of_nonneg_left (peak_edge ha hb hp.ne) hK
      _ = _ := by ring

/-- The density for comparable large squares. -/
theorem rho_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 16 < s → s < t → t ≤ 4 * s →
    |rho s t| ≤ K * edge (t - s) := by
  obtain ⟨K, hK, h⟩ := near_level
  refine ⟨12 * K + 1944, by positivity, fun s t hs hst ht => ?_⟩
  have hs0 : 0 < s := by linarith
  have ht0 := hs0.trans hst
  have hd : 0 < t - s := sub_pos.2 hst
  have p₁ : Pair s t := ⟨hs, by linarith, by linarith, ht, hst.ne⟩
  have p₂ : Pair t s := ⟨by linarith, hs, ht, by linarith, hst.ne'⟩
  have b₁ (G) (hG : G ∈ graphs) : |s * t * level G s t| ≤ K * edge (t - s) := by
    have := h G hG s t p₁
    rwa [abs_of_pos hd, ← abs_of_pos (mul_pos hs0 ht0), ← abs_mul] at this
  have b₂ (G) (hG : G ∈ graphs) : |s * t * level G t s| ≤ K * edge (t - s) := by
    have := h G hG t s p₂
    rwa [abs_sub_comm, abs_of_pos hd, mul_comm t s, ← abs_of_pos (mul_pos hs0 ht0),
      ← abs_mul] at this
  have g₁ : crossTerms ∈ graphs := by simp [graphs]
  have g₂ : cornerTerms ∈ graphs := by simp [graphs]
  have g₃ : ladderTerms ∈ graphs := by simp [graphs]
  have g₄ : selfTerms ∈ graphs := by simp [graphs]
  have h₇ := abs_seven (b₂ _ g₁) (b₁ _ g₂) (b₂ _ g₂) (b₁ _ g₃) (b₂ _ g₃) (b₁ _ g₄) (b₂ _ g₄)
  have hl := local_near hs0 hst.le
  have e : rho s t = (2 * (s * t * level crossTerms t s) +
      2 * (s * t * level cornerTerms s t + s * t * level cornerTerms t s) +
      (s * t * level ladderTerms s t + s * t * level ladderTerms t s) +
      2 * (s * t * level selfTerms s t + s * t * level selfTerms t s)) -
        s * t * local₂ s t / 4 := by
    rw [rho, ← levels steps hs0 ht0 hst.ne]; ring
  have hedge : 1 / s ≤ 3 * edge (t - s) := by
    unfold edge
    split_ifs with h₁
    · have h₂ : √(t - s) ≤ 1 := Real.sqrt_le_one.2 h₁
      have := sqrt_pos.2 hd
      rw [← mul_div_assoc, div_le_div_iff₀ hs0 this]
      linarith
    · rw [← mul_div_assoc, div_le_div_iff₀ hs0 hd]
      linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div (s * t * local₂ s t), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc _ ≤ 12 * (K * edge (t - s)) + 2592 / s / 4 := by gcongr
    _ = 12 * (K * edge (t - s)) + 648 * (1 / s) := by ring
    _ ≤ 12 * (K * edge (t - s)) + 648 * (3 * edge (t - s)) := by gcongr
    _ = _ := by ring

end
end QED.ChainPilot.Twin.Space.Decay
end
