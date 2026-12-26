/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A balanced-digit residual check without large coefficient convolutions
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open Packed

def cap : ℤ := 10^120

def unpack : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, z => first cap z :: unpack n (rest cap z)

theorem recovery (p : List ℤ) {n : ℕ} (hp : mass p ≤ cap)
    (hl : p.length ≤ n) (x : ℝ) :
    ev (unpack n (pack cap p)) x = ev p x := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    rfl
  | succ n ih =>
    cases p with
    | nil =>
      have h := Packed.read (c:=cap) (z:=0) (a:=0) (by simpa only [mass,abs_zero] using hp)
      simp only [mul_zero,add_zero] at h
      have h' := ih [] hp (by simp)
      rw [pack,unpack,h.1,h.2]
      rw [pack] at h'
      simp only [ev,Int.cast_zero,h',mul_zero,add_zero]
    | cons a p =>
      rw [mass] at hp
      rw [List.length_cons] at hl
      have := nonneg p
      obtain ⟨ha,hb⟩ := Packed.read (a:=a) (c:=cap) (z:=pack cap p) (by omega)
      rw [pack,unpack,ev,ha,hb,ih p (by linarith [abs_nonneg a]) (by omega),ev]

structure Packet where
  size : ℕ
  norm : ℤ
  code : ℤ

namespace Packet

def ofList (p : List ℤ) : Packet := ⟨p.length,mass p,pack cap p⟩
def add (u v : Packet) := mk (max u.size v.size) (u.norm+v.norm) (u.code+v.code)
def mul (u v : Packet) := mk (u.size+v.size) (u.norm*v.norm) (u.code*v.code)

def Represents (a : Packet) (f : ℝ → ℝ) :=
  ∃ p : List ℤ, p.length ≤ a.size ∧ mass p ≤ a.norm ∧ pack cap p = a.code ∧ ∀ x, ev p x = f x

theorem literal (p : List ℤ) : Represents (ofList p) (ev p) :=
  ⟨p,le_rfl,le_rfl,rfl,fun _ => rfl⟩

theorem num (c : ℤ) : Represents (ofList [c]) (fun _ => (c:ℝ)) :=
  ⟨[c],le_rfl,le_rfl,rfl,fun _ => by simp [ev]⟩

variable {a b : Packet} {f g : ℝ → ℝ}

theorem Represents.sum (h : a.Represents f) (k : b.Represents g) :
    (a.add b).Represents (fun x => f x + g x) := by
  obtain ⟨p,hp,hu,hc,he⟩ := h
  obtain ⟨q,hq,hv,hd,hf⟩ := k
  have e (r s : List ℤ) : (plus r s).length = max r.length s.length := by
    induction r generalizing s with
    | nil => simp [plus]
    | cons z r ih =>
      cases s with
      | nil => simp [plus]
      | cons y s => simp only [plus,List.length_cons,ih];omega
  refine ⟨plus p q,?_,(subadditive _ _).trans (add_le_add hu hv),?_,?_⟩
  · rw [e];exact max_le_max hp hq
  · rw [pack_plus,hc,hd];rfl
  · intro x;rw [ev_plus,he,hf]

theorem Represents.prod (h : a.Represents f) (k : b.Represents g) :
    (a.mul b).Represents (fun x => f x * g x) := by
  obtain ⟨p,hp,hu,hc,he⟩ := h
  obtain ⟨q,hq,hv,hd,hf⟩ := k
  refine ⟨times p q,(len_times _ _).trans (add_le_add hp hq),
    (submultiplicative _ _).trans (mul_le_mul hu hv (nonneg q) ((nonneg p).trans hu)),?_,?_⟩
  · rw [pack_times,hc,hd];rfl
  · intro x;rw [ev_times,he,hf]

def test (a : Packet) (m : ℕ) (r : ℤ) :=
  decide (a.norm ≤ cap) && lower (unpack a.size a.code) m r

theorem Represents.sound (h : a.Represents f) {m : ℕ} {r : ℤ} (k : a.test m r = true)
    {x : ℝ} (hx : x ∈ J) : |f x| ≤ (r:ℝ)*x^m := by
  obtain ⟨p,hp,hu,hc,he⟩ := h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at k
  rw [←he,← recovery p (hu.trans k.1) hp,hc]
  exact lower_sound k.2 hx

end Packet

end
end QFT.Corner
end
