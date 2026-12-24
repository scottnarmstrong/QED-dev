/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Cert

/-!
# A value at `1` of a combination of words with the quarter letters: `i1W4`

Generated data (105 rows), checked by the kernel with `QED.Polylog.HPL4.Cert4.check`.
-/

@[expose] public section

open QED.Polylog.HPL

namespace QED.Polylog.HPL4

/-- The combination of words. -/
def i1W4 : List (ℤ × List Letter4) := [
  (78, [.zero, .zero, .zero, .one]), (-144, [.zero, .zero, .zero, .qb]),
  (-78, [.zero, .zero, .zero, .negOne]), (1, [.zero, .zero, .one, .one]),
  (-44, [.zero, .zero, .one, .negOne]), (-44, [.zero, .zero, .negOne, .one]),
  (63, [.zero, .zero, .negOne, .negOne]), (24, [.zero, .one, .zero, .one]),
  (-32, [.zero, .one, .zero, .negOne]), (52, [.zero, .one, .one, .one]),
  (-32, [.zero, .one, .one, .negOne]), (-30, [.zero, .one, .negOne, .one]),
  (16, [.zero, .one, .negOne, .negOne]), (-24, [.zero, .qb, .zero, .one]),
  (24, [.zero, .qb, .zero, .negOne]), (-8, [.zero, .qb, .one, .one]),
  (8, [.zero, .qb, .one, .negOne]), (8, [.zero, .qb, .negOne, .one]),
  (8, [.zero, .qb, .negOne, .negOne]), (-59, [.zero, .negOne, .zero, .one]),
  (55, [.zero, .negOne, .zero, .negOne]), (-24, [.zero, .negOne, .one, .one]),
  (12, [.zero, .negOne, .one, .negOne]), (16, [.zero, .negOne, .qb, .one]),
  (4, [.zero, .negOne, .negOne, .one]), (-16, [.zero, .negOne, .negOne, .qb]),
  (-4, [.zero, .negOne, .negOne, .negOne]), (-80, [.qb, .zero, .zero, .one]),
  (80, [.qb, .zero, .zero, .negOne]), (-8, [.qb, .zero, .one, .one]),
  (24, [.qb, .zero, .one, .negOne]), (24, [.qb, .zero, .negOne, .one]),
  (-8, [.qb, .zero, .negOne, .negOne]), (8, [.qb, .one, .zero, .one]),
  (8, [.qb, .one, .zero, .negOne]), (8, [.qb, .negOne, .zero, .one]),
  (8, [.qb, .negOne, .zero, .negOne]), (-27, [.negOne, .zero, .zero, .one]),
  (31, [.negOne, .zero, .zero, .negOne]), (28, [.negOne, .zero, .one, .one]),
  (-18, [.negOne, .zero, .one, .negOne]), (16, [.negOne, .zero, .qb, .one]),
  (-28, [.negOne, .zero, .negOne, .one]), (-16, [.negOne, .zero, .negOne, .qb]),
  (10, [.negOne, .zero, .negOne, .negOne]), (-2, [.negOne, .one, .zero, .one]),
  (-2, [.negOne, .one, .zero, .negOne]), (4, [.negOne, .negOne, .zero, .one]),
  (-16, [.negOne, .negOne, .zero, .qb]), (-6, [.negOne, .negOne, .zero, .negOne])]

/-- Rows of the certificate, part 0. -/
def i1W4Rows0 : List Entry4 := [
  ⟨-141, .sq [.zero, .zero, .zero, .negOne], []⟩,
  ⟨-144, .mob [.negOne, .negOne, .negOne, .qb], []⟩,
  ⟨-384, .mob [.negOne, .negOne, .qb, .negOne], []⟩,
  ⟨-77, .sq [.zero, .zero, .one, .negOne], []⟩,
  ⟨-83, .sq [.zero, .zero, .negOne, .one], []⟩,
  ⟨-53, .sq [.zero, .one, .zero, .negOne], []⟩,
  ⟨-78, .sq [.zero, .negOne, .zero, .one], []⟩,
  ⟨-137, .sq [.negOne, .zero, .zero, .one], []⟩,
  ⟨-8, .mob [.zero, .negOne, .negOne, .qb], []⟩,
  ⟨-144, .mob [.zero, .negOne, .qb, .negOne], []⟩,
  ⟨-400, .mob [.zero, .qb, .negOne, .negOne], []⟩,
  ⟨-288, .mob [.negOne, .zero, .negOne, .qb], []⟩,
  ⟨-480, .mob [.negOne, .zero, .qb, .negOne], []⟩,
  ⟨-528, .mob [.negOne, .one, .qb, .negOne], []⟩,
  ⟨-192, .mob [.negOne, .negOne, .zero, .qb], []⟩,
  ⟨-184, .sq [.negOne], [.zero, .zero, .one]⟩,
  ⟨76, .sq [.negOne], [.zero, .one, .one]⟩,
  ⟨212, .sq [.negOne], [.zero, .one, .negOne]⟩,
  ⟨460, .sq [.negOne], [.zero, .negOne, .one]⟩,
  ⟨180, .sq [.negOne], [.zero, .negOne, .negOne]⟩,
  ⟨216, .sq [.negOne], [.negOne, .zero, .one]⟩,
  ⟨-24, .sq [.negOne], [.negOne, .zero, .negOne]⟩,
  ⟨-20, .sq [.zero, .one, .one, .negOne], []⟩,
  ⟨16, .sq [.zero, .one, .negOne, .one], []⟩,
  ⟨52, .sq [.zero, .negOne, .one, .one], []⟩,
  ⟨36, .sq [.negOne, .one, .zero, .one], []⟩,
  ⟨110, .sq [.zero, .negOne], [.zero, .one]⟩,
  ⟨-12, .sq [.zero, .zero, .negOne], [.negOne]⟩,
  ⟨712, .mob [.zero, .zero, .negOne, .qb], []⟩,
  ⟨1016, .mob [.zero, .zero, .qb, .negOne], []⟩,
  ⟨408, .mob [.zero, .one, .negOne, .qb], []⟩,
  ⟨432, .mob [.zero, .one, .qb, .negOne], []⟩,
  ⟨376, .mob [.zero, .negOne, .zero, .qb], []⟩,
  ⟨568, .mob [.zero, .negOne, .one, .qb], []⟩,
  ⟨408, .mob [.zero, .qb, .zero, .negOne], []⟩,
  ⟨-160, .mob [.zero, .qb, .one, .negOne], []⟩,
  ⟨-96, .mob [.negOne, .zero, .zero, .qb], []⟩,
  ⟨-336, .mob [.negOne, .one, .zero, .qb], []⟩,
  ⟨-84, .sq [.zero, .negOne], [.negOne, .one]⟩,
  ⟨-112, .sq [.zero, .negOne], [.negOne, .negOne]⟩,
  ⟨-24, .sq [.zero, .one, .negOne], [.negOne]⟩,
  ⟨24, .sq [.negOne, .one, .one, .one], []⟩,
  ⟨48, .mob [.zero, .zero, .zero, .qb], []⟩,
  ⟨88, .mob [.zero, .zero, .one, .qb], []⟩,
  ⟨296, .mob [.zero, .zero, .qb, .one], []⟩,
  ⟨64, .mob [.zero, .one, .zero, .qb], []⟩,
  ⟨72, .mob [.zero, .one, .one, .qb], []⟩,
  ⟨132, .sq [.negOne, .one], [.negOne, .one]⟩,
  ⟨84, .sq [.negOne, .one], [.negOne, .negOne]⟩,
  ⟨6, .sq [.zero, .zero, .negOne, .negOne], []⟩,
  ⟨288, .mob [.negOne, .negOne, .qa, .qa], []⟩,
  ⟨288, .mob [.negOne, .qa, .negOne, .qa], []⟩,
  ⟨48, .sq [.zero, .one, .negOne, .negOne], []⟩,
  ⟨48, .sq [.zero, .negOne, .one, .negOne], []⟩,
  ⟨60, .sq [.zero, .negOne, .negOne, .one], []⟩,
  ⟨48, .sq [.negOne, .zero, .one, .negOne], []⟩,
  ⟨48, .sq [.negOne, .zero, .negOne, .one], []⟩,
  ⟨12, .sq [.negOne, .one, .zero, .negOne], []⟩,
  ⟨24, .sq [.negOne, .negOne, .zero, .one], []⟩,
  ⟨-336, .mob [.zero, .negOne, .qa, .qa], []⟩,
  ⟨-288, .mob [.zero, .qa, .negOne, .qa], []⟩,
  ⟨288, .mob [.zero, .qa, .qa, .one], []⟩,
  ⟨288, .mob [.negOne, .one, .qa, .qa], []⟩,
  ⟨288, .mob [.negOne, .qa, .one, .qa], []⟩,
  ⟨288, .mob [.qa, .zero, .one, .qa], []⟩,
  ⟨192, .mob [.negOne, .negOne, .qb, .qb], []⟩,
  ⟨-24, .sq [.negOne, .negOne, .one, .one], []⟩,
  ⟨20, .st [(2, .oddM)] [(2, .oddM)], []⟩,
  ⟨36, .sq [.zero, .negOne, .negOne], [.negOne]⟩,
  ⟨24, .sq [.negOne, .zero, .negOne], [.negOne]⟩,
  ⟨-48, .mob [.zero, .one, .qa, .qa], []⟩,
  ⟨48, .sq [.negOne], [.negOne, .negOne, .qb]⟩,
  ⟨-24, .sq [.negOne], [.negOne, .qb, .negOne]⟩,
  ⟨24, .st [(1, .evenM)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨192, .sq [.negOne], [.zero, .negOne, .qb]⟩,
  ⟨192, .sq [.negOne], [.zero, .qb, .negOne]⟩,
  ⟨-24, .sq [.negOne], [.negOne, .qb, .one]⟩,
  ⟨96, .sq [.negOne], [.qb, .zero, .negOne]⟩,
  ⟨-24, .sq [.negOne], [.qb, .one, .negOne]⟩,
  ⟨-24, .sq [.negOne], [.qb, .negOne, .one]⟩,
  ⟨-96, .mob [.zero, .negOne, .qb, .qb], []⟩,
  ⟨96, .mob [.zero, .qb, .negOne, .qb], []⟩,
  ⟨96, .mob [.zero, .qb, .qb, .negOne], []⟩,
  ⟨-96, .mob [.negOne, .zero, .qb, .qb], []⟩,
  ⟨88, .st [(1, .evenM)] [(3, .oddP)], []⟩,
  ⟨-40, .st [(1, .oddM)] [(3, .oddM)], []⟩,
  ⟨36, .st [(2, .evenM)] [(2, .oddP)], []⟩,
  ⟨12, .sq [.negOne, .one, .negOne], [.negOne]⟩,
  ⟨-18, .st [(1, .oddM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨-48, .st [(1, .evenM), (1, .evenM)] [(2, .oddP)], []⟩,
  ⟨-24, .st [(1, .oddM), (1, .oddM)] [(2, .evenP)], []⟩,
  ⟨24, .st [(1, .evenM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-48, .sq [.zero, .negOne], [.negOne, .qb]⟩,
  ⟨-12, .st [(1, .oddM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨-18, .st [(1, .oddM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨-6, .st [(1, .evenM), (1, .oddM)] [(2, .oddM)], []⟩,
  ⟨-12, .st [(1, .oddM)] [(2, .oddM), (1, .evenM)], []⟩,
  ⟨48, .st [(1, .evenM)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨30, .st [(1, .oddM)] [(2, .evenP), (1, .oddM)], []⟩,
  ⟨36, .st [(1, .oddM), (1, .oddM)] [(2, .evenM)], []⟩,
  ⟨96, .mob [.zero, .zero, .qb, .qb], []⟩,
  ⟨-12, .st [(1, .oddM)] [(2, .oddP), (1, .oddM)], []⟩,
  ⟨-36, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .one]⟩,
  ⟨-36, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .negOne]⟩,
  ⟨-12, .st [(1, .oddM)] [(1, .oddM)], [.zero, .one]⟩]

/-- The certificate. -/
def i1W4Cert : Cert4 where
  scale := 16
  rows := i1W4Rows0
  rest := [
  (1288, [.zero, .zero, .zero, .one]),
  (-1349, [.zero, .zero, .zero, .negOne]),
  (112, [.zero, .zero, .one, .one]),
  (-697, [.zero, .zero, .one, .negOne]),
  (-703, [.zero, .zero, .negOne, .one]),
  (990, [.zero, .zero, .negOne, .negOne]),
  (300, [.zero, .one, .zero, .one]),
  (-371, [.zero, .one, .zero, .negOne]),
  (832, [.zero, .one, .one, .one]),
  (-456, [.zero, .one, .one, .negOne]),
  (-316, [.zero, .one, .negOne, .one]),
  (752, [.zero, .one, .negOne, .negOne]),
  (-1252, [.zero, .negOne, .zero, .one]),
  (880, [.zero, .negOne, .zero, .negOne]),
  (-408, [.zero, .negOne, .one, .one]),
  (652, [.zero, .negOne, .one, .negOne]),
  (796, [.zero, .negOne, .negOne, .one]),
  (168, [.zero, .negOne, .negOne, .negOne]),
  (-825, [.negOne, .zero, .zero, .one]),
  (412, [.negOne, .zero, .zero, .negOne]),
  (580, [.negOne, .zero, .one, .one]),
  (136, [.negOne, .zero, .one, .negOne]),
  (-88, [.negOne, .zero, .negOne, .one]),
  (-128, [.negOne, .zero, .negOne, .negOne]),
  (12, [.negOne, .one, .zero, .one]),
  (240, [.negOne, .one, .zero, .negOne]),
  (-24, [.negOne, .one, .one, .one]),
  (48, [.negOne, .one, .one, .negOne]),
  (-504, [.negOne, .one, .negOne, .one]),
  (-708, [.negOne, .one, .negOne, .negOne]),
  (-240, [.negOne, .negOne, .zero, .one]),
  (-104, [.negOne, .negOne, .zero, .negOne]),
  (-984, [.negOne, .negOne, .one, .one]),
  (-336, [.negOne, .negOne, .one, .negOne]),
  (-324, [.negOne, .negOne, .negOne, .one]),
  (48, [.negOne, .negOne, .negOne, .negOne])]

/-- The value of `i1W4`, in the constants of `QED.Polylog.HPL.hplCertMono`. -/
theorem i1W4_eval : combEval (fun w => hpl4 w 1) i1W4 =
    HplCertK.val [(9, ⟨85, 287⟩), (10, ⟨-5, 3⟩), (11, ⟨4, 0⟩), (12, ⟨1, 1⟩),
      (16, ⟨1, 5⟩)] :=
  Cert4.eval_eq i1W4Cert (by decide +kernel)

end QED.Polylog.HPL4
