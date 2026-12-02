/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelFast
public import QED.ThreeLoopD.SetDTraceCov213Gram2

/-!
# Laurent label expansions for ordering 213, insertion slot 2

The collapsed Gram terms and their coefficient blocks are certified by
kernel computation. Each block contains at most twelve Gram terms.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- Sorted, combined Gram terms for slot 2. -/
@[expose] def sdTraceGram213Collapsed2 : LinComb := [
  ([Int.ofNat 0, Int.ofNat 14], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 48, Int.ofNat 60], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 49, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 15], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38], [Int.negSucc 767]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38, Int.ofNat 49], [Int.negSucc 767]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37], [Int.ofNat 768]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 25], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 48, Int.ofNat 60], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 49, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 26], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38], [Int.ofNat 768]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27], [Int.negSucc 127]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37], [Int.negSucc 767]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37, Int.ofNat 49], [Int.negSucc 767]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 3], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 4], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 37], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38], [Int.ofNat 1536]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38, Int.ofNat 49], [Int.ofNat 1024]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 5], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 37], [Int.negSucc 1535]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 25], [Int.ofNat 768]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 48, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 49, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 27], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 3], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 4], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 38], [Int.negSucc 1535]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 5], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37], [Int.ofNat 1536]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37, Int.ofNat 49], [Int.ofNat 1024]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 38], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 14], [Int.ofNat 768]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 48, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 49, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 15], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 16], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 3], [Int.negSucc 767]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 15], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16], [Int.negSucc 1535]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16, Int.ofNat 49], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 26], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 26, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27, Int.ofNat 49], [Int.ofNat 1024]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15, Int.ofNat 49], [Int.ofNat 1024]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 16], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 16, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26], [Int.negSucc 1535]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26, Int.ofNat 49], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 27], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 13], [Int.negSucc 767]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 48, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 49, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 48, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 49, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 3, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 4, Int.ofNat 14], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 4, Int.ofNat 16], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 4, Int.ofNat 25, Int.ofNat 60], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 4, Int.ofNat 27], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 4, Int.ofNat 27, Int.ofNat 38], [Int.negSucc 1023]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 14, Int.ofNat 49], [Int.negSucc 1023]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 15], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 16], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 25, Int.ofNat 49], [Int.negSucc 1023]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 27], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 37], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 15, Int.ofNat 25], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 4, Int.ofNat 37], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 38, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 5, Int.ofNat 14, Int.ofNat 48], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 5, Int.ofNat 15], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 5, Int.ofNat 15, Int.ofNat 37], [Int.negSucc 1023]),
  ([Int.ofNat 5, Int.ofNat 5, Int.ofNat 25], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 5, Int.ofNat 26], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 38], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 27], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 16, Int.ofNat 25], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 512]),
  ([Int.ofNat 5, Int.ofNat 37, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 5, Int.ofNat 38], [Int.negSucc 511]),
  ([Int.ofNat 14], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 48, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 14, Int.ofNat 49, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 14, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 15], [Int.ofNat 384]),
  ([Int.ofNat 15, Int.ofNat 37], [Int.ofNat 768]),
  ([Int.ofNat 15, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 15, Int.ofNat 38], [Int.ofNat 768]),
  ([Int.ofNat 15, Int.ofNat 38, Int.ofNat 49], [Int.ofNat 768]),
  ([Int.ofNat 15, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 15, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 16], [Int.ofNat 384]),
  ([Int.ofNat 16, Int.ofNat 37], [Int.negSucc 767]),
  ([Int.ofNat 16, Int.ofNat 37, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 16, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 16, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 16, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 16, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 25], [Int.ofNat 384]),
  ([Int.ofNat 25, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 25, Int.ofNat 48, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 25, Int.ofNat 49, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 26], [Int.ofNat 384]),
  ([Int.ofNat 26, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 26, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 26, Int.ofNat 38], [Int.negSucc 767]),
  ([Int.ofNat 26, Int.ofNat 38, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 26, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 26, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 27], [Int.ofNat 384]),
  ([Int.ofNat 27, Int.ofNat 37], [Int.ofNat 768]),
  ([Int.ofNat 27, Int.ofNat 37, Int.ofNat 49], [Int.ofNat 768]),
  ([Int.ofNat 27, Int.ofNat 38], [Int.ofNat 768]),
  ([Int.ofNat 27, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 27, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 27, Int.ofNat 49], [Int.ofNat 256])
]

/-- The blockwise contractions merge to the stated Gram terms. -/
theorem sdTraceGram213Collapsed_eq_2 :
    LinComb.sumTree 14 sdTraceGram213Data2 = sdTraceGram213Collapsed2 := by
  decide +kernel

/-- Packed input labels for slot 2, before dividing by 16. -/
@[expose] def sdTraceLabel213Packed2 : List (List (ℕ × ℤ)) := [
  [(18896737588, Int.negSucc 511), (18879960388, Int.ofNat 1024), (18628302148, Int.ofNat 1024),
    (18896737604, Int.negSucc 2047), (18628298068, Int.negSucc 1023), (18896733524, Int.ofNat
    2048), (18863183188, Int.negSucc 511), (18611524948, Int.negSucc 1023), (18879960404,
    Int.ofNat 1024), (18359866708, Int.negSucc 511), (14333334868, Int.ofNat 1024),
    (18628302164, Int.ofNat 3072), (14601770324, Int.negSucc 2047), (18896737620, Int.negSucc
    4095), (18879960373, Int.ofNat 512), (14601770293, Int.negSucc 511), (18896737589,
    Int.negSucc 1023), (18896733253, Int.negSucc 1535), (18879960133, Int.negSucc 1535),
    (14601770053, Int.ofNat 1536), (18896737349, Int.ofNat 3072), (18895684933, Int.ofNat 1536),
    (18628298053, Int.ofNat 1536), (18896733509, Int.negSucc 2047), (18878911813, Int.ofNat
    1536), (14600721733, Int.negSucc 1535), (18895689029, Int.negSucc 3071), (18863183173,
    Int.negSucc 1023), (18611524933, Int.ofNat 512), (14584993093, Int.ofNat 1024),
    (18879960389, Int.ofNat 2048), (14333334853, Int.negSucc 511), (18628302149, Int.negSucc
    1023), (18896737605, Int.ofNat 1024), (18879956053, Int.ofNat 1536), (18628297813, Int.ofNat
    1536), (18863182933, Int.ofNat 1536), (18611524693, Int.ofNat 1536), (14584992853,
    Int.negSucc 1535), (18879960149, Int.negSucc 3071), (14333334613, Int.negSucc 1535),
    (18628301909, Int.negSucc 3071), (18878907733, Int.negSucc 1535), (18627249493, Int.negSucc
    511), (18895684949, Int.negSucc 2047), (18611520853, Int.negSucc 511), (18359862613,
    Int.negSucc 1535), (18628298069, Int.ofNat 1024), (18896733525, Int.ofNat 4096),
    (18896672085, Int.negSucc 1023), (18862134613, Int.negSucc 1535), (18610476373, Int.negSucc
    511), (14583944533, Int.ofNat 1536), (18878911829, Int.ofNat 1024), (14332286293, Int.ofNat
    512), (18627253589, Int.ofNat 1024), (14600721749, Int.ofNat 2048), (18895689045, Int.ofNat
    4096), (18846405973, Int.ofNat 512), (18594747733, Int.negSucc 511), (14568215893,
    Int.negSucc 511), (18343089493, Int.negSucc 1023), (14316557653, Int.ofNat 512),
    (18611524949, Int.ofNat 1024), (14584993109, Int.negSucc 1023), (18879960405, Int.ofNat
    1024), (14064899413, Int.ofNat 1024), (18359866709, Int.ofNat 2048), (14601770325,
    Int.negSucc 3071), (18896737621, Int.negSucc 6143)],
  [(18896737588, Int.negSucc 511), (18896672068, Int.ofNat 512), (18879960388, Int.ofNat 1024),
    (18628302148, Int.ofNat 512), (14601770308, Int.negSucc 511), (18896737604, Int.ofNat 2048),
    (18896733524, Int.negSucc 1023), (18879894868, Int.negSucc 511), (18628236628, Int.negSucc
    511), (18896672084, Int.negSucc 2047), (18863183188, Int.negSucc 511), (18611524948,
    Int.negSucc 511), (14584993108, Int.ofNat 512), (18879960404, Int.negSucc 1023),
    (14333334868, Int.ofNat 512), (14601770324, Int.ofNat 3072), (18896737620, Int.ofNat 6144),
    (18896737333, Int.negSucc 511), (18895689013, Int.ofNat 512), (18879960373, Int.ofNat 512),
    (18628302133, Int.ofNat 512), (14601770293, Int.negSucc 511), (18896737589, Int.negSucc
    3071), (18879960133, Int.ofNat 2048), (18628301893, Int.ofNat 1024), (18896737349,
    Int.negSucc 2047), (18895623493, Int.negSucc 511), (18879894853, Int.negSucc 511),
    (18896672069, Int.ofNat 2048), (18878911813, Int.negSucc 2047), (18627253573, Int.negSucc
    511), (14600721733, Int.ofNat 512), (18895689029, Int.negSucc 2047), (18863183173,
    Int.negSucc 1023), (18611524933, Int.negSucc 2559), (14584993093, Int.ofNat 1536),
    (18879960389, Int.ofNat 5120), (18359866693, Int.negSucc 1023), (14333334853, Int.ofNat
    1024), (18628302149, Int.ofNat 6144), (14601770309, Int.negSucc 4095), (18896737605,
    Int.negSucc 2047), (18879894613, Int.negSucc 1023), (18863182933, Int.negSucc 1535),
    (14584992853, Int.ofNat 1024), (18879960149, Int.ofNat 3072), (18359866453, Int.negSucc
    511), (18628301909, Int.negSucc 1023), (18895684949, Int.ofNat 1024), (18879956309,
    Int.ofNat 1024), (18896733525, Int.negSucc 3071), (18878846293, Int.ofNat 1536),
    (18627188053, Int.ofNat 512), (18895623509, Int.ofNat 2048), (18863117653, Int.ofNat 512),
    (18611459413, Int.ofNat 1536), (18879894869, Int.negSucc 1023), (18628236629, Int.negSucc
    2047), (18896672085, Int.negSucc 3071), (18862134613, Int.ofNat 1536), (18610476373,
    Int.ofNat 512), (14583944533, Int.negSucc 1535), (18878911829, Int.negSucc 1023),
    (14332286293, Int.negSucc 511), (14600721749, Int.negSucc 3071), (18895689045, Int.negSucc
    6143), (18846405973, Int.ofNat 512), (18594747733, Int.ofNat 2048), (14568215893,
    Int.negSucc 1023), (18863183189, Int.negSucc 3071), (14316557653, Int.negSucc 1535),
    (18611524949, Int.negSucc 5119), (14584993109, Int.ofNat 1024), (18879960405, Int.negSucc
    1023), (18091431253, Int.ofNat 512), (14064899413, Int.negSucc 511), (14333334869, Int.ofNat
    1024), (18628302165, Int.negSucc 1023), (14601770325, Int.ofNat 6144), (18896737621,
    Int.ofNat 12288)],
  [(18896672068, Int.negSucc 1535), (18628302148, Int.negSucc 511), (14601770308, Int.ofNat 1536),
    (18896737604, Int.ofNat 2048), (18628298068, Int.negSucc 1023), (18896733524, Int.ofNat
    1024), (18879894868, Int.ofNat 1536), (18628236628, Int.ofNat 1536), (18611524948, Int.ofNat
    1536), (14584993108, Int.negSucc 1535), (18879960404, Int.negSucc 3071), (18359866708,
    Int.ofNat 512), (14333334868, Int.negSucc 511), (14601770324, Int.negSucc 1023),
    (18896737620, Int.negSucc 2047), (18896737333, Int.negSucc 511), (18895689013, Int.ofNat
    512), (18628302133, Int.ofNat 512), (18896737589, Int.negSucc 2047), (18896733253, Int.ofNat
    512), (18879960133, Int.ofNat 512), (18628301893, Int.ofNat 1024), (14601770053, Int.negSucc
    511), (18896737349, Int.ofNat 1024), (18895684933, Int.negSucc 511), (18628298053,
    Int.negSucc 511), (18896733509, Int.ofNat 2048), (18895623493, Int.ofNat 1536),
    (18879894853, Int.ofNat 1536), (18896672069, Int.negSucc 2047), (18878911813, Int.negSucc
    511), (18627253573, Int.negSucc 511), (14600721733, Int.negSucc 1023), (18895689029,
    Int.negSucc 3071), (14584993093, Int.negSucc 1535), (18359866693, Int.negSucc 1023),
    (14333334853, Int.ofNat 512), (18628302149, Int.ofNat 2048), (18896737605, Int.ofNat 1024),
    (18879956053, Int.negSucc 511), (18628297813, Int.negSucc 511), (18896733269, Int.negSucc
    2047), (18879894613, Int.negSucc 1023), (18896671829, Int.ofNat 2048), (18611524693,
    Int.negSucc 1535), (14584992853, Int.ofNat 1536), (18879960149, Int.ofNat 3072),
    (18359866453, Int.negSucc 511), (14333334613, Int.ofNat 512), (18628301909, Int.ofNat 1024),
    (18878907733, Int.ofNat 512), (18627249493, Int.ofNat 1536), (18895684949, Int.ofNat 1024),
    (18611520853, Int.ofNat 1536), (18879956309, Int.negSucc 3071), (18359862613, Int.ofNat
    512), (18628298069, Int.negSucc 1023), (18896733525, Int.negSucc 1023), (18878846293,
    Int.negSucc 511), (18627188053, Int.negSucc 1535), (18895623509, Int.negSucc 2047),
    (18863117653, Int.negSucc 1535), (18611459413, Int.negSucc 511), (18879894869, Int.ofNat
    1024), (18896672085, Int.ofNat 4096), (18627253589, Int.negSucc 1023), (14600721749,
    Int.ofNat 1024), (18895689045, Int.ofNat 2048), (18594747733, Int.negSucc 1535),
    (14568215893, Int.ofNat 1536), (18863183189, Int.ofNat 3072), (18343089493, Int.ofNat 1024),
    (14316557653, Int.negSucc 1023), (18611524949, Int.negSucc 4095), (14584993109, Int.ofNat
    2048), (18879960405, Int.ofNat 4096), (18091431253, Int.ofNat 512), (14064899413,
    Int.negSucc 511), (18359866709, Int.negSucc 2047), (14333334869, Int.ofNat 1024),
    (18628302165, Int.ofNat 5120), (14601770325, Int.negSucc 3071), (18896737621, Int.negSucc
    6143)],
  [(18896737618, Int.ofNat 1024), (18896737347, Int.negSucc 1023), (18895689027, Int.ofNat 1024),
    (18628302147, Int.ofNat 1024), (18896737603, Int.negSucc 1023), (18879960147, Int.ofNat
    1024), (18628301907, Int.ofNat 1024), (18896737363, Int.negSucc 2047), (18896733523,
    Int.negSucc 2047), (18896672083, Int.ofNat 3072), (18878911827, Int.negSucc 1023),
    (18627253587, Int.negSucc 1023), (18611524947, Int.negSucc 1023), (18359866707, Int.negSucc
    1023), (14601770323, Int.negSucc 2047), (18896737619, Int.ofNat 2048), (18896733252,
    Int.ofNat 2048), (18895688772, Int.ofNat 1024), (14601770052, Int.negSucc 1023),
    (18896737348, Int.negSucc 3071), (18895684932, Int.negSucc 2047), (18628298052, Int.negSucc
    2047), (18896733508, Int.ofNat 2048), (18896672068, Int.negSucc 1023), (18894640452,
    Int.negSucc 1023), (18627253572, Int.negSucc 1023), (14600721732, Int.ofNat 1024),
    (18895689028, Int.ofNat 4096), (14333334852, Int.ofNat 1024), (18628302148, Int.ofNat 4096),
    (18896737604, Int.negSucc 2047), (18879959892, Int.negSucc 1023), (18896737108, Int.ofNat
    1024), (18879956052, Int.negSucc 2047), (18628297812, Int.negSucc 2047), (18896733268,
    Int.ofNat 1024), (18879894612, Int.ofNat 1024), (18896671828, Int.negSucc 1023),
    (18878911572, Int.ofNat 1024), (18627253332, Int.negSucc 1023), (18611524692, Int.ofNat
    1024), (18879960148, Int.ofNat 2048), (14333334612, Int.ofNat 1024), (18628301908, Int.ofNat
    2048), (14601770068, Int.ofNat 2048), (18896737364, Int.negSucc 7167), (18896729428,
    Int.ofNat 1024), (18896667988, Int.negSucc 3071), (18878907732, Int.ofNat 2048),
    (18627249492, Int.ofNat 2048), (18895684948, Int.ofNat 2048), (18611520852, Int.ofNat 2048),
    (18359862612, Int.ofNat 2048), (14601766228, Int.ofNat 2048), (18896733524, Int.negSucc
    6143), (18878846292, Int.negSucc 1023), (18895623508, Int.negSucc 2047), (18611459412,
    Int.negSucc 1023), (18628236628, Int.ofNat 2048), (18896672084, Int.ofNat 10240),
    (18626205012, Int.ofNat 1024), (18878911828, Int.negSucc 4095), (18358818132, Int.ofNat
    1024), (14332286292, Int.negSucc 1023), (18627253588, Int.negSucc 2047), (18611524948,
    Int.negSucc 2047), (14584993108, Int.ofNat 2048), (18879960404, Int.ofNat 4096),
    (14064899412, Int.negSucc 1023), (18359866708, Int.negSucc 4095), (14333334868, Int.negSucc
    2047), (18628302164, Int.negSucc 1023), (14601770324, Int.negSucc 7167), (18896737620,
    Int.negSucc 6143), (18896729157, Int.negSucc 1023), (18895684677, Int.negSucc 1023),
    (14601765957, Int.ofNat 1024), (18896733253, Int.ofNat 3072), (18895688773, Int.ofNat 2048),
    (14601770053, Int.negSucc 2047), (18896737349, Int.negSucc 2047), (18895680837, Int.ofNat
    1024), (18628293957, Int.ofNat 1024), (18896729413, Int.negSucc 1023), (18896667973,
    Int.ofNat 1024), (18894636357, Int.ofNat 1024), (18627249477, Int.ofNat 1024), (14600717637,
    Int.negSucc 1023), (18895684933, Int.negSucc 4095), (14333330757, Int.negSucc 1023),
    (18628298053, Int.negSucc 4095), (18896733509, Int.ofNat 2048), (18896672069, Int.negSucc
    2047), (18894640453, Int.negSucc 2047), (18627253573, Int.negSucc 2047), (14600721733,
    Int.ofNat 2048), (18895689029, Int.ofNat 4096), (14333334853, Int.ofNat 2048), (18628302149,
    Int.ofNat 4096), (18879955797, Int.ofNat 1024), (18896733013, Int.negSucc 1023),
    (18879959893, Int.negSucc 2047), (18896737109, Int.ofNat 2048), (18879951957, Int.ofNat
    1024), (18628293717, Int.ofNat 1024), (18896729173, Int.ofNat 1024), (18879890517,
    Int.negSucc 1023), (18896667733, Int.ofNat 1024), (18878907477, Int.negSucc 1023),
    (18627249237, Int.ofNat 1024), (18611520597, Int.negSucc 1023), (18879956053, Int.negSucc
    2047), (14333330517, Int.negSucc 1023), (18628297813, Int.negSucc 2047), (14601765973,
    Int.negSucc 2047), (18896733269, Int.ofNat 1024), (18879894613, Int.ofNat 2048),
    (18896671829, Int.negSucc 2047), (18878911573, Int.ofNat 2048), (18627253333, Int.negSucc
    2047), (18611524693, Int.ofNat 2048), (14333334613, Int.ofNat 2048), (14601770069, Int.ofNat
    4096), (18896737365, Int.negSucc 6143), (18878903637, Int.negSucc 1023), (18627245397,
    Int.negSucc 1023), (18895680853, Int.negSucc 2047), (18611516757, Int.negSucc 1023),
    (18359858517, Int.negSucc 1023), (18896729429, Int.ofNat 4096), (18878842197, Int.ofNat
    1024), (18895619413, Int.ofNat 2048), (18611455317, Int.ofNat 1024), (18628232533,
    Int.negSucc 2047), (18896667989, Int.negSucc 4095), (18626200917, Int.negSucc 1023),
    (18878907733, Int.ofNat 4096), (18358814037, Int.negSucc 1023), (14332282197, Int.ofNat
    1024), (18627249493, Int.ofNat 2048), (18895684949, Int.ofNat 4096), (18611520853, Int.ofNat
    2048), (14584989013, Int.negSucc 2047), (18879956309, Int.negSucc 4095), (14064895317,
    Int.ofNat 1024), (18359862613, Int.ofNat 4096), (14333330773, Int.ofNat 2048), (18628298069,
    Int.ofNat 1024), (14601766229, Int.ofNat 3072), (18896733525, Int.negSucc 2047),
    (18878846293, Int.negSucc 2047), (18895623509, Int.negSucc 4095), (18611459413, Int.negSucc
    2047), (18628236629, Int.ofNat 4096), (18896672085, Int.ofNat 8192), (18626205013, Int.ofNat
    2048), (18878911829, Int.negSucc 4095), (18358818133, Int.ofNat 2048), (14332286293,
    Int.negSucc 2047), (14584993109, Int.ofNat 4096), (18879960405, Int.ofNat 8192),
    (14064899413, Int.negSucc 2047), (18359866709, Int.negSucc 4095), (14333334869, Int.negSucc
    4095), (18628302165, Int.negSucc 2047), (14601770325, Int.negSucc 6143), (18896737621,
    Int.negSucc 12287)],
  [(18896672067, Int.ofNat 512), (18628302147, Int.ofNat 512), (14601770307, Int.negSucc 511),
    (18896737603, Int.negSucc 1023), (18879894867, Int.negSucc 511), (18628236627, Int.negSucc
    511), (18611524947, Int.negSucc 511), (14584993107, Int.ofNat 512), (18879960403, Int.ofNat
    1024), (18359866707, Int.negSucc 511), (14333334867, Int.ofNat 512), (18628302163, Int.ofNat
    1024), (18896737332, Int.ofNat 1024), (18895689012, Int.negSucc 511), (18628302132,
    Int.negSucc 1023), (14601770292, Int.ofNat 512), (18896737588, Int.ofNat 1024),
    (18896733252, Int.negSucc 511), (18879960132, Int.negSucc 1535), (18628301892, Int.negSucc
    2047), (14601770052, Int.ofNat 512), (18896737348, Int.ofNat 3072), (18896667972,
    Int.negSucc 511), (18895684932, Int.ofNat 512), (14601766212, Int.ofNat 512), (18896733508,
    Int.ofNat 1024), (18895623492, Int.negSucc 511), (18879894852, Int.negSucc 511),
    (18896672068, Int.ofNat 1024), (18878911812, Int.ofNat 512), (18627253572, Int.ofNat 512),
    (18611524932, Int.ofNat 1024), (14584993092, Int.negSucc 511), (18879960388, Int.negSucc
    1023), (18359866692, Int.ofNat 2048), (14333334852, Int.negSucc 1535), (18628302148,
    Int.negSucc 4095), (14601770308, Int.ofNat 1024), (18896737604, Int.negSucc 2047),
    (18879956052, Int.ofNat 512), (18628297812, Int.ofNat 512), (18863182932, Int.ofNat 512),
    (18611524692, Int.ofNat 512), (14584992852, Int.negSucc 511), (18879960148, Int.negSucc
    3071), (18359866452, Int.ofNat 1024), (14333334612, Int.negSucc 511), (18628301908,
    Int.negSucc 3071), (18896737364, Int.ofNat 3072), (18879890772, Int.ofNat 512),
    (18628232532, Int.ofNat 512), (18878907732, Int.negSucc 511), (18627249492, Int.negSucc
    511), (14584989012, Int.negSucc 511), (18879956308, Int.negSucc 1023), (14333330772,
    Int.negSucc 511), (18628298068, Int.negSucc 1023), (18896733524, Int.ofNat 4096),
    (18878846292, Int.ofNat 512), (18627188052, Int.ofNat 512), (18863117652, Int.ofNat 512),
    (18611459412, Int.ofNat 512), (18879894868, Int.negSucc 1023), (18628236628, Int.negSucc
    1023), (18896672084, Int.negSucc 4095), (18611524948, Int.ofNat 1024), (14584993108,
    Int.negSucc 1023), (18879960404, Int.negSucc 2047), (18091431252, Int.negSucc 1023),
    (14064899412, Int.ofNat 1024), (18359866708, Int.ofNat 3072), (14333334868, Int.negSucc
    1023), (18628302164, Int.negSucc 5119), (14601770324, Int.ofNat 3072), (18896737620,
    Int.ofNat 6144), (18896733237, Int.negSucc 1023), (18896737333, Int.ofNat 2048),
    (18895684917, Int.ofNat 512), (18628298037, Int.ofNat 1024), (14601766197, Int.negSucc 511),
    (18896733493, Int.negSucc 1023), (18895689013, Int.negSucc 1023), (18628302133, Int.negSucc
    2047), (14601770293, Int.ofNat 1024), (18896737589, Int.ofNat 2048), (18896729157, Int.ofNat
    512), (18879956037, Int.ofNat 1536), (18628297797, Int.ofNat 2048), (14601765957,
    Int.negSucc 511), (18896733253, Int.negSucc 4095), (18879960133, Int.negSucc 3071),
    (18628301893, Int.negSucc 4095), (14601770053, Int.ofNat 1024), (18896737349, Int.ofNat
    6144), (18895680837, Int.negSucc 511), (18628293957, Int.negSucc 511), (18895619397,
    Int.ofNat 512), (18879890757, Int.ofNat 512), (18878907717, Int.negSucc 511), (18627249477,
    Int.negSucc 511), (18895684933, Int.ofNat 1024), (18611520837, Int.negSucc 1023),
    (14584988997, Int.ofNat 512), (18879956293, Int.ofNat 1024), (18359862597, Int.negSucc
    2047), (14333330757, Int.ofNat 1536), (18628298053, Int.ofNat 6144), (14601766213,
    Int.negSucc 2047), (18895623493, Int.negSucc 1023), (18879894853, Int.negSucc 1023),
    (18878911813, Int.ofNat 1024), (18627253573, Int.ofNat 1024), (18611524933, Int.ofNat 2048),
    (14584993093, Int.negSucc 1023), (18879960389, Int.negSucc 2047), (18359866693, Int.ofNat
    4096), (14333334853, Int.negSucc 3071), (18628302149, Int.negSucc 10239), (14601770309,
    Int.ofNat 4096), (18879951957, Int.negSucc 511), (18628293717, Int.negSucc 511),
    (18863178837, Int.negSucc 511), (18611520597, Int.negSucc 511), (14584988757, Int.ofNat
    512), (18879956053, Int.ofNat 4096), (18359862357, Int.negSucc 1023), (14333330517,
    Int.ofNat 512), (18628297813, Int.ofNat 4096), (18896733269, Int.negSucc 3071),
    (18863182933, Int.ofNat 1024), (18611524693, Int.ofNat 1024), (14584992853, Int.negSucc
    1023), (18879960149, Int.negSucc 6143), (18359866453, Int.ofNat 2048), (14333334613,
    Int.negSucc 1023), (18628301909, Int.negSucc 6143), (18896737365, Int.ofNat 6144),
    (18878903637, Int.ofNat 512), (18627245397, Int.ofNat 512), (18611516757, Int.ofNat 512),
    (18359858517, Int.ofNat 512), (18896729429, Int.negSucc 4095), (18878842197, Int.negSucc
    511), (18627183957, Int.negSucc 511), (18863113557, Int.negSucc 511), (18611455317,
    Int.negSucc 511), (18896667989, Int.ofNat 4096), (18878907733, Int.negSucc 1023),
    (18627249493, Int.negSucc 1023), (18611520853, Int.negSucc 3071), (14584989013, Int.ofNat
    2048), (18879956309, Int.ofNat 4096), (18091427157, Int.ofNat 1024), (14064895317,
    Int.negSucc 1023), (18359862613, Int.negSucc 5119), (14333330773, Int.ofNat 2048),
    (18628298069, Int.ofNat 7168), (14601766229, Int.negSucc 3071), (18896733525, Int.ofNat
    2048), (18878846293, Int.ofNat 1024), (18627188053, Int.ofNat 1024), (18863117653, Int.ofNat
    1024), (18611459413, Int.ofNat 1024), (18896672085, Int.negSucc 8191), (18611524949,
    Int.ofNat 4096), (14584993109, Int.negSucc 4095), (18879960405, Int.negSucc 8191),
    (18091431253, Int.negSucc 2047), (14064899413, Int.ofNat 2048), (18359866709, Int.ofNat
    8192), (14333334869, Int.negSucc 4095), (18628302165, Int.negSucc 14335), (14601770325,
    Int.ofNat 6144), (18896737621, Int.ofNat 12288)],
  [(18628301907, Int.negSucc 1023), (18896737363, Int.ofNat 1024), (18628236627, Int.ofNat 1024),
    (18896672083, Int.negSucc 1023), (18628302163, Int.negSucc 2047), (18896737619, Int.ofNat
    2048), (18896737092, Int.negSucc 1023), (18896671812, Int.ofNat 2048), (18895688772,
    Int.ofNat 1024), (14601770052, Int.negSucc 1023), (18896737348, Int.negSucc 3071),
    (18896606532, Int.negSucc 1023), (18895623492, Int.negSucc 1023), (14601704772, Int.ofNat
    1024), (18896672068, Int.ofNat 3072), (18895689028, Int.ofNat 2048), (14601770308,
    Int.negSucc 2047), (18896737604, Int.negSucc 2047), (18879959892, Int.ofNat 1024),
    (18628301652, Int.ofNat 1024), (18896737108, Int.negSucc 2047), (18628297812, Int.ofNat
    1024), (18896733268, Int.negSucc 1023), (18879894612, Int.negSucc 2047), (18628236372,
    Int.negSucc 2047), (18896671828, Int.ofNat 1024), (18878911572, Int.negSucc 1023),
    (18627253332, Int.ofNat 1024), (18611524692, Int.ofNat 1024), (14584992852, Int.ofNat 1024),
    (18879960148, Int.ofNat 2048), (18628301908, Int.ofNat 2048), (14601770068, Int.ofNat 2048),
    (18896737364, Int.negSucc 7167), (18628232532, Int.negSucc 1023), (18896667988, Int.ofNat
    1024), (18628298068, Int.ofNat 2048), (18896733524, Int.negSucc 2047), (18879829332,
    Int.ofNat 1024), (18628171092, Int.ofNat 1024), (18896606548, Int.ofNat 1024), (18878846292,
    Int.ofNat 1024), (18627188052, Int.negSucc 1023), (18611459412, Int.negSucc 1023),
    (14584927572, Int.negSucc 1023), (18879894868, Int.negSucc 2047), (18628236628, Int.negSucc
    2047), (14601704788, Int.negSucc 2047), (18896672084, Int.ofNat 1024), (18878911828,
    Int.negSucc 2047), (18627253588, Int.ofNat 2048), (18611524948, Int.ofNat 2048),
    (14584993108, Int.ofNat 2048), (14601770324, Int.ofNat 4096), (18896737620, Int.negSucc
    6143), (18895688517, Int.ofNat 1024), (18879959877, Int.ofNat 1024), (18896737093,
    Int.negSucc 1023), (18896733253, Int.negSucc 1023), (18895623237, Int.negSucc 2047),
    (18879894597, Int.negSucc 2047), (18896671813, Int.ofNat 2048), (18894640197, Int.negSucc
    1023), (18878911557, Int.negSucc 1023), (14600721477, Int.ofNat 1024), (18895688773,
    Int.ofNat 4096), (14584992837, Int.ofNat 1024), (18879960133, Int.ofNat 4096), (18896737349,
    Int.negSucc 2047), (18896667973, Int.ofNat 1024), (18896733509, Int.negSucc 2047),
    (18895557957, Int.ofNat 1024), (18879829317, Int.ofNat 1024), (18896606533, Int.negSucc
    1023), (18894574917, Int.ofNat 1024), (18878846277, Int.ofNat 1024), (14600656197,
    Int.negSucc 1023), (18895623493, Int.negSucc 4095), (14584927557, Int.negSucc 1023),
    (18879894853, Int.negSucc 4095), (18896672069, Int.ofNat 2048), (18894640453, Int.negSucc
    2047), (18878911813, Int.negSucc 2047), (14600721733, Int.ofNat 2048), (18895689029,
    Int.ofNat 4096), (14584993093, Int.ofNat 2048), (18879960389, Int.ofNat 4096), (18896736853,
    Int.ofNat 1024), (18896733013, Int.ofNat 3072), (18896671573, Int.negSucc 2047),
    (18878911317, Int.negSucc 1023), (18627253077, Int.negSucc 1023), (18863182677, Int.negSucc
    1023), (18611524437, Int.negSucc 1023), (14601769813, Int.negSucc 2047), (18896737109,
    Int.ofNat 2048), (18896667733, Int.negSucc 3071), (18627249237, Int.negSucc 1023),
    (18895684693, Int.negSucc 2047), (18611520597, Int.negSucc 1023), (18879956053, Int.ofNat
    2048), (18896733269, Int.ofNat 10240), (18896606293, Int.ofNat 1024), (18878846037,
    Int.ofNat 2048), (18627187797, Int.ofNat 2048), (18895623253, Int.ofNat 2048), (18863117397,
    Int.ofNat 2048), (18611459157, Int.ofNat 2048), (14601704533, Int.ofNat 2048), (18896671829,
    Int.negSucc 6143), (18877862997, Int.ofNat 1024), (18862134357, Int.ofNat 1024),
    (14583944277, Int.negSucc 1023), (18878911573, Int.negSucc 2047), (18627253333, Int.negSucc
    4095), (14568215637, Int.negSucc 1023), (18863182933, Int.negSucc 4095), (18611524693,
    Int.negSucc 2047), (14584992853, Int.negSucc 2047), (18879960149, Int.negSucc 1023),
    (14333334613, Int.ofNat 2048), (18628301909, Int.ofNat 4096), (14601770069, Int.negSucc
    7167), (18896737365, Int.negSucc 6143), (18627183957, Int.ofNat 1024), (18895619413,
    Int.ofNat 2048), (18611455317, Int.ofNat 1024), (18879890773, Int.negSucc 2047),
    (18896667989, Int.negSucc 4095), (18627249493, Int.negSucc 2047), (18895684949, Int.negSucc
    4095), (18611520853, Int.negSucc 2047), (18879956309, Int.ofNat 4096), (18896733525,
    Int.ofNat 8192), (18878780757, Int.negSucc 1023), (18627122517, Int.negSucc 1023),
    (18895557973, Int.negSucc 2047), (18863052117, Int.negSucc 1023), (18611393877, Int.negSucc
    1023), (18896606549, Int.ofNat 4096), (18877797717, Int.negSucc 1023), (18862069077,
    Int.negSucc 1023), (14583878997, Int.ofNat 1024), (18878846293, Int.ofNat 2048),
    (18627188053, Int.ofNat 4096), (18895623509, Int.ofNat 4096), (14568150357, Int.ofNat 1024),
    (18863117653, Int.ofNat 4096), (18611459413, Int.ofNat 2048), (14584927573, Int.ofNat 2048),
    (18879894869, Int.ofNat 1024), (14333269333, Int.negSucc 2047), (18628236629, Int.negSucc
    4095), (14601704789, Int.ofNat 3072), (18896672085, Int.negSucc 2047), (18877863253,
    Int.ofNat 2048), (18862134613, Int.ofNat 2048), (14583944533, Int.negSucc 2047),
    (18627253589, Int.negSucc 4095), (14568215893, Int.negSucc 2047), (18863183189, Int.negSucc
    4095), (14584993109, Int.negSucc 4095), (18879960405, Int.negSucc 2047), (14333334869,
    Int.ofNat 4096), (18628302165, Int.ofNat 8192), (14601770325, Int.negSucc 6143),
    (18896737621, Int.negSucc 12287)],
  [(18896737332, Int.ofNat 1024), (18896672052, Int.negSucc 1023), (18896737588, Int.ofNat 2048),
    (18896671812, Int.negSucc 511), (18879960132, Int.negSucc 2047), (18628301892, Int.negSucc
    1535), (14601770052, Int.ofNat 512), (18896737348, Int.ofNat 3072), (18896606532, Int.ofNat
    512), (18879894852, Int.ofNat 2048), (18628236612, Int.ofNat 1536), (14601704772,
    Int.negSucc 511), (18896672068, Int.negSucc 4095), (18879960388, Int.negSucc 4095),
    (18628302148, Int.negSucc 3071), (14601770308, Int.ofNat 1024), (18896737604, Int.ofNat
    6144), (18879894612, Int.ofNat 512), (18628236372, Int.ofNat 512), (18863182932, Int.ofNat
    1024), (18611524692, Int.ofNat 512), (14584992852, Int.negSucc 511), (18879960148,
    Int.negSucc 3071), (18359866452, Int.ofNat 512), (14333334612, Int.negSucc 511),
    (18628301908, Int.negSucc 3071), (18896737364, Int.ofNat 3072), (18879829332, Int.negSucc
    511), (18628171092, Int.negSucc 511), (18863117652, Int.negSucc 1023), (18611459412,
    Int.negSucc 511), (14584927572, Int.ofNat 512), (18879894868, Int.ofNat 4096), (18359801172,
    Int.negSucc 511), (14333269332, Int.ofNat 512), (18628236628, Int.ofNat 4096), (18896672084,
    Int.negSucc 3071), (18863183188, Int.ofNat 2048), (18611524948, Int.ofNat 1024),
    (14584993108, Int.negSucc 1023), (18879960404, Int.negSucc 6143), (18359866708, Int.ofNat
    1024), (14333334868, Int.negSucc 1023), (18628302164, Int.negSucc 6143), (18896737620,
    Int.ofNat 6144), (18895688757, Int.negSucc 511), (18879960117, Int.negSucc 1023),
    (14601770037, Int.ofNat 512), (18896737333, Int.ofNat 1024), (18895623477, Int.ofNat 512),
    (18879894837, Int.ofNat 1024), (14601704757, Int.negSucc 511), (18896672053, Int.negSucc
    1023), (18895689013, Int.negSucc 1023), (18879960373, Int.negSucc 2047), (14601770293,
    Int.ofNat 1024), (18896737589, Int.ofNat 2048), (18896732997, Int.ofNat 512), (18879959877,
    Int.ofNat 512), (14601769797, Int.negSucc 511), (18896737093, Int.negSucc 1023),
    (18896667717, Int.negSucc 511), (18895684677, Int.negSucc 511), (18628297797, Int.negSucc
    511), (18896733253, Int.ofNat 1024), (18895623237, Int.ofNat 512), (14601704517, Int.ofNat
    512), (18896671813, Int.ofNat 1024), (18878911557, Int.ofNat 512), (18627253317, Int.ofNat
    512), (18863182917, Int.ofNat 2048), (18611524677, Int.ofNat 1024), (14584992837,
    Int.negSucc 1535), (18879960133, Int.negSucc 4095), (14333334597, Int.negSucc 511),
    (18628301893, Int.negSucc 1023), (14601770053, Int.ofNat 1024), (18896737349, Int.negSucc
    2047), (18895619397, Int.ofNat 512), (18628232517, Int.ofNat 512), (18895684933, Int.negSucc
    1023), (18628298053, Int.negSucc 1023), (18895557957, Int.negSucc 511), (18879829317,
    Int.negSucc 511), (18878846277, Int.negSucc 511), (18627188037, Int.negSucc 511),
    (18895623493, Int.ofNat 1024), (18863117637, Int.negSucc 2047), (18611459397, Int.negSucc
    1023), (14584927557, Int.ofNat 1536), (18879894853, Int.ofNat 6144), (14333269317, Int.ofNat
    512), (18628236613, Int.ofNat 1024), (14601704773, Int.negSucc 2047), (18878911813,
    Int.ofNat 1024), (18627253573, Int.ofNat 1024), (18863183173, Int.ofNat 4096), (18611524933,
    Int.ofNat 2048), (14584993093, Int.negSucc 3071), (18879960389, Int.negSucc 10239),
    (14333334853, Int.negSucc 1023), (18628302149, Int.negSucc 2047), (14601770309, Int.ofNat
    4096), (18879955797, Int.negSucc 511), (18628297557, Int.negSucc 511), (18863182677,
    Int.negSucc 511), (18611524437, Int.negSucc 511), (14584992597, Int.ofNat 512),
    (18879959893, Int.ofNat 1024), (14333334357, Int.ofNat 512), (18628301653, Int.ofNat 1024),
    (18879890517, Int.ofNat 512), (18628232277, Int.ofNat 512), (18878907477, Int.ofNat 512),
    (18627249237, Int.ofNat 512), (18611520597, Int.ofNat 512), (18879956053, Int.negSucc 1023),
    (18359862357, Int.ofNat 512), (18628297813, Int.negSucc 1023), (18896733269, Int.negSucc
    4095), (18878846037, Int.negSucc 511), (18627187797, Int.negSucc 511), (14584927317,
    Int.negSucc 511), (18879894613, Int.negSucc 1023), (14333269077, Int.negSucc 511),
    (18628236373, Int.negSucc 1023), (18896671829, Int.ofNat 4096), (18846405717, Int.negSucc
    1023), (14568215637, Int.ofNat 1024), (18863182933, Int.ofNat 3072), (18611524693, Int.ofNat
    1024), (14584992853, Int.negSucc 1023), (18879960149, Int.negSucc 5119), (14333334613,
    Int.negSucc 1023), (18628301909, Int.negSucc 2047), (14601770069, Int.ofNat 3072),
    (18896737365, Int.ofNat 6144), (18878842197, Int.negSucc 511), (18627183957, Int.negSucc
    511), (18611455317, Int.negSucc 511), (18359797077, Int.negSucc 511), (18896667989,
    Int.ofNat 4096), (18878907733, Int.ofNat 1024), (18627249493, Int.ofNat 1024), (18611520853,
    Int.ofNat 1024), (18359862613, Int.ofNat 1024), (18896733525, Int.negSucc 8191),
    (18878780757, Int.ofNat 512), (18627122517, Int.ofNat 512), (18863052117, Int.ofNat 512),
    (18611393877, Int.ofNat 512), (18896606549, Int.negSucc 4095), (18878846293, Int.negSucc
    1023), (18627188053, Int.negSucc 1023), (18846340437, Int.ofNat 1024), (14568150357,
    Int.negSucc 1023), (18863117653, Int.negSucc 5119), (18611459413, Int.negSucc 3071),
    (14584927573, Int.ofNat 2048), (18879894869, Int.ofNat 7168), (14333269333, Int.ofNat 2048),
    (18628236629, Int.ofNat 4096), (14601704789, Int.negSucc 3071), (18896672085, Int.ofNat
    2048), (18846405973, Int.negSucc 2047), (14568215893, Int.ofNat 2048), (18863183189,
    Int.ofNat 8192), (18611524949, Int.ofNat 4096), (14584993109, Int.negSucc 4095),
    (18879960405, Int.negSucc 14335), (14333334869, Int.negSucc 4095), (18628302165, Int.negSucc
    8191), (14601770325, Int.ofNat 6144), (18896737621, Int.ofNat 12288)],
  [(18895689012, Int.negSucc 1023), (14601770292, Int.ofNat 1024), (18896737588, Int.ofNat 2048),
    (18878911812, Int.ofNat 2048), (18627253572, Int.ofNat 1024), (18895689028, Int.ofNat 2048),
    (14584993092, Int.negSucc 2047), (18879960388, Int.negSucc 4095), (14333334852, Int.negSucc
    1023), (18628302148, Int.negSucc 2047), (14601770308, Int.negSucc 2047), (18896737604,
    Int.negSucc 4095), (18627249492, Int.negSucc 1023), (14333330772, Int.ofNat 1024),
    (18628298068, Int.ofNat 2048), (18862134612, Int.negSucc 1023), (14332286292, Int.ofNat
    1024), (18627253588, Int.ofNat 2048), (14568215892, Int.ofNat 1024), (18863183188, Int.ofNat
    2048), (10038367572, Int.negSucc 1023), (14333334868, Int.negSucc 4095), (18628302164,
    Int.negSucc 4095), (18895684917, Int.ofNat 1024), (14601766197, Int.negSucc 1023),
    (18896733493, Int.negSucc 2047), (18894640437, Int.ofNat 1024), (14600721717, Int.negSucc
    2047), (18895689013, Int.negSucc 4095), (10306802997, Int.ofNat 1024), (14601770293,
    Int.ofNat 4096), (18896737589, Int.ofNat 4096), (18895684677, Int.negSucc 1023),
    (14601765957, Int.ofNat 1024), (18896733253, Int.ofNat 2048), (14600721477, Int.ofNat 1024),
    (18895688773, Int.ofNat 3072), (10306802757, Int.negSucc 1023), (14601770053, Int.negSucc
    5119), (18896737349, Int.negSucc 6143), (18895619397, Int.ofNat 1024), (14601700677,
    Int.negSucc 1023), (18896667973, Int.negSucc 2047), (18894636357, Int.ofNat 1024),
    (18878907717, Int.negSucc 2047), (18627249477, Int.negSucc 1023), (14600717637, Int.negSucc
    2047), (18895684933, Int.negSucc 6143), (14584988997, Int.ofNat 2048), (18879956293,
    Int.ofNat 4096), (14333330757, Int.ofNat 1024), (18628298053, Int.ofNat 2048), (10306798917,
    Int.ofNat 1024), (14601766213, Int.ofNat 6144), (18896733509, Int.ofNat 8192), (14600656197,
    Int.negSucc 1023), (18895623493, Int.negSucc 3071), (10306737477, Int.ofNat 1024),
    (14601704773, Int.ofNat 5120), (18896672069, Int.ofNat 6144), (18877863237, Int.negSucc
    2047), (18626204997, Int.negSucc 1023), (14599673157, Int.negSucc 1023), (18894640453,
    Int.negSucc 5119), (14583944517, Int.ofNat 4096), (18878911813, Int.ofNat 8192),
    (14332286277, Int.ofNat 2048), (18627253573, Int.ofNat 4096), (10305754437, Int.ofNat 2048),
    (14600721733, Int.ofNat 14336), (18895689029, Int.ofNat 20480), (10290025797, Int.negSucc
    2047), (14584993093, Int.negSucc 8191), (18879960389, Int.negSucc 8191), (10038367557,
    Int.negSucc 1023), (14333334853, Int.negSucc 4095), (18628302149, Int.negSucc 4095),
    (6011835717, Int.negSucc 1023), (10306803013, Int.negSucc 9215), (14601770309, Int.negSucc
    24575), (18896737605, Int.negSucc 20479), (18878907477, Int.ofNat 1024), (18627249237,
    Int.ofNat 1024), (18895684693, Int.ofNat 1024), (14584988757, Int.negSucc 1023),
    (18879956053, Int.negSucc 2047), (14333330517, Int.negSucc 1023), (18628297813, Int.negSucc
    2047), (14601765973, Int.negSucc 1023), (18896733269, Int.negSucc 2047), (18878846037,
    Int.negSucc 1023), (18895623253, Int.negSucc 1023), (14584927317, Int.ofNat 1024),
    (18879894613, Int.ofNat 2048), (14601704533, Int.ofNat 1024), (18896671829, Int.ofNat 2048),
    (18610476117, Int.ofNat 1024), (14332286037, Int.negSucc 1023), (18627253333, Int.negSucc
    2047), (14316557397, Int.negSucc 1023), (18611524693, Int.negSucc 2047), (10038367317,
    Int.ofNat 1024), (14333334613, Int.ofNat 4096), (18628301909, Int.ofNat 4096), (18627245397,
    Int.ofNat 1024), (14333326677, Int.negSucc 1023), (18628293973, Int.negSucc 2047),
    (18878842197, Int.negSucc 1023), (18627183957, Int.negSucc 1023), (18895619413, Int.negSucc
    1023), (14584923477, Int.ofNat 1024), (18879890773, Int.ofNat 2048), (14333265237, Int.ofNat
    1024), (18628232533, Int.ofNat 2048), (14601700693, Int.ofNat 1024), (18896667989, Int.ofNat
    2048), (18877859157, Int.negSucc 1023), (18894636373, Int.negSucc 1023), (18862130517,
    Int.ofNat 1024), (14583940437, Int.ofNat 2048), (18878907733, Int.ofNat 4096), (14332282197,
    Int.negSucc 1023), (18627249493, Int.negSucc 2047), (14600717653, Int.ofNat 2048),
    (18895684949, Int.ofNat 4096), (14568211797, Int.negSucc 1023), (18863179093, Int.negSucc
    2047), (10290021717, Int.negSucc 1023), (14584989013, Int.negSucc 4095), (18879956309,
    Int.negSucc 4095), (10038363477, Int.ofNat 1024), (14333330773, Int.ofNat 4096),
    (18628298069, Int.ofNat 4096), (10306798933, Int.negSucc 1023), (14601766229, Int.negSucc
    4095), (18896733525, Int.negSucc 4095), (18878780757, Int.ofNat 1024), (18895557973,
    Int.ofNat 1024), (14584862037, Int.negSucc 1023), (18879829333, Int.negSucc 2047),
    (14601639253, Int.negSucc 1023), (18896606549, Int.negSucc 2047), (18877797717, Int.ofNat
    1024), (18894574933, Int.ofNat 1024), (18610410837, Int.negSucc 1023), (14583878997,
    Int.negSucc 2047), (18878846293, Int.negSucc 4095), (14332220757, Int.ofNat 1024),
    (18627188053, Int.ofNat 2048), (14600656213, Int.negSucc 2047), (18895623509, Int.negSucc
    4095), (14316492117, Int.ofNat 1024), (18611459413, Int.ofNat 2048), (10289960277, Int.ofNat
    1024), (14584927573, Int.ofNat 4096), (18879894869, Int.ofNat 4096), (10038302037,
    Int.negSucc 1023), (14333269333, Int.negSucc 4095), (18628236629, Int.negSucc 4095),
    (10306737493, Int.ofNat 1024), (14601704789, Int.ofNat 4096), (18896672085, Int.ofNat 4096),
    (18861086037, Int.ofNat 1024), (18609427797, Int.negSucc 1023), (14567167317, Int.negSucc
    2047), (18862134613, Int.negSucc 4095), (14315509077, Int.ofNat 2048), (18610476373,
    Int.ofNat 4096), (18895689045, Int.ofNat 6144), (10273248597, Int.ofNat 1024), (14568215893,
    Int.ofNat 4096), (18863183189, Int.ofNat 4096), (10021590357, Int.negSucc 1023),
    (14316557653, Int.negSucc 4095), (18611524949, Int.negSucc 4095), (14601770325, Int.negSucc
    6143), (18896737621, Int.negSucc 12287)],
  [(18895688997, Int.ofNat 1024), (14601770277, Int.negSucc 1023), (18896737573, Int.negSucc 2047),
    (18895688757, Int.negSucc 1023), (14601770037, Int.ofNat 1024), (18896737333, Int.ofNat
    2048), (18895684917, Int.negSucc 1023), (14601766197, Int.ofNat 1024), (18896733493,
    Int.ofNat 2048), (18894640437, Int.ofNat 1024), (18878911797, Int.negSucc 2047),
    (18627253557, Int.negSucc 2047), (14600721717, Int.negSucc 1023), (18895689013, Int.ofNat
    1024), (14584993077, Int.ofNat 2048), (18879960373, Int.ofNat 4096), (14333334837, Int.ofNat
    2048), (18628302133, Int.ofNat 4096), (14601770293, Int.negSucc 3071), (18896737589,
    Int.negSucc 6143), (18895684677, Int.ofNat 1024), (14601765957, Int.negSucc 1023),
    (18896733253, Int.negSucc 2047), (18878911557, Int.ofNat 1024), (18627253317, Int.ofNat
    2048), (14600721477, Int.negSucc 1023), (18895688773, Int.negSucc 1023), (14584992837,
    Int.negSucc 1023), (18879960133, Int.negSucc 2047), (14333334597, Int.negSucc 2047),
    (18628301893, Int.negSucc 4095), (10306802757, Int.ofNat 1024), (14601770053, Int.ofNat
    3072), (18896737349, Int.ofNat 2048), (18895619397, Int.negSucc 1023), (14601700677,
    Int.ofNat 1024), (18896667973, Int.ofNat 2048), (18894636357, Int.negSucc 1023),
    (18878907717, Int.ofNat 2048), (18627249477, Int.ofNat 1024), (14600717637, Int.ofNat 2048),
    (18895684933, Int.ofNat 2048), (14584988997, Int.negSucc 2047), (18879956293, Int.negSucc
    4095), (14333330757, Int.negSucc 1023), (18628298053, Int.negSucc 2047), (10306798917,
    Int.negSucc 1023), (14601766213, Int.negSucc 2047), (14600656197, Int.ofNat 1024),
    (18895623493, Int.negSucc 1023), (10306737477, Int.negSucc 1023), (14601704773, Int.negSucc
    1023), (18896672069, Int.ofNat 2048), (18877863237, Int.negSucc 1023), (18626204997,
    Int.negSucc 2047), (14599673157, Int.ofNat 1024), (18894640453, Int.ofNat 1024),
    (18862134597, Int.ofNat 1024), (18610476357, Int.ofNat 1024), (14583944517, Int.ofNat 1024),
    (18878911813, Int.negSucc 2047), (18358818117, Int.ofNat 1024), (14332286277, Int.ofNat
    3072), (18627253573, Int.ofNat 2048), (10305754437, Int.negSucc 2047), (14600721733,
    Int.negSucc 6143), (14568215877, Int.negSucc 1023), (18863183173, Int.negSucc 2047),
    (14316557637, Int.negSucc 1023), (18611524933, Int.negSucc 2047), (14584993093, Int.ofNat
    4096), (18879960389, Int.ofNat 8192), (14064899397, Int.negSucc 1023), (18359866693,
    Int.negSucc 2047), (10038367557, Int.negSucc 1023), (18628302149, Int.ofNat 4096),
    (6011835717, Int.ofNat 1024), (10306803013, Int.ofNat 5120), (14601770309, Int.ofNat 4096),
    (18896737605, Int.negSucc 4095), (18878907477, Int.negSucc 1023), (18627249237, Int.negSucc
    1023), (18895684693, Int.negSucc 1023), (14584988757, Int.ofNat 1024), (18879956053,
    Int.ofNat 2048), (14333330517, Int.ofNat 1024), (18628297813, Int.ofNat 2048), (14601765973,
    Int.ofNat 1024), (18896733269, Int.ofNat 2048), (18895623253, Int.ofNat 1024), (14601704533,
    Int.negSucc 1023), (18896671829, Int.negSucc 2047), (18610476117, Int.negSucc 1023),
    (14583944277, Int.ofNat 1024), (18878911573, Int.ofNat 2048), (18358817877, Int.negSucc
    1023), (14332286037, Int.ofNat 1024), (18627253333, Int.ofNat 2048), (14316557397, Int.ofNat
    1024), (18611524693, Int.ofNat 2048), (10290025557, Int.negSucc 1023), (14584992853,
    Int.negSucc 4095), (18879960149, Int.negSucc 4095), (14064899157, Int.ofNat 1024),
    (18359866453, Int.ofNat 2048), (10038367317, Int.negSucc 1023), (14333334613, Int.negSucc
    4095), (18628301909, Int.negSucc 4095), (18878842197, Int.ofNat 1024), (18627183957,
    Int.ofNat 1024), (18895619413, Int.ofNat 1024), (14584923477, Int.negSucc 1023),
    (18879890773, Int.negSucc 2047), (14333265237, Int.negSucc 1023), (18628232533, Int.negSucc
    2047), (14601700693, Int.negSucc 1023), (18896667989, Int.negSucc 2047), (18877859157,
    Int.ofNat 1024), (18626200917, Int.ofNat 1024), (18894636373, Int.ofNat 1024), (18862130517,
    Int.negSucc 1023), (14583940437, Int.negSucc 2047), (18878907733, Int.negSucc 2047),
    (14332282197, Int.negSucc 2047), (18627249493, Int.negSucc 2047), (14600717653, Int.negSucc
    2047), (18895684949, Int.negSucc 4095), (14568211797, Int.ofNat 1024), (18863179093,
    Int.ofNat 2048), (10290021717, Int.ofNat 1024), (14584989013, Int.ofNat 2048), (10038363477,
    Int.ofNat 1024), (14333330773, Int.ofNat 2048), (10306798933, Int.ofNat 1024), (14601766229,
    Int.ofNat 4096), (18896733525, Int.ofNat 4096), (18895557973, Int.negSucc 1023),
    (14601639253, Int.ofNat 1024), (18896606549, Int.ofNat 2048), (18894574933, Int.negSucc
    1023), (18610410837, Int.ofNat 1024), (14583878997, Int.negSucc 1023), (14332220757,
    Int.negSucc 1023), (14600656213, Int.ofNat 2048), (18895623509, Int.ofNat 4096),
    (14316492117, Int.negSucc 1023), (18611459413, Int.negSucc 2047), (10289960277, Int.ofNat
    1024), (14584927573, Int.ofNat 2048), (10038302037, Int.ofNat 1024), (14333269333, Int.ofNat
    2048), (10306737493, Int.negSucc 1023), (14601704789, Int.negSucc 4095), (18896672085,
    Int.negSucc 4095), (18609427797, Int.ofNat 1024), (14582895957, Int.negSucc 1023),
    (18877863253, Int.negSucc 2047), (18357769557, Int.ofNat 1024), (14331237717, Int.negSucc
    1023), (18626205013, Int.negSucc 2047), (18862134613, Int.ofNat 1024), (14315509077,
    Int.negSucc 2047), (18610476373, Int.negSucc 4095), (10288977237, Int.ofNat 2048),
    (14583944533, Int.ofNat 8192), (18878911829, Int.ofNat 4096), (14063850837, Int.negSucc
    2047), (18358818133, Int.negSucc 3071), (10037318997, Int.ofNat 2048), (14332286293,
    Int.ofNat 8192), (18627253589, Int.ofNat 4096), (14568215893, Int.negSucc 1023),
    (18863183189, Int.negSucc 2047), (10021590357, Int.ofNat 1024), (14316557653, Int.ofNat
    4096), (18611524949, Int.ofNat 4096), (5995058517, Int.negSucc 1023), (10290025813,
    Int.negSucc 6143), (14584993109, Int.negSucc 8191), (9769932117, Int.ofNat 1024),
    (14064899413, Int.ofNat 3072), (18359866709, Int.ofNat 2048), (5743400277, Int.negSucc
    1023), (10038367573, Int.negSucc 6143), (14333334869, Int.negSucc 8191)],
  [(18896737618, Int.negSucc 1023), (18896737347, Int.ofNat 1024), (18896672067, Int.negSucc 1023),
    (18895689027, Int.negSucc 1023), (14601770307, Int.ofNat 1024), (18896737603, Int.ofNat
    1024), (18896671827, Int.negSucc 1023), (18879960147, Int.negSucc 1023), (18628301907,
    Int.negSucc 1023), (14601770067, Int.ofNat 1024), (18896737363, Int.ofNat 3072),
    (18896733523, Int.ofNat 2048), (18895623507, Int.ofNat 1024), (18879894867, Int.ofNat 1024),
    (18628236627, Int.ofNat 2048), (18896672083, Int.negSucc 2047), (18878911827, Int.ofNat
    1024), (18627253587, Int.ofNat 2048), (14600721747, Int.negSucc 1023), (18895689043,
    Int.negSucc 2047), (14584993107, Int.negSucc 1023), (14333334867, Int.negSucc 1023),
    (18628302163, Int.negSucc 2047), (14601770323, Int.negSucc 2047), (18896737619, Int.negSucc
    4095), (18896733252, Int.negSucc 1023), (18895688772, Int.negSucc 1023), (18879960132,
    Int.negSucc 1023), (14601770052, Int.ofNat 2048), (18896737348, Int.ofNat 4096),
    (18896667972, Int.ofNat 1024), (18895684932, Int.ofNat 1024), (14601766212, Int.negSucc
    1023), (18895623492, Int.ofNat 1024), (18879894852, Int.ofNat 1024), (14601704772,
    Int.negSucc 2047), (18896672068, Int.negSucc 4095), (18894640452, Int.ofNat 1024),
    (18878911812, Int.ofNat 1024), (14600721732, Int.negSucc 3071), (18895689028, Int.negSucc
    4095), (14584993092, Int.negSucc 1023), (18879960388, Int.negSucc 2047), (10306803012,
    Int.ofNat 2048), (14601770308, Int.ofNat 6144), (18896737604, Int.ofNat 4096), (18896733012,
    Int.ofNat 1024), (18879959892, Int.ofNat 1024), (14601769812, Int.negSucc 1023),
    (18896737108, Int.negSucc 2047), (18896667732, Int.ofNat 1024), (18895684692, Int.negSucc
    2047), (18879956052, Int.ofNat 1024), (14601765972, Int.negSucc 1023), (18896733268,
    Int.negSucc 1023), (18895623252, Int.ofNat 2048), (18879894612, Int.negSucc 1023),
    (14601704532, Int.negSucc 1023), (18896671828, Int.negSucc 2047), (18878911572, Int.negSucc
    1023), (18627253332, Int.ofNat 1024), (18863182932, Int.ofNat 1024), (14584992852,
    Int.negSucc 1023), (18879960148, Int.negSucc 3071), (14333334612, Int.negSucc 1023),
    (18628301908, Int.negSucc 2047), (10306802772, Int.ofNat 1024), (14601770068, Int.ofNat
    5120), (18896737364, Int.ofNat 6144), (18896729428, Int.negSucc 1023), (18895619412,
    Int.negSucc 1023), (18879890772, Int.negSucc 1023), (18628232532, Int.negSucc 2047),
    (18896667988, Int.ofNat 1024), (18894636372, Int.ofNat 1024), (18878907732, Int.negSucc
    1023), (18627249492, Int.negSucc 2047), (14600717652, Int.ofNat 1024), (18895684948,
    Int.ofNat 1024), (14584989012, Int.ofNat 1024), (18879956308, Int.negSucc 2047),
    (14601766228, Int.ofNat 5120), (18896733524, Int.ofNat 10240), (18894574932, Int.negSucc
    2047), (18627188052, Int.negSucc 3071), (14600656212, Int.ofNat 1024), (18895623508,
    Int.ofNat 4096), (18863117652, Int.negSucc 1023), (14584927572, Int.ofNat 2048),
    (18879894868, Int.ofNat 5120), (14333269332, Int.ofNat 3072), (18628236628, Int.ofNat 6144),
    (14601704788, Int.negSucc 3071), (18896672084, Int.negSucc 6143), (18626205012, Int.negSucc
    3071), (14599673172, Int.ofNat 1024), (18894640468, Int.ofNat 3072), (18862134612,
    Int.negSucc 1023), (14583944532, Int.ofNat 2048), (18878911828, Int.ofNat 1024),
    (14332286292, Int.ofNat 4096), (18627253588, Int.ofNat 8192), (10305754452, Int.negSucc
    1023), (14600721748, Int.negSucc 3071), (18895689044, Int.negSucc 2047), (14568215892,
    Int.ofNat 1024), (18863183188, Int.ofNat 2048), (10290025812, Int.negSucc 2047),
    (14584993108, Int.negSucc 5119), (18879960404, Int.negSucc 2047), (10038367572, Int.negSucc
    1023), (14333334868, Int.negSucc 4095), (18628302164, Int.negSucc 4095), (10306803028,
    Int.negSucc 2047), (14601770324, Int.negSucc 8191), (18896737620, Int.negSucc 8191),
    (18895689013, Int.negSucc 1023), (14601770293, Int.ofNat 1024), (18896737589, Int.ofNat
    2048), (18879956037, Int.ofNat 1024), (14601765957, Int.negSucc 1023), (18896733253,
    Int.negSucc 2047), (18878911557, Int.ofNat 1024), (14600721477, Int.negSucc 1023),
    (18895688773, Int.negSucc 2047), (14584992837, Int.negSucc 1023), (18879960133, Int.negSucc
    2047), (10306802757, Int.ofNat 1024), (14601770053, Int.ofNat 4096), (18896737349, Int.ofNat
    4096), (18896729413, Int.negSucc 1023), (18879890757, Int.negSucc 1023), (14601700677,
    Int.ofNat 1024), (18896667973, Int.ofNat 2048), (18878907717, Int.negSucc 1023),
    (14600717637, Int.ofNat 1024), (14584988997, Int.ofNat 1024), (18879956293, Int.ofNat 2048),
    (10306798917, Int.negSucc 1023), (14601766213, Int.negSucc 2047), (18878846277, Int.negSucc
    1023), (14600656197, Int.ofNat 1024), (18895623493, Int.ofNat 2048), (14584927557, Int.ofNat
    1024), (18879894853, Int.ofNat 2048), (10306737477, Int.negSucc 1023), (14601704773,
    Int.negSucc 4095), (18896672069, Int.negSucc 4095), (18877863237, Int.negSucc 1023),
    (14599673157, Int.ofNat 1024), (18894640453, Int.ofNat 1024), (14583944517, Int.ofNat 2048),
    (18878911813, Int.ofNat 6144), (18627253573, Int.ofNat 2048), (10305754437, Int.negSucc
    2047), (14600721733, Int.negSucc 6143), (18895689029, Int.negSucc 8191), (10290025797,
    Int.negSucc 1023), (14584993093, Int.negSucc 6143), (18879960389, Int.negSucc 8191),
    (14333334853, Int.negSucc 2047), (18628302149, Int.negSucc 4095), (6011835717, Int.ofNat
    1024), (10306803013, Int.ofNat 5120), (14601770309, Int.ofNat 12288), (18896737605,
    Int.ofNat 12288), (18896728917, Int.negSucc 1023), (18895684437, Int.negSucc 1023),
    (18879955797, Int.negSucc 1023), (14601765717, Int.ofNat 2048), (18896733013, Int.ofNat
    4096), (18878911317, Int.negSucc 1023), (14600721237, Int.ofNat 1024), (18895688533,
    Int.ofNat 2048), (14584992597, Int.ofNat 1024), (18879959893, Int.ofNat 2048), (10306802517,
    Int.negSucc 1023), (14601769813, Int.negSucc 4095), (18896737109, Int.negSucc 4095),
    (18895680597, Int.ofNat 2048), (18628293717, Int.ofNat 1024), (18896729173, Int.negSucc
    2047), (18895619157, Int.negSucc 1023), (18879890517, Int.ofNat 1024), (18894636117,
    Int.ofNat 2048), (18878907477, Int.ofNat 2048), (18627249237, Int.ofNat 1024), (14600717397,
    Int.negSucc 3071), (18895684693, Int.negSucc 9215), (18863178837, Int.negSucc 1023),
    (18879956053, Int.ofNat 1024), (14333330517, Int.negSucc 1023), (18628297813, Int.negSucc
    2047), (14601765973, Int.ofNat 2048), (18896733269, Int.ofNat 4096), (18894574677,
    Int.negSucc 1023), (18878846037, Int.ofNat 1024), (14600655957, Int.ofNat 1024),
    (18895623253, Int.ofNat 2048), (14584927317, Int.negSucc 1023), (18879894613, Int.negSucc
    2047), (18877862997, Int.ofNat 2048), (14599672917, Int.negSucc 1023), (18894640213,
    Int.negSucc 3071), (18862134357, Int.negSucc 1023), (14583944277, Int.negSucc 2047),
    (18878911573, Int.negSucc 3071), (10305754197, Int.ofNat 1024), (14600721493, Int.ofNat
    5120), (18895688789, Int.ofNat 6144), (14568215637, Int.ofNat 1024), (18863182933, Int.ofNat
    2048), (14584992853, Int.negSucc 1023), (18879960149, Int.negSucc 2047), (18896663893,
    Int.ofNat 1024), (18894632277, Int.negSucc 1023), (18895680853, Int.ofNat 1024),
    (18879952213, Int.ofNat 2048), (14333326677, Int.ofNat 1024), (18628293973, Int.ofNat 2048),
    (14601762133, Int.negSucc 3071), (18896729429, Int.negSucc 6143), (18894570837, Int.ofNat
    1024), (18878842197, Int.negSucc 1023), (18627183957, Int.ofNat 1024), (18895619413,
    Int.ofNat 1024), (18863113557, Int.ofNat 1024), (14584923477, Int.negSucc 1023),
    (18879890773, Int.negSucc 3071), (14333265237, Int.negSucc 1023), (18628232533, Int.negSucc
    2047), (18893587797, Int.negSucc 1023), (18877859157, Int.negSucc 1023), (18626200917,
    Int.ofNat 1024), (14599669077, Int.ofNat 1024), (18894636373, Int.ofNat 3072), (18862130517,
    Int.ofNat 1024), (18878907733, Int.ofNat 3072), (14600717653, Int.negSucc 5119),
    (18895684949, Int.negSucc 10239), (14568211797, Int.negSucc 1023), (18863179093, Int.negSucc
    2047), (10290021717, Int.ofNat 1024), (14584989013, Int.ofNat 1024), (18879956309,
    Int.negSucc 2047), (10038363477, Int.negSucc 1023), (14333330773, Int.negSucc 4095),
    (18628298069, Int.negSucc 4095), (10306798933, Int.ofNat 4096), (14601766229, Int.ofNat
    16384), (18896733525, Int.ofNat 16384), (18893526357, Int.ofNat 1024), (18877797717,
    Int.negSucc 1023), (18626139477, Int.ofNat 1024), (14599607637, Int.negSucc 1023),
    (18894574933, Int.negSucc 2047), (18862069077, Int.ofNat 1024), (18878846293, Int.negSucc
    1023), (14332220757, Int.negSucc 2047), (18627188053, Int.negSucc 4095), (14600656213,
    Int.ofNat 1024), (18895623509, Int.ofNat 2048), (14568150357, Int.negSucc 1023),
    (18863117653, Int.negSucc 2047), (10289960277, Int.ofNat 1024), (14584927573, Int.ofNat
    5120), (18879894869, Int.ofNat 6144), (10038302037, Int.ofNat 1024), (14333269333, Int.ofNat
    4096), (18628236629, Int.ofNat 4096), (10306737493, Int.negSucc 1023), (14601704789,
    Int.negSucc 4095), (18896672085, Int.negSucc 4095), (18876814677, Int.negSucc 1023),
    (18625156437, Int.ofNat 1024), (18861086037, Int.ofNat 1024), (14582895957, Int.ofNat 1024),
    (18877863253, Int.ofNat 3072), (14331237717, Int.negSucc 2047), (18626205013, Int.negSucc
    4095), (14599673173, Int.negSucc 1023), (18894640469, Int.negSucc 2047), (14567167317,
    Int.negSucc 2047), (18862134613, Int.negSucc 5119), (10288977237, Int.ofNat 1024),
    (14583944533, Int.ofNat 2048), (18878911829, Int.ofNat 4096), (18358818133, Int.negSucc
    1023), (10037318997, Int.ofNat 1024), (14332286293, Int.ofNat 4096), (18627253589, Int.ofNat
    8192), (10305754453, Int.ofNat 2048), (14600721749, Int.ofNat 8192), (18895689045, Int.ofNat
    2048), (10273248597, Int.ofNat 1024), (14568215893, Int.ofNat 5120), (18863183189, Int.ofNat
    6144), (5995058517, Int.negSucc 1023), (10290025813, Int.negSucc 5119), (14584993109,
    Int.negSucc 12287), (18879960405, Int.negSucc 12287), (14064899413, Int.ofNat 1024),
    (18359866709, Int.ofNat 2048), (14333334869, Int.negSucc 4095), (18628302165, Int.negSucc
    8191), (6011835733, Int.negSucc 1023), (10306803029, Int.negSucc 6143), (14601770325,
    Int.negSucc 6143), (18896737621, Int.ofNat 4096)],
  [(18896672067, Int.ofNat 512), (18628302147, Int.ofNat 512), (14601770307, Int.negSucc 511),
    (18896737603, Int.negSucc 1023), (18896671827, Int.ofNat 1024), (18628301907, Int.ofNat
    1024), (14601770067, Int.negSucc 1023), (18896737363, Int.negSucc 2047), (18896606547,
    Int.negSucc 1023), (18895623507, Int.negSucc 1023), (18879894867, Int.negSucc 511),
    (18628236627, Int.negSucc 1535), (14601704787, Int.ofNat 2048), (18896672083, Int.ofNat
    6144), (18627253587, Int.negSucc 1023), (14600721747, Int.ofNat 1024), (18895689043,
    Int.ofNat 2048), (18611524947, Int.negSucc 511), (14584993107, Int.ofNat 512), (18879960403,
    Int.ofNat 1024), (18359866707, Int.negSucc 511), (14333334867, Int.ofNat 1536),
    (18628302163, Int.ofNat 3072), (10306803027, Int.negSucc 1023), (14601770323, Int.negSucc
    4095), (18896737619, Int.negSucc 6143), (18895689012, Int.negSucc 511), (14601770292,
    Int.negSucc 511), (18896737092, Int.ofNat 1024), (18896733252, Int.negSucc 511),
    (18896671812, Int.negSucc 1023), (18895688772, Int.negSucc 1023), (18879960132, Int.ofNat
    512), (18628301892, Int.negSucc 1023), (14601770052, Int.ofNat 1536), (18896737348,
    Int.ofNat 6144), (18896667972, Int.negSucc 511), (18895684932, Int.ofNat 512), (14601766212,
    Int.ofNat 512), (18879894852, Int.negSucc 511), (18628236612, Int.ofNat 1024), (14601704772,
    Int.ofNat 512), (18896672068, Int.negSucc 2047), (18878911812, Int.ofNat 512), (18627253572,
    Int.ofNat 1024), (14600721732, Int.negSucc 511), (18895689028, Int.negSucc 4095),
    (18611524932, Int.negSucc 1023), (14584993092, Int.ofNat 1536), (18879960388, Int.ofNat
    2048), (14333334852, Int.ofNat 1024), (10306803012, Int.negSucc 511), (18896737604,
    Int.ofNat 4096), (18879959892, Int.negSucc 1023), (18628301652, Int.negSucc 1023),
    (18896737108, Int.ofNat 2048), (18896667732, Int.negSucc 1023), (18879956052, Int.ofNat
    512), (18628297812, Int.negSucc 511), (14601765972, Int.ofNat 1024), (18896733268,
    Int.negSucc 1023), (18895623252, Int.negSucc 2047), (18628236372, Int.ofNat 1024),
    (14601704532, Int.ofNat 1024), (18878911572, Int.ofNat 1024), (18627253332, Int.negSucc
    1023), (14600721492, Int.ofNat 2048), (18895688788, Int.ofNat 2048), (18863182932,
    Int.negSucc 511), (18611524692, Int.negSucc 511), (14584992852, Int.negSucc 511),
    (18879960148, Int.negSucc 3071), (18359866452, Int.ofNat 1024), (14333334612, Int.negSucc
    511), (18628301908, Int.negSucc 4095), (10306802772, Int.negSucc 1023), (14601770068,
    Int.ofNat 1024), (18896737364, Int.ofNat 8192), (18896602452, Int.ofNat 1024), (18895619412,
    Int.ofNat 1024), (18879890772, Int.ofNat 512), (18628232532, Int.ofNat 1536), (14601700692,
    Int.negSucc 2047), (18896667988, Int.negSucc 6143), (18878907732, Int.negSucc 511),
    (18627249492, Int.ofNat 512), (14600717652, Int.negSucc 1023), (18895684948, Int.negSucc
    1023), (14584989012, Int.negSucc 511), (14333330772, Int.negSucc 1535), (18628298068,
    Int.negSucc 1023), (10306798932, Int.ofNat 1024), (14601766228, Int.ofNat 2048),
    (18896733524, Int.ofNat 2048), (18895557972, Int.ofNat 2048), (18879829332, Int.ofNat 1024),
    (14601639252, Int.negSucc 1023), (18896606548, Int.negSucc 2047), (18894574932, Int.ofNat
    2048), (18878846292, Int.ofNat 1024), (18627188052, Int.ofNat 2048), (14600656212,
    Int.negSucc 5119), (18895623508, Int.negSucc 12287), (18863117652, Int.ofNat 512),
    (18611459412, Int.ofNat 512), (14584927572, Int.negSucc 2559), (18879894868, Int.negSucc
    6143), (18359801172, Int.negSucc 1023), (14333269332, Int.negSucc 1535), (10306737492,
    Int.ofNat 2048), (14601704788, Int.ofNat 10240), (18896672084, Int.ofNat 12288),
    (18626205012, Int.ofNat 2048), (14599673172, Int.negSucc 2047), (18894640468, Int.negSucc
    4095), (18610476372, Int.ofNat 512), (14583944532, Int.negSucc 511), (18878911828, Int.ofNat
    1024), (18358818132, Int.negSucc 511), (14332286292, Int.negSucc 2559), (18627253588,
    Int.negSucc 2047), (10305754452, Int.ofNat 3072), (14600721748, Int.ofNat 9216),
    (18895689044, Int.ofNat 8192), (18594747732, Int.ofNat 1024), (14568215892, Int.negSucc
    1023), (18863183188, Int.negSucc 2047), (18343089492, Int.ofNat 1024), (14316557652,
    Int.negSucc 2559), (18611524948, Int.negSucc 5119), (10290025812, Int.ofNat 1536),
    (14584993108, Int.ofNat 6144), (18879960404, Int.ofNat 6144), (14064899412, Int.negSucc
    511), (10038367572, Int.ofNat 1536), (14333334868, Int.ofNat 5120), (6011835732, Int.negSucc
    1023), (10306803028, Int.negSucc 4095), (14601770324, Int.negSucc 6143), (18896737620,
    Int.negSucc 4095), (18895684917, Int.ofNat 512), (14601766197, Int.ofNat 512), (18894640437,
    Int.ofNat 512), (18895689013, Int.negSucc 1023), (10306802997, Int.negSucc 511),
    (14601770293, Int.negSucc 1023), (18896732997, Int.negSucc 1023), (18895688517, Int.negSucc
    1023), (14601769797, Int.ofNat 1024), (18896737093, Int.ofNat 2048), (18896729157, Int.ofNat
    512), (18896667717, Int.ofNat 1024), (18895684677, Int.ofNat 1536), (18879956037,
    Int.negSucc 511), (18628297797, Int.ofNat 1024), (14601765957, Int.negSucc 2047),
    (18896733253, Int.negSucc 7167), (18895623237, Int.ofNat 1024), (14601704517, Int.negSucc
    1023), (18896671813, Int.negSucc 2047), (18894640197, Int.ofNat 1024), (18878911557,
    Int.negSucc 511), (18627253317, Int.ofNat 1024), (14600721477, Int.negSucc 2559),
    (18895688773, Int.negSucc 8191), (14584992837, Int.ofNat 512), (18879960133, Int.ofNat
    1024), (14333334597, Int.negSucc 1023), (18628301893, Int.negSucc 2047), (10306802757,
    Int.ofNat 1536), (14601770053, Int.ofNat 9216), (18896737349, Int.ofNat 12288),
    (18895680837, Int.negSucc 511), (18628293957, Int.negSucc 511), (18896729413, Int.ofNat
    1024), (18895619397, Int.negSucc 511), (18879890757, Int.ofNat 512), (18628232517,
    Int.negSucc 1023), (18896667973, Int.ofNat 3072), (18894636357, Int.negSucc 511),
    (18878907717, Int.negSucc 511), (18627249477, Int.negSucc 2047), (14600717637, Int.ofNat
    1536), (18895684933, Int.ofNat 7168), (18611520837, Int.ofNat 1024), (14584988997,
    Int.negSucc 1535), (18879956293, Int.negSucc 2047), (18628298053, Int.ofNat 2048),
    (14601766213, Int.negSucc 3071), (18896733509, Int.negSucc 8191), (18894574917, Int.negSucc
    511), (18878846277, Int.ofNat 512), (18627188037, Int.negSucc 1023), (14600656197, Int.ofNat
    512), (18895623493, Int.ofNat 4096), (14584927557, Int.negSucc 511), (18879894853,
    Int.negSucc 1023), (14333269317, Int.ofNat 1024), (18628236613, Int.ofNat 2048),
    (14601704773, Int.negSucc 3071), (18896672069, Int.negSucc 6143), (18877863237, Int.negSucc
    511), (18626204997, Int.negSucc 1535), (14599673157, Int.ofNat 1024), (18894640453,
    Int.ofNat 5120), (18610476357, Int.ofNat 1024), (14583944517, Int.negSucc 1023),
    (18878911813, Int.negSucc 1023), (14332286277, Int.ofNat 1024), (18627253573, Int.ofNat
    4096), (10305754437, Int.negSucc 1023), (14600721733, Int.negSucc 9215), (18895689029,
    Int.negSucc 16383), (14316557637, Int.negSucc 1023), (18611524933, Int.negSucc 2047),
    (10290025797, Int.ofNat 1536), (14584993093, Int.ofNat 5120), (18879960389, Int.ofNat 4096),
    (10038367557, Int.ofNat 512), (18628302149, Int.negSucc 2047), (10306803013, Int.ofNat
    2048), (14601770309, Int.ofNat 10240), (18896737605, Int.ofNat 12288), (18879955797,
    Int.ofNat 1024), (18628297557, Int.ofNat 1024), (18896733013, Int.negSucc 2047),
    (18878911317, Int.ofNat 1024), (18627253077, Int.ofNat 1024), (18895688533, Int.negSucc
    2047), (14584992597, Int.negSucc 1023), (18879959893, Int.negSucc 2047), (14333334357,
    Int.negSucc 1023), (18628301653, Int.negSucc 2047), (14601769813, Int.ofNat 2048),
    (18896737109, Int.ofNat 4096), (18879951957, Int.negSucc 511), (18628293717, Int.negSucc
    511), (18896729173, Int.ofNat 3072), (18895619157, Int.ofNat 1024), (18628232277,
    Int.negSucc 1023), (18896667733, Int.ofNat 2048), (18878907477, Int.negSucc 1535),
    (18627249237, Int.negSucc 511), (14600717397, Int.negSucc 1023), (18895684693, Int.ofNat
    3072), (18863178837, Int.ofNat 512), (18611520597, Int.ofNat 512), (14584988757, Int.ofNat
    1024), (18879956053, Int.ofNat 4096), (18359862357, Int.negSucc 1023), (14333330517,
    Int.ofNat 2048), (18628297813, Int.ofNat 7168), (14601765973, Int.negSucc 8191),
    (18896733269, Int.negSucc 18431), (18894574677, Int.ofNat 1024), (18627187797, Int.negSucc
    1023), (14600655957, Int.negSucc 1023), (14333269077, Int.ofNat 1024), (18628236373,
    Int.ofNat 2048), (14601704533, Int.negSucc 2047), (18896671829, Int.negSucc 4095),
    (18877862997, Int.negSucc 1023), (14599672917, Int.negSucc 1023), (18862134357, Int.ofNat
    512), (18610476117, Int.ofNat 512), (14583944277, Int.ofNat 1536), (18878911573, Int.ofNat
    5120), (18358817877, Int.negSucc 1023), (14332286037, Int.ofNat 1536), (18627253333,
    Int.ofNat 6144), (10305754197, Int.ofNat 1024), (14600721493, Int.negSucc 3071),
    (18895688789, Int.negSucc 12287), (14568215637, Int.negSucc 511), (18863182933, Int.negSucc
    1023), (14316557397, Int.negSucc 511), (18611524693, Int.negSucc 1023), (10290025557,
    Int.negSucc 511), (14584992853, Int.negSucc 4095), (18879960149, Int.negSucc 6143),
    (14064899157, Int.ofNat 1024), (18359866453, Int.ofNat 2048), (10038367317, Int.negSucc
    1535), (14333334613, Int.negSucc 9215), (18628301909, Int.negSucc 12287), (10306802773,
    Int.ofNat 5120), (14601770069, Int.ofNat 22528), (18896737365, Int.ofNat 24576),
    (18878903637, Int.ofNat 512), (18627245397, Int.ofNat 512), (18895680853, Int.negSucc 1023),
    (18611516757, Int.ofNat 512), (18879952213, Int.negSucc 1023), (18359858517, Int.ofNat 512),
    (18628293973, Int.negSucc 2047), (14601762133, Int.ofNat 2048), (18896729429, Int.ofNat
    4096), (18895553877, Int.negSucc 1023), (18879825237, Int.negSucc 1023), (18894570837,
    Int.negSucc 1023), (18878842197, Int.negSucc 511), (18627183957, Int.negSucc 511),
    (14600652117, Int.ofNat 2048), (18895619413, Int.ofNat 4096), (18863113557, Int.negSucc
    511), (18611455317, Int.negSucc 511), (14584923477, Int.ofNat 2048), (18879890773, Int.ofNat
    5120), (18359797077, Int.ofNat 1024), (18628232533, Int.negSucc 3071), (18877859157,
    Int.ofNat 512), (18626200917, Int.negSucc 511), (14599669077, Int.ofNat 1024), (18894636373,
    Int.ofNat 1024), (18610472277, Int.ofNat 512), (14583940437, Int.negSucc 511), (18878907733,
    Int.negSucc 4095), (18358814037, Int.ofNat 1536), (14332282197, Int.negSucc 511),
    (18627249493, Int.negSucc 6143), (10305750357, Int.negSucc 1023), (14600717653, Int.ofNat
    2048), (18895684949, Int.ofNat 8192), (18594743637, Int.negSucc 1023), (14568211797,
    Int.ofNat 1024), (18863179093, Int.ofNat 2048), (18343085397, Int.negSucc 1023),
    (14316553557, Int.ofNat 1536), (18611520853, Int.ofNat 3072), (10290021717, Int.negSucc
    1023), (14584989013, Int.negSucc 3071), (18879956309, Int.negSucc 2047), (14064895317,
    Int.negSucc 511), (18359862613, Int.negSucc 2047), (14333330773, Int.ofNat 3072),
    (18628298069, Int.ofNat 10240), (10306798933, Int.negSucc 4095), (14601766229, Int.negSucc
    16383), (18896733525, Int.negSucc 16383), (18894509397, Int.negSucc 1023), (18878780757,
    Int.negSucc 1023), (14600590677, Int.ofNat 1024), (18895557973, Int.ofNat 2048),
    (14584862037, Int.ofNat 1024), (18879829333, Int.ofNat 2048), (18893526357, Int.negSucc
    1023), (18877797717, Int.negSucc 511), (18626139477, Int.negSucc 511), (14599607637,
    Int.ofNat 3072), (18894574933, Int.ofNat 6144), (18862069077, Int.negSucc 511),
    (18610410837, Int.negSucc 511), (14583878997, Int.ofNat 2560), (18878846293, Int.ofNat
    6144), (18358752597, Int.ofNat 1024), (14332220757, Int.ofNat 512), (18627188053,
    Int.negSucc 2047), (10305688917, Int.negSucc 2047), (14600656213, Int.negSucc 8191),
    (18895623509, Int.negSucc 8191), (14568150357, Int.ofNat 512), (18863117653, Int.ofNat
    1024), (14316492117, Int.ofNat 512), (18611459413, Int.ofNat 1024), (10289960277,
    Int.negSucc 2047), (14584927573, Int.negSucc 9215), (18879894869, Int.negSucc 10239),
    (14064833877, Int.negSucc 1023), (18359801173, Int.negSucc 2047), (14333269333, Int.ofNat
    3072), (18628236629, Int.ofNat 6144), (18625156437, Int.negSucc 1023), (14598624597,
    Int.ofNat 1024), (18893591893, Int.ofNat 2048), (18877863253, Int.negSucc 2047),
    (18357769557, Int.ofNat 1024), (14331237717, Int.ofNat 1024), (18626205013, Int.negSucc
    1023), (10304705877, Int.negSucc 2047), (14599673173, Int.negSucc 5119), (18894640469,
    Int.negSucc 2047), (18593699157, Int.negSucc 1023), (14567167317, Int.ofNat 1024),
    (18862134613, Int.ofNat 2048), (18342040917, Int.negSucc 1023), (14315509077, Int.ofNat
    2048), (18610476373, Int.ofNat 4096), (10288977237, Int.negSucc 1023), (14583944533,
    Int.negSucc 2047), (14063850837, Int.negSucc 1023), (18358818133, Int.negSucc 3071),
    (14332286293, Int.ofNat 4096), (18627253589, Int.ofNat 12288), (6010787157, Int.ofNat 1024),
    (10305754453, Int.ofNat 1024), (14600721749, Int.negSucc 8191), (18895689045, Int.negSucc
    12287), (14299780437, Int.ofNat 1024), (18594747733, Int.ofNat 2048), (10273248597,
    Int.negSucc 1023), (14568215893, Int.negSucc 4095), (18863183189, Int.negSucc 4095),
    (14048122197, Int.ofNat 1024), (18343089493, Int.ofNat 2048), (10021590357, Int.negSucc
    2047), (14316557653, Int.negSucc 8191), (18611524949, Int.negSucc 8191), (5995058517,
    Int.ofNat 1024), (10290025813, Int.ofNat 6144), (14584993109, Int.ofNat 12288),
    (18879960405, Int.ofNat 8192), (14064899413, Int.ofNat 1024), (18359866709, Int.ofNat 2048),
    (10038367573, Int.negSucc 1023), (14333334869, Int.negSucc 8191), (18628302165, Int.negSucc
    12287), (6011835733, Int.ofNat 2048), (10306803029, Int.ofNat 12288), (14601770325,
    Int.ofNat 24576), (18896737621, Int.ofNat 16384)],
  [(18896737619, Int.ofNat 2048), (18896737588, Int.ofNat 1024), (18896671812, Int.negSucc 511),
    (18628301892, Int.ofNat 512), (14601770052, Int.negSucc 511), (18896737348, Int.negSucc
    1023), (18896733508, Int.negSucc 1023), (18896606532, Int.ofNat 512), (18895623492,
    Int.ofNat 512), (18628236612, Int.negSucc 511), (18896672068, Int.negSucc 2047),
    (18627253572, Int.negSucc 511), (14600721732, Int.ofNat 512), (18895689028, Int.ofNat 1024),
    (18879960388, Int.negSucc 1023), (14333334852, Int.ofNat 512), (18628302148, Int.ofNat
    1024), (10306803012, Int.negSucc 511), (14601770308, Int.ofNat 1024), (18896737604,
    Int.ofNat 2048), (18896733012, Int.negSucc 1023), (14601769812, Int.ofNat 1024),
    (18896737108, Int.ofNat 1024), (18896667732, Int.ofNat 2048), (18895684692, Int.ofNat 2048),
    (14601765972, Int.negSucc 2047), (18896733268, Int.negSucc 4095), (18879894612, Int.ofNat
    512), (18628236372, Int.ofNat 512), (14601704532, Int.negSucc 2047), (18896671828,
    Int.negSucc 4095), (14600721492, Int.negSucc 2047), (18895688788, Int.negSucc 2047),
    (18611524692, Int.negSucc 511), (14584992852, Int.ofNat 512), (18879960148, Int.ofNat 1024),
    (18359866452, Int.negSucc 511), (14333334612, Int.ofNat 512), (18628301908, Int.ofNat 1024),
    (10306802772, Int.ofNat 2048), (14601770068, Int.ofNat 6144), (18896737364, Int.ofNat 4096),
    (18896602452, Int.negSucc 1023), (18895619412, Int.negSucc 2047), (14601700692, Int.ofNat
    2048), (18896667988, Int.ofNat 5120), (18894636372, Int.negSucc 1023), (14600717652,
    Int.ofNat 2048), (18895684948, Int.ofNat 4096), (18879956308, Int.ofNat 1024), (10306798932,
    Int.negSucc 1023), (14601766228, Int.negSucc 5119), (18896733524, Int.negSucc 8191),
    (18879829332, Int.negSucc 511), (18628171092, Int.negSucc 511), (14601639252, Int.ofNat
    1024), (18896606548, Int.ofNat 3072), (18878846292, Int.negSucc 511), (18627188052,
    Int.negSucc 511), (14600656212, Int.ofNat 2048), (18895623508, Int.ofNat 4096),
    (18611459412, Int.ofNat 512), (18879894868, Int.ofNat 1024), (18359801172, Int.ofNat 512),
    (18628236628, Int.ofNat 2048), (10306737492, Int.negSucc 2047), (14601704788, Int.negSucc
    9215), (18896672084, Int.negSucc 12287), (14599673172, Int.ofNat 1024), (18894640468,
    Int.ofNat 1024), (18610476372, Int.ofNat 512), (14583944532, Int.negSucc 511), (18878911828,
    Int.negSucc 1023), (18358818132, Int.ofNat 512), (14332286292, Int.negSucc 511),
    (18627253588, Int.negSucc 1023), (10305754452, Int.negSucc 2047), (14600721748, Int.negSucc
    6143), (18895689044, Int.negSucc 8191), (14316557652, Int.negSucc 511), (18611524948,
    Int.negSucc 1023), (10290025812, Int.ofNat 512), (18879960404, Int.negSucc 2047),
    (14064899412, Int.negSucc 511), (18359866708, Int.negSucc 2047), (10038367572, Int.ofNat
    512), (18628302164, Int.ofNat 2048), (6011835732, Int.ofNat 1024), (10306803028, Int.ofNat
    6144), (14601770324, Int.ofNat 16384), (18896737620, Int.ofNat 16384), (18895688757,
    Int.negSucc 511), (14601770037, Int.negSucc 511), (18896733493, Int.negSucc 1023),
    (18895623477, Int.ofNat 512), (14601704757, Int.ofNat 512), (18894640437, Int.ofNat 512),
    (18895689013, Int.negSucc 2047), (10306802997, Int.negSucc 511), (18896737589, Int.ofNat
    2048), (18896737093, Int.negSucc 2047), (18895684677, Int.ofNat 512), (14601765957,
    Int.ofNat 512), (18896733253, Int.ofNat 1024), (18895623237, Int.ofNat 512), (18879894597,
    Int.ofNat 512), (18896671813, Int.ofNat 2048), (18878911557, Int.ofNat 512), (18627253317,
    Int.ofNat 512), (18895688773, Int.ofNat 3072), (18611524677, Int.negSucc 511), (14584992837,
    Int.ofNat 1024), (14333334597, Int.ofNat 1024), (18628301893, Int.ofNat 2048), (10306802757,
    Int.negSucc 511), (14601770053, Int.negSucc 7167), (18896737349, Int.negSucc 10239),
    (18896729413, Int.ofNat 1024), (18895619397, Int.negSucc 511), (14601700677, Int.negSucc
    511), (18896667973, Int.ofNat 1024), (18894636357, Int.negSucc 511), (18895684933, Int.ofNat
    1024), (18879956293, Int.ofNat 1024), (10306798917, Int.ofNat 512), (14601766213,
    Int.negSucc 2047), (18896733509, Int.negSucc 4095), (18895557957, Int.negSucc 511),
    (18879829317, Int.negSucc 511), (18894574917, Int.negSucc 511), (18878846277, Int.negSucc
    1023), (18627188037, Int.negSucc 511), (14600656197, Int.ofNat 512), (18895623493, Int.ofNat
    2048), (18611459397, Int.ofNat 512), (14584927557, Int.negSucc 511), (18879894853, Int.ofNat
    1024), (14333269317, Int.negSucc 1023), (18628236613, Int.negSucc 2047), (10306737477,
    Int.ofNat 512), (14601704773, Int.ofNat 3072), (18896672069, Int.ofNat 2048), (18877863237,
    Int.negSucc 511), (18626204997, Int.negSucc 511), (18894640453, Int.negSucc 1023),
    (18610476357, Int.ofNat 512), (14583944517, Int.negSucc 511), (18878911813, Int.ofNat 2048),
    (14332286277, Int.negSucc 511), (18627253573, Int.negSucc 1023), (10305754437, Int.ofNat
    512), (14600721733, Int.ofNat 3072), (18895689029, Int.ofNat 4096), (14316557637,
    Int.negSucc 511), (18611524933, Int.negSucc 1023), (10290025797, Int.ofNat 1024),
    (14584993093, Int.ofNat 1024), (18879960389, Int.negSucc 2047), (10038367557, Int.ofNat
    1024), (14333334853, Int.ofNat 4096), (18628302149, Int.ofNat 4096), (6011835717,
    Int.negSucc 511), (10306803013, Int.negSucc 3071), (14601770309, Int.negSucc 6143),
    (18896737605, Int.negSucc 4095), (18896736853, Int.negSucc 1023), (18895684437, Int.ofNat
    1024), (18879955797, Int.ofNat 1024), (18896733013, Int.ofNat 1024), (18896671573, Int.ofNat
    3072), (18878911317, Int.ofNat 1024), (14600721237, Int.negSucc 1023), (18628301653,
    Int.ofNat 2048), (14601769813, Int.negSucc 4095), (18896737109, Int.negSucc 10239),
    (18895619157, Int.negSucc 2047), (18879890517, Int.negSucc 2047), (18896667733, Int.negSucc
    1023), (18894636117, Int.negSucc 2047), (18878907477, Int.negSucc 2559), (18627249237,
    Int.negSucc 511), (14600717397, Int.ofNat 2048), (18895684693, Int.ofNat 3072),
    (14584988757, Int.ofNat 1536), (18879956053, Int.ofNat 3072), (14333330517, Int.negSucc
    511), (18628297813, Int.negSucc 2047), (14601765973, Int.ofNat 2048), (18896733269,
    Int.ofNat 6144), (18896606293, Int.negSucc 2047), (18878846037, Int.negSucc 2559),
    (18627187797, Int.negSucc 511), (14600655957, Int.ofNat 2048), (18895623253, Int.ofNat
    1024), (18863117397, Int.negSucc 511), (18611459157, Int.negSucc 511), (18879894613,
    Int.ofNat 3072), (18628236373, Int.negSucc 4095), (14601704533, Int.ofNat 6144),
    (18896671829, Int.ofNat 14336), (18877862997, Int.negSucc 2047), (14599672917, Int.ofNat
    2048), (18894640213, Int.ofNat 3072), (14583944277, Int.ofNat 2048), (18878911573, Int.ofNat
    4096), (18627253333, Int.negSucc 4095), (10305754197, Int.negSucc 2047), (14600721493,
    Int.negSucc 2047), (18895688789, Int.ofNat 8192), (18594747477, Int.ofNat 512),
    (14568215637, Int.negSucc 511), (18343089237, Int.ofNat 512), (14316557397, Int.negSucc
    1023), (18611524693, Int.negSucc 1023), (10290025557, Int.ofNat 512), (14584992853,
    Int.ofNat 3072), (14064899157, Int.negSucc 511), (18359866453, Int.negSucc 1023),
    (10038367317, Int.ofNat 512), (14333334613, Int.ofNat 7168), (18628301909, Int.ofNat 12288),
    (10306802773, Int.negSucc 5119), (14601770069, Int.negSucc 24575), (18896737365, Int.negSucc
    28671), (18896663893, Int.negSucc 1023), (18879952213, Int.negSucc 1023), (14601762133,
    Int.ofNat 1024), (18896729429, Int.ofNat 2048), (18895553877, Int.ofNat 1024), (18879825237,
    Int.ofNat 1024), (18894570837, Int.ofNat 2048), (18878842197, Int.ofNat 2560), (18627183957,
    Int.ofNat 512), (14600652117, Int.negSucc 2047), (18895619413, Int.negSucc 5119),
    (14584923477, Int.negSucc 1535), (18879890773, Int.negSucc 4095), (14333265237, Int.ofNat
    512), (14601700693, Int.ofNat 1024), (18896667989, Int.ofNat 2048), (18893587797, Int.ofNat
    1024), (18877859157, Int.ofNat 1536), (18626200917, Int.ofNat 512), (14599669077,
    Int.negSucc 2047), (18894636373, Int.negSucc 4095), (14583940437, Int.negSucc 2047),
    (18878907733, Int.negSucc 5119), (18627249493, Int.ofNat 1024), (10305750357, Int.ofNat
    1024), (14600717653, Int.ofNat 4096), (18895684949, Int.ofNat 4096), (10290021717, Int.ofNat
    512), (14584989013, Int.ofNat 5120), (18879956309, Int.ofNat 8192), (18359862613, Int.ofNat
    1024), (10038363477, Int.negSucc 511), (14333330773, Int.negSucc 1023), (18628298069,
    Int.negSucc 4095), (10306798933, Int.negSucc 1023), (14601766229, Int.negSucc 4095),
    (18896733525, Int.negSucc 4095), (18878780757, Int.ofNat 1536), (18627122517, Int.ofNat
    512), (14600590677, Int.negSucc 1023), (18895557973, Int.negSucc 2047), (18863052117,
    Int.ofNat 512), (18611393877, Int.ofNat 512), (18879829333, Int.negSucc 3071), (18628171093,
    Int.ofNat 2048), (14601639253, Int.negSucc 1023), (18896606549, Int.negSucc 2047),
    (18877797717, Int.ofNat 2560), (18626139477, Int.ofNat 512), (14599607637, Int.negSucc
    2047), (18894574933, Int.negSucc 4095), (18862069077, Int.ofNat 512), (18610410837,
    Int.ofNat 512), (14583878997, Int.negSucc 2559), (18878846293, Int.negSucc 9215),
    (14332220757, Int.negSucc 511), (18627188053, Int.ofNat 1024), (10305688917, Int.ofNat
    2048), (14600656213, Int.ofNat 6144), (18895623509, Int.ofNat 4096), (18594682197,
    Int.negSucc 511), (18863117653, Int.negSucc 1023), (18343023957, Int.negSucc 511),
    (14316492117, Int.ofNat 512), (10289960277, Int.negSucc 511), (14584927573, Int.ofNat 1024),
    (18879894869, Int.ofNat 8192), (14064833877, Int.ofNat 512), (18359801173, Int.ofNat 1024),
    (10038302037, Int.negSucc 511), (14333269333, Int.negSucc 5119), (18628236629, Int.negSucc
    8191), (10306737493, Int.ofNat 2048), (14601704789, Int.ofNat 8192), (18896672085, Int.ofNat
    8192), (18876814677, Int.ofNat 1024), (14598624597, Int.negSucc 1023), (18893591893,
    Int.negSucc 2047), (14582895957, Int.negSucc 2047), (18877863253, Int.negSucc 4095),
    (18626205013, Int.ofNat 2048), (10304705877, Int.ofNat 2048), (14599673173, Int.ofNat 6144),
    (18894640469, Int.ofNat 4096), (18593699157, Int.negSucc 511), (14567167317, Int.ofNat 512),
    (18342040917, Int.negSucc 511), (14315509077, Int.ofNat 1024), (18610476373, Int.ofNat
    1024), (10288977237, Int.ofNat 512), (14583944533, Int.ofNat 3072), (18878911829, Int.ofNat
    8192), (14063850837, Int.ofNat 512), (18358818133, Int.ofNat 2048), (10037318997,
    Int.negSucc 511), (14332286293, Int.negSucc 5119), (18627253589, Int.negSucc 12287),
    (6010787157, Int.negSucc 1023), (10305754453, Int.negSucc 3071), (18895689045, Int.ofNat
    4096), (14299780437, Int.ofNat 512), (18594747733, Int.ofNat 1024), (10273248597,
    Int.negSucc 511), (14568215893, Int.negSucc 1023), (14048122197, Int.ofNat 512),
    (18343089493, Int.ofNat 1024), (10021590357, Int.negSucc 1023), (14316557653, Int.negSucc
    3071), (18611524949, Int.negSucc 2047), (5995058517, Int.ofNat 512), (10290025813, Int.ofNat
    2048), (14584993109, Int.negSucc 2047), (18879960405, Int.negSucc 8191), (9769932117,
    Int.negSucc 511), (14064899413, Int.negSucc 3071), (18359866709, Int.negSucc 4095),
    (5743400277, Int.ofNat 512), (10038367573, Int.ofNat 4096), (14333334869, Int.ofNat 14336),
    (18628302165, Int.ofNat 16384), (6011835733, Int.negSucc 1023), (10306803029, Int.negSucc
    6143), (14601770325, Int.negSucc 12287), (18896737621, Int.negSucc 8191)],
  [(18896737588, Int.negSucc 511), (18896737348, Int.negSucc 1023), (18896672068, Int.ofNat 1024),
    (18895689028, Int.ofNat 1024), (18879960388, Int.ofNat 1024), (18628302148, Int.ofNat 1024),
    (14601770308, Int.negSucc 1023), (18896737604, Int.negSucc 4095), (18879960148, Int.ofNat
    1024), (18628301908, Int.ofNat 1024), (18896737364, Int.negSucc 2047), (18896733524,
    Int.ofNat 3072), (18879894868, Int.negSucc 1023), (18628236628, Int.negSucc 1023),
    (18896672084, Int.ofNat 2048), (18878911828, Int.negSucc 1023), (18627253588, Int.negSucc
    1023), (18895689044, Int.ofNat 2048), (18863183188, Int.negSucc 511), (14584993108,
    Int.ofNat 1024), (18879960404, Int.ofNat 6144), (18359866708, Int.negSucc 511),
    (14333334868, Int.ofNat 1024), (18628302164, Int.ofNat 5120), (14601770324, Int.negSucc
    5119), (18896737620, Int.negSucc 10239), (18896737333, Int.ofNat 1024), (18896672053,
    Int.negSucc 1023), (18895689013, Int.negSucc 1023), (18879960373, Int.ofNat 512),
    (14601770293, Int.ofNat 512), (18896737589, Int.ofNat 1024), (18896732997, Int.ofNat 512),
    (18879959877, Int.ofNat 512), (14601769797, Int.negSucc 511), (18896667717, Int.negSucc
    511), (18895684677, Int.negSucc 511), (18628297797, Int.negSucc 511), (14601765957,
    Int.ofNat 1024), (18896733253, Int.ofNat 1024), (18879894597, Int.negSucc 511),
    (14601704517, Int.ofNat 512), (18896671813, Int.negSucc 1023), (18878911557, Int.negSucc
    511), (14600721477, Int.ofNat 512), (18895688773, Int.ofNat 1024), (18611524677, Int.negSucc
    511), (14584992837, Int.ofNat 1024), (18879960133, Int.ofNat 2048), (14333334597, Int.ofNat
    512), (18628301893, Int.negSucc 1023), (10306802757, Int.negSucc 1023), (18896737349,
    Int.ofNat 2048), (18628232517, Int.ofNat 512), (14601700677, Int.negSucc 511), (18627249477,
    Int.ofNat 512), (14600717637, Int.negSucc 511), (14333330757, Int.negSucc 511),
    (18628298053, Int.negSucc 1023), (10306798917, Int.ofNat 512), (14601766213, Int.ofNat
    1024), (18896606533, Int.ofNat 1024), (18611459397, Int.ofNat 512), (14584927557,
    Int.negSucc 511), (18879894853, Int.negSucc 1023), (14333269317, Int.negSucc 511),
    (18628236613, Int.ofNat 1024), (10306737477, Int.ofNat 512), (14601704773, Int.negSucc
    2047), (18896672069, Int.negSucc 4095), (18894640453, Int.negSucc 1023), (18610476357,
    Int.ofNat 512), (14583944517, Int.negSucc 511), (18878911813, Int.negSucc 1023),
    (14332286277, Int.negSucc 511), (18627253573, Int.ofNat 1024), (10305754437, Int.ofNat 512),
    (18863183173, Int.negSucc 1023), (14316557637, Int.negSucc 511), (18611524933, Int.negSucc
    2047), (10290025797, Int.ofNat 512), (14584993093, Int.ofNat 3072), (18879960389, Int.ofNat
    6144), (10038367557, Int.ofNat 512), (14333334853, Int.ofNat 1024), (6011835717, Int.negSucc
    511), (14601770309, Int.ofNat 2048), (18879955797, Int.negSucc 511), (18628297557,
    Int.negSucc 511), (18896733013, Int.ofNat 1024), (18896671573, Int.negSucc 1023),
    (18863182677, Int.negSucc 511), (18611524437, Int.negSucc 511), (14584992597, Int.ofNat
    512), (18879959893, Int.ofNat 1024), (14333334357, Int.ofNat 512), (18628301653, Int.ofNat
    1024), (18896737109, Int.ofNat 2048), (18879890517, Int.ofNat 512), (18628232277, Int.ofNat
    512), (18896667733, Int.negSucc 1023), (18878907477, Int.ofNat 512), (18627249237, Int.ofNat
    512), (18895684693, Int.negSucc 1023), (18611520597, Int.ofNat 512), (14584988757,
    Int.negSucc 1023), (18879956053, Int.negSucc 1023), (18359862357, Int.ofNat 512),
    (14333330517, Int.negSucc 1023), (18628297813, Int.negSucc 4095), (14601765973, Int.ofNat
    2048), (18896733269, Int.ofNat 4096), (18896606293, Int.ofNat 1024), (18895623253, Int.ofNat
    1024), (18863117397, Int.ofNat 512), (18611459157, Int.ofNat 512), (14584927317, Int.negSucc
    511), (18879894613, Int.negSucc 2047), (14333269077, Int.negSucc 511), (18628236373,
    Int.ofNat 1024), (14601704533, Int.negSucc 2047), (18896671829, Int.negSucc 6143),
    (18862134357, Int.ofNat 512), (18610476117, Int.ofNat 512), (14583944277, Int.negSucc 511),
    (18878911573, Int.negSucc 2047), (14332286037, Int.negSucc 511), (18627253333, Int.negSucc
    2047), (18895688789, Int.negSucc 2047), (18594747477, Int.ofNat 512), (14568215637,
    Int.negSucc 1023), (18863182933, Int.negSucc 3071), (18343089237, Int.ofNat 512),
    (14316557397, Int.negSucc 1535), (18611524693, Int.negSucc 4095), (10290025557, Int.ofNat
    1024), (14584992853, Int.ofNat 4096), (18879960149, Int.ofNat 8192), (14064899157,
    Int.negSucc 511), (18359866453, Int.negSucc 1023), (10038367317, Int.ofNat 1024),
    (14333334613, Int.ofNat 4096), (18628301909, Int.ofNat 4096), (14601770069, Int.ofNat 2048),
    (18896737365, Int.ofNat 4096), (18611455317, Int.negSucc 511), (14584923477, Int.ofNat 512),
    (18359797077, Int.negSucc 511), (14333265237, Int.ofNat 512), (18628232533, Int.ofNat 3072),
    (14601700693, Int.negSucc 1023), (18896667989, Int.negSucc 2047), (18610472277, Int.negSucc
    511), (14583940437, Int.ofNat 512), (18358814037, Int.negSucc 511), (14332282197, Int.ofNat
    512), (18627249493, Int.ofNat 3072), (14600717653, Int.negSucc 1023), (18895684949,
    Int.negSucc 5119), (14316553557, Int.ofNat 512), (18611520853, Int.ofNat 1024),
    (10290021717, Int.negSucc 511), (14584989013, Int.negSucc 1023), (18879956309, Int.negSucc
    3071), (14064895317, Int.ofNat 512), (18359862613, Int.ofNat 1024), (10038363477,
    Int.negSucc 511), (14333330773, Int.negSucc 4095), (18628298069, Int.negSucc 6143),
    (10306798933, Int.ofNat 1024), (14601766229, Int.ofNat 4096), (18896733525, Int.ofNat 7168),
    (18879829333, Int.ofNat 1024), (18628171093, Int.negSucc 2047), (14601639253, Int.ofNat
    1024), (18896606549, Int.ofNat 2048), (18878846293, Int.ofNat 2048), (18627188053,
    Int.negSucc 1023), (14600656213, Int.ofNat 1024), (18895623509, Int.ofNat 2048),
    (18594682197, Int.negSucc 511), (14568150357, Int.ofNat 512), (18863117653, Int.ofNat 2048),
    (18343023957, Int.negSucc 511), (14316492117, Int.ofNat 1024), (18611459413, Int.ofNat
    3072), (10289960277, Int.negSucc 511), (14584927573, Int.negSucc 3071), (18879894869,
    Int.negSucc 8191), (14064833877, Int.ofNat 512), (18359801173, Int.ofNat 1024),
    (10038302037, Int.negSucc 511), (18628236629, Int.ofNat 2048), (10306737493, Int.negSucc
    1023), (14601704789, Int.negSucc 4095), (18896672085, Int.negSucc 4095), (18877863253,
    Int.ofNat 1024), (18626205013, Int.ofNat 1024), (18593699157, Int.negSucc 511),
    (14567167317, Int.ofNat 512), (18862134613, Int.ofNat 2048), (18342040917, Int.negSucc 511),
    (14315509077, Int.ofNat 1024), (18610476373, Int.ofNat 3072), (10288977237, Int.negSucc
    511), (14583944533, Int.negSucc 3071), (18878911829, Int.negSucc 11263), (14063850837,
    Int.ofNat 512), (18358818133, Int.ofNat 1024), (10037318997, Int.negSucc 511), (14332286293,
    Int.negSucc 3071), (18627253589, Int.negSucc 4095), (14600721749, Int.ofNat 3072),
    (18895689045, Int.ofNat 6144), (18846405973, Int.ofNat 512), (14299780437, Int.ofNat 512),
    (18594747733, Int.ofNat 1024), (10273248597, Int.negSucc 511), (14568215893, Int.negSucc
    3583), (18863183189, Int.negSucc 9215), (14048122197, Int.ofNat 512), (18343089493,
    Int.ofNat 1536), (10021590357, Int.negSucc 1023), (14316557653, Int.negSucc 5119),
    (18611524949, Int.negSucc 9215), (5995058517, Int.ofNat 512), (10290025813, Int.ofNat 3072),
    (14584993109, Int.ofNat 14336), (18879960405, Int.ofNat 23552), (9769932117, Int.negSucc
    511), (14064899413, Int.negSucc 2559), (18359866709, Int.negSucc 3071), (5743400277,
    Int.ofNat 512), (10038367573, Int.ofNat 3072), (14333334869, Int.ofNat 9216), (18628302165,
    Int.ofNat 10240), (14601770325, Int.negSucc 3071), (18896737621, Int.negSucc 6143)],
  [(18896737588, Int.negSucc 511), (18896672068, Int.ofNat 512), (18879960388, Int.ofNat 1024),
    (18628302148, Int.ofNat 512), (14601770308, Int.negSucc 511), (18896737604, Int.ofNat 1024),
    (18628298068, Int.ofNat 1024), (18896733524, Int.negSucc 1023), (18879894868, Int.negSucc
    511), (18628236628, Int.negSucc 511), (18896672084, Int.negSucc 2047), (18863183188,
    Int.negSucc 511), (18611524948, Int.ofNat 512), (14584993108, Int.ofNat 512), (18879960404,
    Int.negSucc 2047), (14333334868, Int.negSucc 511), (18628302164, Int.negSucc 1023),
    (14601770324, Int.ofNat 3072), (18896737620, Int.ofNat 6144), (18895689013, Int.ofNat 512),
    (18879960373, Int.ofNat 512), (18896737589, Int.negSucc 2047), (18896733253, Int.negSucc
    1535), (18879960133, Int.negSucc 511), (14601770053, Int.ofNat 1536), (18896737349,
    Int.ofNat 3072), (18895684933, Int.ofNat 1536), (18628298053, Int.ofNat 1536), (18896733509,
    Int.negSucc 2047), (18895623493, Int.negSucc 511), (18879894853, Int.negSucc 511),
    (18896672069, Int.ofNat 2048), (18878911813, Int.negSucc 511), (18627253573, Int.negSucc
    511), (14600721733, Int.negSucc 1023), (18895689029, Int.negSucc 4095), (18863183173,
    Int.negSucc 1023), (14584993093, Int.ofNat 512), (18879960389, Int.ofNat 4096),
    (14333334853, Int.negSucc 1535), (18628302149, Int.negSucc 1023), (18896737605, Int.ofNat
    4096), (18879956053, Int.ofNat 1536), (18628297813, Int.ofNat 1536), (18879894613,
    Int.negSucc 1023), (18863182933, Int.ofNat 512), (18611524693, Int.ofNat 1536),
    (14584992853, Int.negSucc 511), (18879960149, Int.negSucc 1023), (14333334613, Int.negSucc
    1535), (18628301909, Int.negSucc 3071), (18878907733, Int.negSucc 1535), (18627249493,
    Int.negSucc 2559), (18895684949, Int.ofNat 1024), (18611520853, Int.negSucc 2559),
    (18879956309, Int.ofNat 3072), (18359862613, Int.negSucc 1535), (18628298069, Int.ofNat
    3072), (18896733525, Int.ofNat 1024), (18878846293, Int.ofNat 1536), (18627188053, Int.ofNat
    512), (18895623509, Int.ofNat 2048), (18863117653, Int.ofNat 512), (18611459413, Int.ofNat
    1536), (18879894869, Int.negSucc 3071), (18628236629, Int.negSucc 2047), (18896672085,
    Int.negSucc 4095), (18610476373, Int.negSucc 2047), (18878911829, Int.ofNat 3072),
    (14332286293, Int.ofNat 2048), (18627253589, Int.ofNat 4096), (14600721749, Int.negSucc
    3071), (18895689045, Int.negSucc 6143), (18846405973, Int.ofNat 512), (18594747733,
    Int.negSucc 1023), (14568215893, Int.negSucc 511), (18863183189, Int.negSucc 1023),
    (18343089493, Int.negSucc 1535), (14316557653, Int.ofNat 1024), (18611524949, Int.ofNat
    3072), (18879960405, Int.negSucc 3071), (14064899413, Int.ofNat 1536), (18359866709,
    Int.ofNat 3072), (14333334869, Int.negSucc 1023), (18628302165, Int.negSucc 2047),
    (14601770325, Int.ofNat 3072), (18896737621, Int.ofNat 6144)],
  [(18628302148, Int.ofNat 1024), (18628298068, Int.negSucc 1023), (18359866708, Int.negSucc 1023),
    (14333334868, Int.ofNat 1024), (18628302164, Int.ofNat 2048), (18896737333, Int.negSucc
    1023), (18895689013, Int.ofNat 512), (18628302133, Int.ofNat 1024), (14601770293,
    Int.negSucc 511), (18896737589, Int.negSucc 3071), (18896733253, Int.ofNat 512),
    (18879960133, Int.ofNat 1536), (18628301893, Int.ofNat 2048), (14601770053, Int.negSucc
    511), (18896737349, Int.negSucc 1023), (18895684933, Int.negSucc 511), (18628298053,
    Int.negSucc 511), (18896733509, Int.ofNat 2048), (18878911813, Int.negSucc 511),
    (18627253573, Int.negSucc 2047), (14600721733, Int.ofNat 512), (18895689029, Int.negSucc
    1023), (18611524933, Int.negSucc 2559), (14584993093, Int.ofNat 1024), (18879960389,
    Int.ofNat 4096), (18359866693, Int.negSucc 2047), (14333334853, Int.ofNat 1536),
    (18628302149, Int.ofNat 10240), (14601770309, Int.negSucc 4095), (18896737605, Int.negSucc
    4095), (18879956053, Int.negSucc 511), (18628297813, Int.negSucc 511), (18896733269,
    Int.negSucc 2047), (18863182933, Int.negSucc 511), (18611524693, Int.negSucc 511),
    (14584992853, Int.ofNat 512), (18879960149, Int.ofNat 4096), (18359866453, Int.negSucc
    1023), (14333334613, Int.ofNat 512), (14601770069, Int.ofNat 2048), (18896737365, Int.ofNat
    4096), (18878907733, Int.ofNat 512), (18627249493, Int.ofNat 1536), (18895684949, Int.ofNat
    2048), (18611520853, Int.ofNat 1536), (18879956309, Int.negSucc 2047), (18359862613,
    Int.ofNat 512), (18628298069, Int.negSucc 3071), (18896733525, Int.negSucc 4095),
    (18896672085, Int.negSucc 3071), (18610476373, Int.ofNat 512), (14583944533, Int.negSucc
    511), (18878911829, Int.negSucc 1023), (18358818133, Int.ofNat 1536), (14332286293,
    Int.negSucc 1535), (18627253589, Int.negSucc 1023), (14600721749, Int.negSucc 2047),
    (18895689045, Int.negSucc 4095), (18594747733, Int.ofNat 512), (14568215893, Int.negSucc
    511), (18863183189, Int.negSucc 1023), (18343089493, Int.ofNat 1536), (14316557653,
    Int.negSucc 1535), (18611524949, Int.negSucc 8191), (14584993109, Int.ofNat 5120),
    (18879960405, Int.ofNat 10240), (18091431253, Int.ofNat 1024), (14064899413, Int.negSucc
    1023), (18359866709, Int.negSucc 6143), (14333334869, Int.ofNat 4096), (18628302165,
    Int.ofNat 1024), (14601770325, Int.ofNat 7168), (18896737621, Int.ofNat 14336)],
  [(18896672068, Int.negSucc 1535), (18628302148, Int.negSucc 1535), (14601770308, Int.ofNat 1536),
    (18896737604, Int.ofNat 3072), (18879894868, Int.ofNat 1536), (18628236628, Int.ofNat 1536),
    (18611524948, Int.ofNat 1536), (14584993108, Int.negSucc 1535), (18879960404, Int.negSucc
    3071), (18359866708, Int.ofNat 1536), (14333334868, Int.negSucc 1535), (18628302164,
    Int.negSucc 3071), (18895623493, Int.ofNat 1536), (18879894853, Int.ofNat 1536),
    (18896672069, Int.negSucc 2047), (18627253573, Int.ofNat 1536), (14600721733, Int.negSucc
    1535), (18895689029, Int.negSucc 3071), (18611524933, Int.ofNat 1536), (14584993093,
    Int.negSucc 1535), (18879960389, Int.negSucc 3071), (18628302149, Int.negSucc 2047),
    (14601770309, Int.ofNat 2048), (18896737605, Int.ofNat 4096), (18879894613, Int.ofNat 1024),
    (18896671829, Int.ofNat 2048), (18611524693, Int.ofNat 1024), (14584992853, Int.negSucc
    1023), (18879960149, Int.negSucc 2047), (18628301909, Int.ofNat 2048), (14601770069,
    Int.negSucc 2047), (18896737365, Int.negSucc 4095), (18878846293, Int.negSucc 2559),
    (18627188053, Int.negSucc 1535), (18895623509, Int.negSucc 2047), (18863117653, Int.negSucc
    1535), (18611459413, Int.negSucc 2559), (18879894869, Int.ofNat 3072), (18896672085,
    Int.ofNat 7168), (18610476373, Int.negSucc 2559), (14583944533, Int.ofNat 2560),
    (18878911829, Int.ofNat 5120), (18358818133, Int.negSucc 1535), (14332286293, Int.ofNat
    1536), (18627253589, Int.ofNat 1024), (14600721749, Int.ofNat 2048), (18895689045, Int.ofNat
    4096), (18594747733, Int.negSucc 1535), (14568215893, Int.ofNat 1536), (18863183189,
    Int.ofNat 3072), (18343089493, Int.negSucc 2559), (14316557653, Int.ofNat 2560),
    (18611524949, Int.ofNat 8192), (14584993109, Int.negSucc 3071), (18879960405, Int.negSucc
    6143), (18628302165, Int.ofNat 7168), (14601770325, Int.negSucc 7167), (18896737621,
    Int.negSucc 14335)]
]

/-- Expanded label coefficients for slot 2. -/
@[expose] def sdTraceLabel213Data2 : List LinComb :=
  sdTraceLabel213Packed2.map fun b => b.map fun (c, a) =>
    (List.ofFn (fun j : Fin 9 => (Int.ofNat (c / 16 ^ j.val % 16)) - 4), [a])

private theorem label_slot2_block0 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (0 * 12)).take 12) =
      sdTraceLabel213Data2.getD 0 [] := by
  decide +kernel

private theorem label_slot2_block1 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (1 * 12)).take 12) =
      sdTraceLabel213Data2.getD 1 [] := by
  decide +kernel

private theorem label_slot2_block2 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (2 * 12)).take 12) =
      sdTraceLabel213Data2.getD 2 [] := by
  decide +kernel

private theorem label_slot2_block3 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (3 * 12)).take 12) =
      sdTraceLabel213Data2.getD 3 [] := by
  decide +kernel

private theorem label_slot2_block4 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (4 * 12)).take 12) =
      sdTraceLabel213Data2.getD 4 [] := by
  decide +kernel

private theorem label_slot2_block5 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (5 * 12)).take 12) =
      sdTraceLabel213Data2.getD 5 [] := by
  decide +kernel

private theorem label_slot2_block6 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (6 * 12)).take 12) =
      sdTraceLabel213Data2.getD 6 [] := by
  decide +kernel

private theorem label_slot2_block7 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (7 * 12)).take 12) =
      sdTraceLabel213Data2.getD 7 [] := by
  decide +kernel

private theorem label_slot2_block8 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (8 * 12)).take 12) =
      sdTraceLabel213Data2.getD 8 [] := by
  decide +kernel

private theorem label_slot2_block9 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (9 * 12)).take 12) =
      sdTraceLabel213Data2.getD 9 [] := by
  decide +kernel

private theorem label_slot2_block10 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (10 * 12)).take 12) =
      sdTraceLabel213Data2.getD 10 [] := by
  decide +kernel

private theorem label_slot2_block11 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (11 * 12)).take 12) =
      sdTraceLabel213Data2.getD 11 [] := by
  decide +kernel

private theorem label_slot2_block12 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (12 * 12)).take 12) =
      sdTraceLabel213Data2.getD 12 [] := by
  decide +kernel

private theorem label_slot2_block13 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (13 * 12)).take 12) =
      sdTraceLabel213Data2.getD 13 [] := by
  decide +kernel

private theorem label_slot2_block14 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (14 * 12)).take 12) =
      sdTraceLabel213Data2.getD 14 [] := by
  decide +kernel

private theorem label_slot2_block15 :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (15 * 12)).take 12) =
      sdTraceLabel213Data2.getD 15 [] := by
  decide +kernel

/-- Exact substitution check for every label block in slot 2. -/
theorem sdTraceLabelBlockFast_eq_label213_2 (b : Fin 16) :
    sdTraceLabelBlockFast 2 2 ((sdTraceGram213Collapsed2.drop (b.val * 12)).take 12) =
      sdTraceLabel213Data2.getD b.val [] := by
  fin_cases b
  · exact label_slot2_block0
  · exact label_slot2_block1
  · exact label_slot2_block2
  · exact label_slot2_block3
  · exact label_slot2_block4
  · exact label_slot2_block5
  · exact label_slot2_block6
  · exact label_slot2_block7
  · exact label_slot2_block8
  · exact label_slot2_block9
  · exact label_slot2_block10
  · exact label_slot2_block11
  · exact label_slot2_block12
  · exact label_slot2_block13
  · exact label_slot2_block14
  · exact label_slot2_block15

end QED.ThreeLoopD.SetDTrace

end
