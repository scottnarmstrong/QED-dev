/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelFast
public import QED.ThreeLoopD.SetDTraceCov123Gram3

/-!
# Laurent label expansions for ordering 123, insertion slot 3

The collapsed Gram terms and their coefficient blocks are certified by
kernel computation. Each block contains at most twelve Gram terms.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- Sorted, combined Gram terms for slot 3. -/
@[expose] def sdTraceGram123Collapsed3 : LinComb := [
  ([Int.ofNat 0, Int.ofNat 14], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 36], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 36, Int.ofNat 38], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 16], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 36], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 36, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 36], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 36], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 36, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 36, Int.ofNat 37], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37], [Int.negSucc 383]),
  ([Int.ofNat 1, Int.ofNat 3], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 36], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 36, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 4], [Int.negSucc 1023]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 36], [Int.negSucc 1023]),
  ([Int.ofNat 1, Int.ofNat 5], [Int.ofNat 1024]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 36], [Int.ofNat 1024]),
  ([Int.ofNat 1, Int.ofNat 25], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 26], [Int.ofNat 768]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 36, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 27], [Int.negSucc 2303]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 36], [Int.negSucc 2303]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 36, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 3], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 36], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 36, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 49], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 4], [Int.ofNat 1024]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 36], [Int.ofNat 1024]),
  ([Int.ofNat 2, Int.ofNat 5], [Int.negSucc 1023]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 36], [Int.negSucc 1023]),
  ([Int.ofNat 2, Int.ofNat 14], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 15], [Int.negSucc 2303]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 36], [Int.negSucc 2303]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 36, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16], [Int.ofNat 768]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 36, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 3], [Int.negSucc 2303]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16, Int.ofNat 36], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27, Int.ofNat 36], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15, Int.ofNat 36], [Int.ofNat 1536]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26, Int.ofNat 36], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 13], [Int.negSucc 1279]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 36], [Int.negSucc 1279]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 36, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 2815]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27, Int.ofNat 36], [Int.negSucc 2815]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 36], [Int.negSucc 2303]),
  ([Int.ofNat 3, Int.ofNat 36, Int.ofNat 49], [Int.negSucc 1279]),
  ([Int.ofNat 3, Int.ofNat 49], [Int.negSucc 1279]),
  ([Int.ofNat 4], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 13], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 36, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27, Int.ofNat 36], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 36, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 5], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 13], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 36, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26, Int.ofNat 36], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25, Int.ofNat 36], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 36], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 36, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 14], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 36], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 15], [Int.negSucc 3071]),
  ([Int.ofNat 15, Int.ofNat 36], [Int.negSucc 3071]),
  ([Int.ofNat 15, Int.ofNat 36, Int.ofNat 38], [Int.negSucc 1151]),
  ([Int.ofNat 15, Int.ofNat 38], [Int.negSucc 1151]),
  ([Int.ofNat 16], [Int.ofNat 1536]),
  ([Int.ofNat 16, Int.ofNat 36], [Int.ofNat 1536]),
  ([Int.ofNat 16, Int.ofNat 36, Int.ofNat 37], [Int.ofNat 384]),
  ([Int.ofNat 16, Int.ofNat 37], [Int.ofNat 384]),
  ([Int.ofNat 25], [Int.ofNat 384]),
  ([Int.ofNat 25, Int.ofNat 36], [Int.ofNat 384]),
  ([Int.ofNat 25, Int.ofNat 36, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 25, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 26], [Int.ofNat 1536]),
  ([Int.ofNat 26, Int.ofNat 36], [Int.ofNat 1536]),
  ([Int.ofNat 26, Int.ofNat 36, Int.ofNat 38], [Int.ofNat 384]),
  ([Int.ofNat 26, Int.ofNat 38], [Int.ofNat 384]),
  ([Int.ofNat 27], [Int.negSucc 3071]),
  ([Int.ofNat 27, Int.ofNat 36], [Int.negSucc 3071]),
  ([Int.ofNat 27, Int.ofNat 36, Int.ofNat 37], [Int.negSucc 1151]),
  ([Int.ofNat 27, Int.ofNat 37], [Int.negSucc 1151])
]

/-- The blockwise contractions merge to the stated Gram terms. -/
theorem sdTraceGram123Collapsed_eq_3 :
    LinComb.sumTree 14 sdTraceGram123Data3 = sdTraceGram123Collapsed3 := by
  decide +kernel

/-- Packed input labels for slot 3, before dividing by 16. -/
@[expose] def sdTraceLabel123Packed3 : List (List (ℕ × ℤ)) := [
  [(59951387, Int.ofNat 1024), (59947299, Int.negSucc 511), (59689251, Int.negSucc 1023),
    (57854243, Int.negSucc 511), (43174179, Int.ofNat 512), (59951395, Int.ofNat 1024),
    (59918620, Int.negSucc 511), (59689244, Int.negSucc 1023), (43174172, Int.ofNat 512),
    (59951388, Int.ofNat 4096), (59950820, Int.ofNat 1536), (59689188, Int.ofNat 1536),
    (43174116, Int.negSucc 1535), (59951332, Int.negSucc 3071), (59918116, Int.negSucc 1535),
    (57853732, Int.negSucc 1535), (59950884, Int.ofNat 5120), (59914532, Int.ofNat 512),
    (59685156, Int.ofNat 512), (59947300, Int.negSucc 3071), (59656484, Int.negSucc 1023),
    (43141412, Int.ofNat 1024), (59918628, Int.ofNat 2048), (59427108, Int.ofNat 1024),
    (57592100, Int.negSucc 1023), (42912036, Int.negSucc 1023), (41077028, Int.ofNat 1024),
    (57854244, Int.ofNat 2048), (43174180, Int.negSucc 2047), (59951396, Int.negSucc 4095)],
  [(59947299, Int.ofNat 1536), (57854243, Int.ofNat 1536), (43174179, Int.negSucc 1535), (59951395,
    Int.negSucc 3071), (59951324, Int.ofNat 1024), (59918620, Int.negSucc 511), (57854236,
    Int.negSucc 1023), (43174172, Int.ofNat 512), (59951388, Int.ofNat 4096), (59950820,
    Int.negSucc 511), (59689188, Int.negSucc 511), (57854180, Int.negSucc 1023), (43174116,
    Int.ofNat 512), (59951332, Int.ofNat 1024), (59918116, Int.ofNat 512), (57853732, Int.ofNat
    512), (59950884, Int.negSucc 3071), (59914532, Int.negSucc 1535), (59685156, Int.negSucc
    1535), (59947300, Int.ofNat 5120), (57821476, Int.negSucc 1023), (43141412, Int.ofNat 1024),
    (59918628, Int.ofNat 2048), (57592100, Int.negSucc 1023), (42912036, Int.ofNat 1024),
    (59689252, Int.ofNat 2048), (55757092, Int.ofNat 1024), (41077028, Int.negSucc 1023),
    (43174180, Int.negSucc 2047), (59951396, Int.negSucc 4095)],
  [(59951394, Int.ofNat 4096), (59951323, Int.ofNat 512), (59918619, Int.ofNat 1024), (57854235,
    Int.negSucc 511), (43174171, Int.negSucc 511), (59951387, Int.negSucc 1023), (59689187,
    Int.negSucc 511), (57854179, Int.negSucc 511), (59951331, Int.negSucc 4095), (59950883,
    Int.negSucc 8191), (59947299, Int.ofNat 4096), (59656483, Int.negSucc 1023), (57821475,
    Int.negSucc 1023), (57592099, Int.ofNat 512), (42912035, Int.ofNat 512), (59689251,
    Int.ofNat 1024), (55757091, Int.ofNat 512), (41077027, Int.ofNat 512), (57854243, Int.ofNat
    1024), (59951395, Int.ofNat 8192), (59950812, Int.negSucc 511), (59951324, Int.ofNat 1024),
    (59918108, Int.negSucc 1023), (57853724, Int.ofNat 512), (43173660, Int.ofNat 512),
    (59950876, Int.ofNat 1024), (59918620, Int.ofNat 2048), (57854236, Int.negSucc 1023),
    (43174172, Int.negSucc 1023), (59951388, Int.negSucc 2047), (59688676, Int.ofNat 512),
    (57853668, Int.ofNat 512), (59950820, Int.ofNat 4096), (59689188, Int.negSucc 1023),
    (57854180, Int.negSucc 1023), (59951332, Int.negSucc 8191), (59950372, Int.ofNat 4096),
    (59946788, Int.negSucc 4095), (59655972, Int.ofNat 1024), (57820964, Int.ofNat 1024),
    (57591588, Int.negSucc 511), (42911524, Int.negSucc 511), (59688740, Int.negSucc 1023),
    (55756580, Int.negSucc 511), (41076516, Int.negSucc 511), (57853732, Int.negSucc 1023),
    (59950884, Int.negSucc 8191), (59947300, Int.ofNat 8192), (59656484, Int.negSucc 2047),
    (57821476, Int.negSucc 2047), (57592100, Int.ofNat 1024), (42912036, Int.ofNat 1024),
    (59689252, Int.ofNat 2048), (55757092, Int.ofNat 1024), (41077028, Int.ofNat 1024),
    (57854244, Int.ofNat 2048)],
  [(59947298, Int.ofNat 512), (57854242, Int.ofNat 512), (43174178, Int.negSucc 511), (59951394,
    Int.negSucc 1023), (59951323, Int.negSucc 511), (59918619, Int.ofNat 512), (57854235,
    Int.ofNat 512), (59951387, Int.negSucc 4095), (59950819, Int.ofNat 512), (57854179,
    Int.ofNat 512), (43174115, Int.negSucc 511), (59951331, Int.negSucc 1023), (59946787,
    Int.negSucc 511), (59918115, Int.negSucc 511), (57853731, Int.negSucc 1023), (43173667,
    Int.ofNat 512), (59950883, Int.ofNat 5120), (59914531, Int.negSucc 511), (59685155,
    Int.negSucc 511), (59947299, Int.negSucc 7167), (57821475, Int.negSucc 1023), (43141411,
    Int.ofNat 1024), (59918627, Int.ofNat 2048), (57592099, Int.negSucc 511), (42912035,
    Int.ofNat 512), (59689251, Int.ofNat 1024), (55757091, Int.negSucc 511), (41077027,
    Int.ofNat 512), (57854243, Int.negSucc 2047), (43174179, Int.ofNat 3072), (59951395,
    Int.ofNat 6144), (59950812, Int.ofNat 512), (59918556, Int.ofNat 1024), (43174108,
    Int.negSucc 1023), (59951324, Int.negSucc 3071), (59918108, Int.negSucc 511), (57853724,
    Int.negSucc 511), (59950876, Int.ofNat 4096), (59914524, Int.negSucc 1023), (43170076,
    Int.ofNat 1024), (59947292, Int.ofNat 2048), (59918620, Int.ofNat 3072), (57854236,
    Int.ofNat 1024), (43174172, Int.negSucc 2047), (59951388, Int.negSucc 12287), (59950308,
    Int.negSucc 511), (57853668, Int.negSucc 511), (43173604, Int.ofNat 512), (59950820,
    Int.ofNat 2048), (59656420, Int.negSucc 1023), (57821412, Int.negSucc 1023), (42911972,
    Int.ofNat 1024), (59689188, Int.ofNat 2048), (41076964, Int.ofNat 1024), (57854180,
    Int.ofNat 3072), (43174116, Int.negSucc 1023), (59951332, Int.negSucc 2047), (59917604,
    Int.ofNat 512), (57853220, Int.ofNat 512), (59950372, Int.negSucc 4095), (59914020,
    Int.ofNat 512), (59684644, Int.ofNat 512), (59946788, Int.ofNat 8192), (57820964, Int.ofNat
    1024), (43140900, Int.negSucc 1023), (59918116, Int.negSucc 3071), (57591588, Int.ofNat
    512), (42911524, Int.negSucc 511), (59688740, Int.negSucc 1023), (55756580, Int.ofNat 512),
    (41076516, Int.negSucc 511), (57853732, Int.ofNat 2048), (43173668, Int.negSucc 4095),
    (59652388, Int.ofNat 1024), (57817380, Int.ofNat 1024), (59914532, Int.negSucc 1023),
    (42907940, Int.negSucc 1023), (59685156, Int.negSucc 3071), (41072932, Int.negSucc 1023),
    (57850148, Int.negSucc 2047), (59947300, Int.negSucc 16383), (59656484, Int.negSucc 2047),
    (57821476, Int.negSucc 4095), (43141412, Int.ofNat 2048), (59918628, Int.ofNat 4096),
    (57592100, Int.negSucc 1023), (42912036, Int.ofNat 3072), (59689252, Int.ofNat 6144),
    (55757092, Int.negSucc 1023), (41077028, Int.ofNat 3072), (57854244, Int.negSucc 2047),
    (43174180, Int.ofNat 8192), (59951396, Int.ofNat 16384)],
  [(59951323, Int.ofNat 512), (59947291, Int.negSucc 511), (59951387, Int.ofNat 1024), (59689187,
    Int.negSucc 511), (57854179, Int.negSucc 511), (59951331, Int.negSucc 4095), (59685155,
    Int.ofNat 512), (57850147, Int.ofNat 512), (59947299, Int.ofNat 4096), (59689251,
    Int.negSucc 1023), (57854243, Int.negSucc 1023), (59951395, Int.negSucc 8191), (59689180,
    Int.negSucc 511), (43174108, Int.ofNat 512), (59951324, Int.ofNat 1024), (59685148,
    Int.ofNat 512), (43170076, Int.negSucc 511), (59947292, Int.negSucc 1023), (59689244,
    Int.negSucc 1023), (43174172, Int.ofNat 1024), (59951388, Int.ofNat 2048), (59950756,
    Int.ofNat 512), (59689124, Int.ofNat 512), (43174052, Int.negSucc 511), (59951268, Int.ofNat
    3072), (59946724, Int.negSucc 511), (59918052, Int.negSucc 511), (57853668, Int.negSucc
    511), (59950820, Int.negSucc 3071), (59685092, Int.negSucc 511), (43170020, Int.ofNat 512),
    (59947236, Int.negSucc 7167), (59656420, Int.negSucc 511), (43141348, Int.ofNat 512),
    (59918564, Int.ofNat 1024), (59427044, Int.ofNat 512), (42911972, Int.negSucc 511),
    (59689188, Int.negSucc 8191), (43174116, Int.ofNat 7168), (59951332, Int.ofNat 22528),
    (59914020, Int.ofNat 512), (57849636, Int.ofNat 512), (59946788, Int.ofNat 4096), (59918116,
    Int.negSucc 1023), (57853732, Int.negSucc 1023), (59950884, Int.negSucc 8191), (59943204,
    Int.ofNat 4096), (59652388, Int.ofNat 512), (43137316, Int.negSucc 511), (59914532,
    Int.negSucc 1023), (59423012, Int.negSucc 511), (42907940, Int.ofNat 512), (59685156,
    Int.ofNat 9216), (43170084, Int.negSucc 8191), (59947300, Int.negSucc 24575), (59656484,
    Int.negSucc 1023), (43141412, Int.ofNat 1024), (59918628, Int.ofNat 2048), (59427108,
    Int.ofNat 1024), (42912036, Int.negSucc 1023), (59689252, Int.negSucc 18431), (43174180,
    Int.ofNat 16384), (59951396, Int.ofNat 32768)],
  [(59951323, Int.negSucc 511), (59947291, Int.ofNat 512), (59918619, Int.ofNat 1024), (43174171,
    Int.negSucc 1023), (59951387, Int.negSucc 3071), (59947235, Int.ofNat 512), (59689187,
    Int.ofNat 512), (43174115, Int.negSucc 511), (59951331, Int.negSucc 1023), (59943203,
    Int.negSucc 511), (59914531, Int.ofNat 2048), (59685155, Int.negSucc 511), (43170083,
    Int.negSucc 1535), (59947299, Int.negSucc 2047), (59656483, Int.negSucc 1023), (57821475,
    Int.ofNat 3072), (43141411, Int.negSucc 2047), (59918627, Int.negSucc 4095), (42912035,
    Int.ofNat 1024), (59689251, Int.ofNat 3072), (41077027, Int.negSucc 3071), (57854243,
    Int.negSucc 6143), (26396963, Int.ofNat 2048), (43174179, Int.ofNat 7168), (59951395,
    Int.ofNat 6144), (59918556, Int.ofNat 512), (59689180, Int.ofNat 512), (59951324,
    Int.negSucc 3071), (43206876, Int.negSucc 1023), (59984092, Int.negSucc 2047), (59918108,
    Int.negSucc 1023), (43173660, Int.ofNat 1024), (59950876, Int.ofNat 2048), (59914524,
    Int.negSucc 511), (59685148, Int.negSucc 511), (59947292, Int.ofNat 3072), (43202844,
    Int.ofNat 1024), (59980060, Int.ofNat 2048), (59885852, Int.negSucc 1023), (43141404,
    Int.ofNat 2048), (59918620, Int.ofNat 4096), (59689244, Int.ofNat 1024), (26396956,
    Int.negSucc 1023), (43174172, Int.negSucc 2047), (59951388, Int.negSucc 8191), (26429724,
    Int.negSucc 1023), (43206940, Int.negSucc 4095), (59984156, Int.negSucc 4095), (59918052,
    Int.ofNat 3072), (43173604, Int.negSucc 3071), (59950820, Int.negSucc 7167), (43206372,
    Int.ofNat 1024), (59983588, Int.ofNat 2048), (59914468, Int.negSucc 511), (59685092,
    Int.negSucc 511), (59947236, Int.ofNat 4096), (59656420, Int.ofNat 2560), (43141348,
    Int.negSucc 2559), (59918564, Int.negSucc 5119), (59427044, Int.negSucc 511), (42911972,
    Int.negSucc 2559), (59689188, Int.negSucc 1023), (57854180, Int.negSucc 1023), (26396900,
    Int.ofNat 3072), (43174116, Int.ofNat 9216), (59951332, Int.ofNat 6144), (41109732,
    Int.ofNat 1024), (57886948, Int.ofNat 2048), (26429668, Int.negSucc 1023), (43206884,
    Int.negSucc 4095), (59984100, Int.negSucc 4095), (59914020, Int.negSucc 5119), (43169572,
    Int.ofNat 5120), (59946788, Int.ofNat 11264), (43202340, Int.negSucc 1023), (59979556,
    Int.negSucc 2047), (59885348, Int.negSucc 3071), (59655972, Int.ofNat 1024), (57820964,
    Int.negSucc 3071), (43140900, Int.ofNat 8192), (59918116, Int.ofNat 17408), (42911524,
    Int.negSucc 1023), (59688740, Int.negSucc 2047), (41076516, Int.ofNat 3072), (57853732,
    Int.ofNat 6144), (26396452, Int.negSucc 5119), (43173668, Int.negSucc 22527), (59950884,
    Int.negSucc 24575), (26429220, Int.ofNat 1024), (43206436, Int.ofNat 4096), (59983652,
    Int.ofNat 4096), (59910436, Int.ofNat 512), (59681060, Int.ofNat 512), (59943204,
    Int.negSucc 4095), (59881764, Int.negSucc 2047), (59652388, Int.negSucc 2559), (43137316,
    Int.ofNat 6656), (59914532, Int.ofNat 12288), (59423012, Int.ofNat 512), (42907940,
    Int.ofNat 2560), (57850148, Int.ofNat 1024), (26392868, Int.negSucc 5119), (43170084,
    Int.negSucc 17407), (59947300, Int.negSucc 6143), (41105700, Int.negSucc 1023), (57882916,
    Int.negSucc 2047), (26425636, Int.ofNat 1024), (43202852, Int.ofNat 4096), (59980068,
    Int.ofNat 4096), (59623716, Int.negSucc 2047), (57788708, Int.negSucc 3071), (43108644,
    Int.ofNat 5120), (59885860, Int.ofNat 10240), (42879268, Int.ofNat 4096), (59656484,
    Int.ofNat 7168), (41044260, Int.ofNat 6144), (57821476, Int.ofNat 13312), (26364196,
    Int.negSucc 10239), (43141412, Int.negSucc 40959), (59918628, Int.negSucc 40959), (59427108,
    Int.negSucc 1023), (26134820, Int.negSucc 2047), (42912036, Int.negSucc 7167), (59689252,
    Int.ofNat 2048), (24299812, Int.negSucc 3071), (41077028, Int.negSucc 14335), (57854244,
    Int.negSucc 16383), (9619748, Int.ofNat 5120), (26396964, Int.ofNat 32768), (43174180,
    Int.ofNat 61440), (59951396, Int.ofNat 51200), (24332580, Int.ofNat 1024), (41109796,
    Int.ofNat 4096), (57887012, Int.ofNat 4096), (9652516, Int.negSucc 1023), (26429732,
    Int.negSucc 6143), (43206948, Int.negSucc 30719), (59984164, Int.negSucc 45055)],
  [(59918612, Int.negSucc 1023), (43174164, Int.ofNat 1024), (59951380, Int.ofNat 2048), (59918556,
    Int.ofNat 1024), (43174108, Int.negSucc 1023), (59951324, Int.negSucc 3071), (43206876,
    Int.ofNat 1024), (59984092, Int.ofNat 2048), (59918108, Int.ofNat 1024), (43173660,
    Int.negSucc 1023), (59950876, Int.negSucc 2047), (59947292, Int.ofNat 1024), (43202844,
    Int.negSucc 1023), (59980060, Int.negSucc 2047), (59885852, Int.negSucc 1023), (59656476,
    Int.ofNat 1024), (57821468, Int.ofNat 1024), (43141404, Int.negSucc 1023), (59918620,
    Int.negSucc 9215), (42912028, Int.negSucc 1023), (59689244, Int.negSucc 2047), (41077020,
    Int.negSucc 1023), (57854236, Int.negSucc 2047), (26396956, Int.ofNat 2048), (43174172,
    Int.ofNat 14336), (59951388, Int.ofNat 20480), (26429724, Int.ofNat 1024), (43206940,
    Int.ofNat 4096), (59984156, Int.ofNat 4096), (59918052, Int.negSucc 1023), (43173604,
    Int.ofNat 1024), (59950820, Int.ofNat 3072), (43206372, Int.negSucc 1023), (59983588,
    Int.negSucc 2047), (57821412, Int.negSucc 1023), (43141348, Int.ofNat 1024), (59918564,
    Int.ofNat 2048), (41076964, Int.ofNat 1024), (57854180, Int.ofNat 3072), (26396900,
    Int.negSucc 1023), (43174116, Int.negSucc 5119), (59951332, Int.negSucc 6143), (41109732,
    Int.negSucc 1023), (57886948, Int.negSucc 2047), (26429668, Int.ofNat 1024), (43206884,
    Int.ofNat 4096), (59984100, Int.ofNat 4096), (59914020, Int.ofNat 5120), (43169572,
    Int.negSucc 5119), (59946788, Int.negSucc 11263), (43202340, Int.ofNat 1024), (59979556,
    Int.ofNat 2048), (59885348, Int.ofNat 1024), (59655972, Int.negSucc 1023), (57820964,
    Int.ofNat 6144), (43140900, Int.negSucc 6143), (59918116, Int.negSucc 9215), (42911524,
    Int.ofNat 1024), (59688740, Int.ofNat 2048), (41076516, Int.negSucc 6143), (57853732,
    Int.negSucc 12287), (26396452, Int.ofNat 5120), (43173668, Int.ofNat 18432), (59950884,
    Int.ofNat 16384), (26429220, Int.negSucc 1023), (43206436, Int.negSucc 4095), (59983652,
    Int.negSucc 4095), (59652388, Int.ofNat 6144), (43137316, Int.negSucc 5119), (59914532,
    Int.negSucc 6143), (42907940, Int.negSucc 6143), (59685156, Int.negSucc 12287), (57850148,
    Int.negSucc 1023), (26392868, Int.ofNat 5120), (43170084, Int.ofNat 17408), (59947300,
    Int.ofNat 14336), (41105700, Int.ofNat 1024), (57882916, Int.ofNat 2048), (26425636,
    Int.negSucc 1023), (43202852, Int.negSucc 4095), (59980068, Int.negSucc 4095), (57788708,
    Int.ofNat 1024), (43108644, Int.negSucc 1023), (59885860, Int.negSucc 2047), (57559332,
    Int.ofNat 4096), (42879268, Int.negSucc 4095), (59656484, Int.negSucc 4095), (41044260,
    Int.negSucc 6143), (57821476, Int.negSucc 9215), (26364196, Int.ofNat 6144), (43141412,
    Int.ofNat 25600), (59918628, Int.ofNat 26624), (40814884, Int.negSucc 4095), (57592100,
    Int.negSucc 8191), (26134820, Int.ofNat 4096), (42912036, Int.ofNat 12288), (59689252,
    Int.ofNat 8192), (24299812, Int.ofNat 5120), (41077028, Int.ofNat 18432), (57854244,
    Int.ofNat 16384), (9619748, Int.negSucc 5119), (26396964, Int.negSucc 32767), (43174180,
    Int.negSucc 69631), (59951396, Int.negSucc 67583), (24332580, Int.negSucc 1023), (41109796,
    Int.negSucc 4095), (57887012, Int.negSucc 4095), (9652516, Int.ofNat 1024), (26429732,
    Int.ofNat 6144), (43206948, Int.ofNat 30720), (59984164, Int.ofNat 45056)],
  [(59947298, Int.ofNat 512), (57854242, Int.ofNat 512), (43174178, Int.negSucc 511), (59951394,
    Int.negSucc 1023), (59951323, Int.ofNat 1024), (59918619, Int.negSucc 511), (57854235,
    Int.negSucc 1023), (43174171, Int.ofNat 512), (59951387, Int.negSucc 1023), (59950819,
    Int.negSucc 511), (59947235, Int.negSucc 1023), (59689187, Int.negSucc 511), (43174115,
    Int.ofNat 512), (59951331, Int.ofNat 1024), (59946787, Int.negSucc 511), (59918115,
    Int.ofNat 512), (43173667, Int.ofNat 512), (59950883, Int.ofNat 3072), (59685155,
    Int.negSucc 511), (57850147, Int.ofNat 1024), (43170083, Int.ofNat 512), (59947299,
    Int.ofNat 3072), (57821475, Int.negSucc 511), (43141411, Int.ofNat 512), (59918627,
    Int.ofNat 1024), (41077027, Int.ofNat 512), (57854243, Int.ofNat 1024), (26396963,
    Int.negSucc 511), (43174179, Int.negSucc 2047), (59951395, Int.negSucc 2047), (59950812,
    Int.negSucc 1023), (59918556, Int.negSucc 1023), (43174108, Int.ofNat 1024), (59951324,
    Int.ofNat 2048), (59918108, Int.ofNat 512), (57853724, Int.ofNat 1024), (43173660,
    Int.negSucc 511), (59950876, Int.ofNat 1024), (59885852, Int.ofNat 512), (57821468,
    Int.ofNat 1024), (43141404, Int.negSucc 1023), (41077020, Int.negSucc 1023), (57854236,
    Int.negSucc 2047), (26396956, Int.ofNat 512), (59951388, Int.negSucc 2047), (59950308,
    Int.ofNat 512), (59946724, Int.ofNat 1024), (59918052, Int.ofNat 512), (59688676, Int.ofNat
    512), (43173604, Int.negSucc 1023), (59950820, Int.negSucc 2047), (59914468, Int.ofNat
    1024), (43170020, Int.negSucc 1023), (59947236, Int.negSucc 2047), (59656420, Int.ofNat
    512), (43141348, Int.negSucc 511), (59918564, Int.negSucc 1023), (42911972, Int.negSucc
    511), (59689188, Int.negSucc 1023), (26396900, Int.ofNat 512), (43174116, Int.ofNat 2048),
    (59951332, Int.ofNat 2048), (59917604, Int.negSucc 511), (57853220, Int.negSucc 511),
    (59950372, Int.negSucc 2047), (59914020, Int.negSucc 511), (59684644, Int.ofNat 512),
    (57849636, Int.negSucc 1023), (59946788, Int.negSucc 2047), (59885348, Int.negSucc 511),
    (57820964, Int.negSucc 511), (43140900, Int.ofNat 512), (59918116, Int.negSucc 1023),
    (41076516, Int.ofNat 512), (57853732, Int.ofNat 1024), (43173668, Int.ofNat 2048),
    (59950884, Int.ofNat 4096), (59881764, Int.negSucc 511), (59652388, Int.ofNat 512),
    (57817380, Int.negSucc 1023), (43137316, Int.ofNat 512), (59914532, Int.negSucc 1023),
    (42907940, Int.negSucc 511), (59685156, Int.negSucc 1023), (41072932, Int.ofNat 1024),
    (57850148, Int.ofNat 2048), (43170084, Int.ofNat 2048), (59947300, Int.ofNat 4096)],
  [(59951323, Int.ofNat 1024), (59947291, Int.negSucc 1023), (59918619, Int.negSucc 1023),
    (43174171, Int.ofNat 1024), (59951387, Int.ofNat 2048), (59950819, Int.negSucc 1023),
    (59947235, Int.negSucc 511), (57854179, Int.negSucc 511), (43174115, Int.ofNat 512),
    (59951331, Int.ofNat 1024), (59946787, Int.ofNat 1024), (59918115, Int.ofNat 1024),
    (43173667, Int.negSucc 1023), (59950883, Int.negSucc 2047), (59943203, Int.ofNat 512),
    (59914531, Int.ofNat 512), (57850147, Int.ofNat 512), (43170083, Int.negSucc 1023),
    (59947299, Int.negSucc 2047), (57821475, Int.ofNat 512), (43141411, Int.negSucc 511),
    (59918627, Int.negSucc 1023), (41077027, Int.negSucc 511), (57854243, Int.negSucc 1023),
    (26396963, Int.ofNat 512), (43174179, Int.ofNat 2048), (59951395, Int.ofNat 2048),
    (59918556, Int.negSucc 511), (59689180, Int.negSucc 1023), (43174108, Int.ofNat 512),
    (59951324, Int.negSucc 1023), (59914524, Int.ofNat 512), (59685148, Int.ofNat 1024),
    (43170076, Int.negSucc 511), (59947292, Int.ofNat 1024), (59885852, Int.ofNat 512),
    (59656476, Int.ofNat 1024), (43141404, Int.negSucc 1023), (42912028, Int.negSucc 1023),
    (59689244, Int.negSucc 2047), (26396956, Int.ofNat 512), (59951388, Int.negSucc 2047),
    (59950756, Int.ofNat 512), (59689124, Int.ofNat 512), (43174052, Int.negSucc 511),
    (59951268, Int.negSucc 1023), (59946724, Int.negSucc 511), (59688676, Int.ofNat 1024),
    (57853668, Int.negSucc 511), (43173604, Int.ofNat 512), (59950820, Int.ofNat 3072),
    (59914468, Int.ofNat 512), (43170020, Int.ofNat 512), (59947236, Int.ofNat 3072), (59656420,
    Int.negSucc 511), (43141348, Int.ofNat 512), (59918564, Int.ofNat 1024), (42911972,
    Int.ofNat 512), (59689188, Int.ofNat 1024), (26396900, Int.negSucc 511), (43174116,
    Int.negSucc 2047), (59951332, Int.negSucc 2047), (59914020, Int.negSucc 511), (59684644,
    Int.negSucc 1023), (57849636, Int.ofNat 512), (59946788, Int.negSucc 2047), (59885348,
    Int.negSucc 511), (59655972, Int.negSucc 1023), (57820964, Int.ofNat 512), (43140900,
    Int.ofNat 512), (59918116, Int.negSucc 1023), (42911524, Int.ofNat 1024), (59688740,
    Int.ofNat 2048), (41076516, Int.negSucc 511), (57853732, Int.negSucc 1023), (43173668,
    Int.ofNat 2048), (59950884, Int.ofNat 4096), (59910436, Int.negSucc 511), (59681060,
    Int.negSucc 511), (59943204, Int.negSucc 2047), (59881764, Int.negSucc 511), (59652388,
    Int.negSucc 511), (43137316, Int.ofNat 512), (59914532, Int.negSucc 1023), (42907940,
    Int.ofNat 512), (59685156, Int.ofNat 1024), (43170084, Int.ofNat 2048), (59947300, Int.ofNat
    4096)],
  [(59951387, Int.negSucc 3071), (59947299, Int.ofNat 1536), (59689251, Int.ofNat 3072), (57854243,
    Int.ofNat 1536), (43174179, Int.negSucc 1535), (59951395, Int.negSucc 3071), (59918620,
    Int.ofNat 1536), (59689244, Int.ofNat 3072), (43174172, Int.negSucc 1535), (59951388,
    Int.ofNat 6144), (59950820, Int.negSucc 4607), (59689188, Int.negSucc 4607), (43174116,
    Int.ofNat 4608), (59951332, Int.ofNat 9216), (59918116, Int.ofNat 4608), (57853732,
    Int.ofNat 4608), (59950884, Int.ofNat 15360), (59914532, Int.negSucc 1535), (59685156,
    Int.negSucc 1535), (59947300, Int.negSucc 9215), (59656484, Int.ofNat 3072), (43141412,
    Int.negSucc 3071), (59918628, Int.negSucc 6143), (59427108, Int.negSucc 3071), (57592100,
    Int.ofNat 3072), (42912036, Int.ofNat 3072), (59689252, Int.ofNat 12288), (41077028,
    Int.negSucc 3071), (57854244, Int.negSucc 6143), (43174180, Int.negSucc 6143), (59951396,
    Int.negSucc 12287)],
  [(59947299, Int.negSucc 4607), (57854243, Int.negSucc 4607), (43174179, Int.ofNat 4608),
    (59951395, Int.ofNat 9216), (59951324, Int.negSucc 3071), (59918620, Int.ofNat 1536),
    (57854236, Int.ofNat 3072), (43174172, Int.negSucc 1535), (59951388, Int.ofNat 6144),
    (59950820, Int.ofNat 1536), (59689188, Int.ofNat 1536), (57854180, Int.ofNat 3072),
    (43174116, Int.negSucc 1535), (59951332, Int.negSucc 3071), (59918116, Int.negSucc 1535),
    (57853732, Int.negSucc 1535), (59950884, Int.negSucc 9215), (59914532, Int.ofNat 4608),
    (59685156, Int.ofNat 4608), (59947300, Int.ofNat 15360), (57821476, Int.ofNat 3072),
    (43141412, Int.negSucc 3071), (59918628, Int.negSucc 6143), (57592100, Int.ofNat 3072),
    (42912036, Int.negSucc 3071), (59689252, Int.negSucc 6143), (55757092, Int.negSucc 3071),
    (41077028, Int.ofNat 3072), (57854244, Int.ofNat 12288), (43174180, Int.negSucc 6143),
    (59951396, Int.negSucc 12287)]
]

/-- Expanded label coefficients for slot 3. -/
@[expose] def sdTraceLabel123Data3 : List LinComb :=
  sdTraceLabel123Packed3.map fun b => b.map fun (c, a) =>
    (List.ofFn (fun j : Fin 9 => (Int.ofNat (c / 8 ^ j.val % 8)) - 3), [a])

private theorem label_slot3_block0 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (0 * 12)).take 12) =
      sdTraceLabel123Data3.getD 0 [] := by
  decide +kernel

private theorem label_slot3_block1 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (1 * 12)).take 12) =
      sdTraceLabel123Data3.getD 1 [] := by
  decide +kernel

private theorem label_slot3_block2 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (2 * 12)).take 12) =
      sdTraceLabel123Data3.getD 2 [] := by
  decide +kernel

private theorem label_slot3_block3 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (3 * 12)).take 12) =
      sdTraceLabel123Data3.getD 3 [] := by
  decide +kernel

private theorem label_slot3_block4 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (4 * 12)).take 12) =
      sdTraceLabel123Data3.getD 4 [] := by
  decide +kernel

private theorem label_slot3_block5 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (5 * 12)).take 12) =
      sdTraceLabel123Data3.getD 5 [] := by
  decide +kernel

private theorem label_slot3_block6 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (6 * 12)).take 12) =
      sdTraceLabel123Data3.getD 6 [] := by
  decide +kernel

private theorem label_slot3_block7 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (7 * 12)).take 12) =
      sdTraceLabel123Data3.getD 7 [] := by
  decide +kernel

private theorem label_slot3_block8 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (8 * 12)).take 12) =
      sdTraceLabel123Data3.getD 8 [] := by
  decide +kernel

private theorem label_slot3_block9 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (9 * 12)).take 12) =
      sdTraceLabel123Data3.getD 9 [] := by
  decide +kernel

private theorem label_slot3_block10 :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (10 * 12)).take 12) =
      sdTraceLabel123Data3.getD 10 [] := by
  decide +kernel

/-- Exact substitution check for every label block in slot 3. -/
theorem sdTraceLabelBlockFast_eq_label123_3 (b : Fin 11) :
    sdTraceLabelBlockFast 0 3 ((sdTraceGram123Collapsed3.drop (b.val * 12)).take 12) =
      sdTraceLabel123Data3.getD b.val [] := by
  fin_cases b
  · exact label_slot3_block0
  · exact label_slot3_block1
  · exact label_slot3_block2
  · exact label_slot3_block3
  · exact label_slot3_block4
  · exact label_slot3_block5
  · exact label_slot3_block6
  · exact label_slot3_block7
  · exact label_slot3_block8
  · exact label_slot3_block9
  · exact label_slot3_block10

end QED.ThreeLoopD.SetDTrace

end
