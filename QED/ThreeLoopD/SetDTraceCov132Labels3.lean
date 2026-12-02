/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelFast
public import QED.ThreeLoopD.SetDTraceCov132Gram3

/-!
# Laurent label expansions for ordering 132, insertion slot 3

The collapsed Gram terms and their coefficient blocks are certified by
kernel computation. Each block contains at most twelve Gram terms.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- Sorted, combined Gram terms for slot 3. -/
@[expose] def sdTraceGram132Collapsed3 : LinComb := [
  ([Int.ofNat 0, Int.ofNat 14], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 48, Int.ofNat 49], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 49], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 15], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 48, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 128]),
  ([Int.ofNat 1, Int.ofNat 3], [Int.ofNat 1024]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 48], [Int.ofNat 1024]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 48, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 3, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 4], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 37], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 37, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 25], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 48, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 27], [Int.ofNat 1792]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 1280]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 1280]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 48], [Int.ofNat 1792]),
  ([Int.ofNat 2, Int.ofNat 4], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 14], [Int.negSucc 1279]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 48], [Int.negSucc 1279]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 48, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 15], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 16], [Int.ofNat 768]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 3], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 27, Int.ofNat 48], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 26, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 13], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 48, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 48, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 4], [Int.negSucc 2303]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 14], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 14, Int.ofNat 48], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 25], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 25, Int.ofNat 48], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 13], [Int.negSucc 1279]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38], [Int.negSucc 767]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 767]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 48], [Int.negSucc 1279]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 38], [Int.negSucc 1279]),
  ([Int.ofNat 4, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 1279]),
  ([Int.ofNat 4, Int.ofNat 48], [Int.negSucc 2303]),
  ([Int.ofNat 5], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 13], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 48], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 256]),
  ([Int.ofNat 5, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 14], [Int.negSucc 1535]),
  ([Int.ofNat 14, Int.ofNat 48], [Int.negSucc 1535]),
  ([Int.ofNat 14, Int.ofNat 48, Int.ofNat 49], [Int.negSucc 639]),
  ([Int.ofNat 14, Int.ofNat 49], [Int.negSucc 639]),
  ([Int.ofNat 15], [Int.ofNat 384]),
  ([Int.ofNat 15, Int.ofNat 38], [Int.ofNat 384]),
  ([Int.ofNat 15, Int.ofNat 38, Int.ofNat 48], [Int.ofNat 384]),
  ([Int.ofNat 15, Int.ofNat 48], [Int.ofNat 384]),
  ([Int.ofNat 16], [Int.ofNat 768]),
  ([Int.ofNat 16, Int.ofNat 37], [Int.negSucc 127]),
  ([Int.ofNat 16, Int.ofNat 37, Int.ofNat 48], [Int.negSucc 127]),
  ([Int.ofNat 16, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 25], [Int.ofNat 768]),
  ([Int.ofNat 25, Int.ofNat 48], [Int.ofNat 768]),
  ([Int.ofNat 25, Int.ofNat 48, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 25, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 26], [Int.ofNat 384]),
  ([Int.ofNat 26, Int.ofNat 38], [Int.negSucc 127]),
  ([Int.ofNat 26, Int.ofNat 38, Int.ofNat 48], [Int.negSucc 127]),
  ([Int.ofNat 26, Int.ofNat 48], [Int.ofNat 384]),
  ([Int.ofNat 27], [Int.ofNat 768]),
  ([Int.ofNat 27, Int.ofNat 37], [Int.ofNat 896]),
  ([Int.ofNat 27, Int.ofNat 37, Int.ofNat 48], [Int.ofNat 896]),
  ([Int.ofNat 27, Int.ofNat 48], [Int.ofNat 768])
]

/-- The blockwise contractions merge to the stated Gram terms. -/
theorem sdTraceGram132Collapsed_eq_3 :
    LinComb.sumTree 14 sdTraceGram132Data3 = sdTraceGram132Collapsed3 := by
  decide +kernel

/-- Packed input labels for slot 3, before dividing by 16. -/
@[expose] def sdTraceLabel132Packed3 : List (List (ℕ × ℤ)) := [
  [(18628302148, Int.negSucc 1023), (18628236628, Int.negSucc 511), (18611524948, Int.ofNat 1024),
    (18359866708, Int.ofNat 1536), (14333334868, Int.ofNat 512), (18628301893, Int.ofNat 512),
    (18627253573, Int.negSucc 511), (18611524933, Int.ofNat 1024), (18359866693, Int.negSucc
    511), (14333334853, Int.negSucc 1023), (18628302149, Int.negSucc 1023), (18628297813,
    Int.negSucc 511), (18611524693, Int.negSucc 1023), (18359866453, Int.negSucc 511),
    (14333334613, Int.ofNat 512), (18628301909, Int.ofNat 2048), (18627249493, Int.ofNat 512),
    (18359862613, Int.ofNat 512), (18627188053, Int.ofNat 512), (18611459413, Int.ofNat 512),
    (18628236629, Int.negSucc 1023), (18610476373, Int.ofNat 1024), (14332286293, Int.negSucc
    1023), (18627253589, Int.negSucc 2047), (18594747733, Int.negSucc 1023), (18343089493,
    Int.negSucc 511), (14316557653, Int.ofNat 512), (18611524949, Int.ofNat 1024), (18091431253,
    Int.ofNat 512), (14064899413, Int.ofNat 512), (14333334869, Int.ofNat 1024), (18628302165,
    Int.ofNat 2048)],
  [(18645079123, Int.negSucc 1023), (18644030803, Int.ofNat 1024), (18376643923, Int.ofNat 1024),
    (18627253572, Int.negSucc 1023), (14333334852, Int.ofNat 1024), (18628302148, Int.ofNat
    2048), (18645075028, Int.ofNat 2048), (18644030548, Int.ofNat 1024), (14350111828,
    Int.negSucc 1023), (18645079124, Int.negSucc 4095), (18644026708, Int.negSucc 2047),
    (18376639828, Int.negSucc 2047), (18628236628, Int.negSucc 511), (18642982228, Int.negSucc
    1023), (18610476372, Int.ofNat 1024), (18358818132, Int.ofNat 1024), (18627253588, Int.ofNat
    2048), (18375595348, Int.negSucc 1023), (14349063508, Int.ofNat 1024), (18644030804,
    Int.ofNat 4096), (14316557652, Int.negSucc 1023), (18611524948, Int.negSucc 2047),
    (14064899412, Int.negSucc 1023), (18359866708, Int.negSucc 2559), (14333334868, Int.negSucc
    1535), (18628302164, Int.negSucc 3071), (14081676628, Int.ofNat 1024), (18376643924,
    Int.ofNat 4096), (18628301893, Int.ofNat 512), (18627249477, Int.ofNat 1024), (14333330757,
    Int.negSucc 1023), (18628298053, Int.negSucc 2047), (18627253573, Int.negSucc 2559),
    (18359866693, Int.negSucc 511), (14333334853, Int.ofNat 2048), (18628302149, Int.ofNat
    4096), (18645070933, Int.negSucc 1023), (18644026453, Int.negSucc 1023), (18628297813,
    Int.negSucc 511), (14350107733, Int.ofNat 1024), (18645075029, Int.ofNat 4096),
    (18644030549, Int.ofNat 2048), (18359866453, Int.negSucc 511), (14333334613, Int.ofNat 512),
    (18628301909, Int.ofNat 1024), (14350111829, Int.negSucc 2047), (18645079125, Int.negSucc
    4095), (18644022613, Int.ofNat 1024), (18376635733, Int.ofNat 1024), (18642978133, Int.ofNat
    1024), (18610472277, Int.negSucc 1023), (18358814037, Int.negSucc 1023), (18627249493,
    Int.negSucc 1535), (18375591253, Int.ofNat 1024), (14349059413, Int.negSucc 1023),
    (18644026709, Int.negSucc 4095), (14316553557, Int.ofNat 1024), (18611520853, Int.ofNat
    2048), (14064895317, Int.ofNat 1024), (18359862613, Int.ofNat 2560), (14333330773, Int.ofNat
    2048), (18628298069, Int.ofNat 4096), (14081672533, Int.negSucc 1023), (18376639829,
    Int.negSucc 4095), (18627188053, Int.ofNat 512), (18611459413, Int.ofNat 512), (18628236629,
    Int.negSucc 1023), (18642982229, Int.negSucc 2047), (18610476373, Int.ofNat 2048),
    (18358818133, Int.ofNat 3072), (14332286293, Int.negSucc 1023), (18627253589, Int.ofNat
    2048), (18375595349, Int.negSucc 2047), (14349063509, Int.ofNat 2048), (18644030805,
    Int.ofNat 4096), (18343089493, Int.ofNat 512), (14316557653, Int.negSucc 2559),
    (18611524949, Int.negSucc 5119), (18091431253, Int.ofNat 512), (14064899413, Int.negSucc
    2559), (18359866709, Int.negSucc 6143), (14333334869, Int.negSucc 3071), (18628302165,
    Int.negSucc 6143), (14081676629, Int.ofNat 2048), (18376643925, Int.ofNat 4096)],
  [(18628301907, Int.negSucc 2047), (18645079123, Int.ofNat 1024), (18628236627, Int.ofNat 1024),
    (18627253587, Int.ofNat 2048), (18644030803, Int.negSucc 1023), (18359866707, Int.ofNat
    1024), (14333334867, Int.negSucc 1023), (18628302163, Int.negSucc 2047), (18376643923,
    Int.negSucc 1023), (18628301892, Int.negSucc 1023), (18627253572, Int.ofNat 512),
    (18359866692, Int.ofNat 1024), (14333334852, Int.negSucc 511), (18628302148, Int.negSucc
    3071), (18628297812, Int.ofNat 3584), (18645075028, Int.negSucc 2047), (18627253332,
    Int.ofNat 2048), (18644030548, Int.negSucc 1023), (18611524692, Int.ofNat 1536),
    (18359866452, Int.ofNat 1024), (14333334612, Int.negSucc 1535), (18628301908, Int.negSucc
    9215), (14350111828, Int.ofNat 1024), (18645079124, Int.ofNat 4096), (18628232532,
    Int.negSucc 1023), (18627249492, Int.negSucc 3583), (18644026708, Int.ofNat 2048),
    (18359862612, Int.negSucc 2559), (14333330772, Int.ofNat 1024), (18628298068, Int.ofNat
    4096), (18376639828, Int.ofNat 2048), (18627188052, Int.negSucc 1023), (18611459412,
    Int.negSucc 1023), (18628236628, Int.ofNat 4096), (18626205012, Int.negSucc 2047),
    (18642982228, Int.ofNat 1024), (18610476372, Int.negSucc 1023), (18358818132, Int.negSucc
    1535), (14332286292, Int.ofNat 2560), (18627253588, Int.ofNat 11264), (18375595348,
    Int.ofNat 1024), (14349063508, Int.negSucc 1023), (18644030804, Int.negSucc 4095),
    (18343089492, Int.negSucc 511), (14316557652, Int.ofNat 1536), (18611524948, Int.ofNat
    3072), (18091431252, Int.negSucc 1023), (14064899412, Int.ofNat 2048), (18359866708,
    Int.ofNat 8192), (14333334868, Int.negSucc 6143), (18628302164, Int.negSucc 12287),
    (14081676628, Int.negSucc 1023), (18376643924, Int.negSucc 4095), (18628297797, Int.ofNat
    1024), (18628301893, Int.negSucc 2047), (18627249477, Int.negSucc 511), (18359862597,
    Int.negSucc 1023), (14333330757, Int.ofNat 512), (18628298053, Int.ofNat 3072),
    (18627253573, Int.ofNat 1024), (18359866693, Int.ofNat 2048), (14333334853, Int.negSucc
    1023), (18628302149, Int.negSucc 6143), (18628293717, Int.negSucc 1535), (18645070933,
    Int.ofNat 1024), (18627249237, Int.negSucc 2047), (18644026453, Int.ofNat 1024),
    (18611520597, Int.negSucc 1535), (18359862357, Int.negSucc 1023), (14333330517, Int.ofNat
    1536), (18628297813, Int.ofNat 8192), (14350107733, Int.negSucc 1023), (18645075029,
    Int.negSucc 4095), (18627253333, Int.ofNat 4096), (18644030549, Int.negSucc 2047),
    (18611524693, Int.ofNat 3072), (18359866453, Int.ofNat 2048), (14333334613, Int.negSucc
    3071), (18628301909, Int.negSucc 10239), (14350111829, Int.ofNat 2048), (18645079125,
    Int.ofNat 4096), (18627245397, Int.ofNat 1536), (18644022613, Int.negSucc 1023),
    (18359858517, Int.ofNat 1536), (18628293973, Int.negSucc 2047), (18376635733, Int.negSucc
    1023), (18627183957, Int.ofNat 1024), (18611455317, Int.ofNat 1024), (18628232533,
    Int.negSucc 2047), (18626200917, Int.ofNat 2048), (18642978133, Int.negSucc 1023),
    (18610472277, Int.ofNat 1024), (18358814037, Int.ofNat 1536), (14332282197, Int.negSucc
    2559), (18627249493, Int.negSucc 10239), (18375591253, Int.negSucc 1023), (14349059413,
    Int.ofNat 1024), (18644026709, Int.ofNat 4096), (18343085397, Int.ofNat 512), (14316553557,
    Int.negSucc 1535), (18611520853, Int.negSucc 3071), (18091427157, Int.ofNat 1024),
    (14064895317, Int.negSucc 2047), (18359862613, Int.negSucc 9215), (14333330773, Int.ofNat
    4096), (18628298069, Int.ofNat 12288), (14081672533, Int.ofNat 1024), (18376639829,
    Int.ofNat 4096), (18627188053, Int.negSucc 2047), (18611459413, Int.negSucc 2047),
    (18628236629, Int.ofNat 4096), (18626205013, Int.negSucc 4095), (18642982229, Int.ofNat
    2048), (18610476373, Int.negSucc 2047), (18358818133, Int.negSucc 3071), (14332286293,
    Int.ofNat 5120), (18627253589, Int.ofNat 14336), (18375595349, Int.ofNat 2048),
    (14349063509, Int.negSucc 2047), (18644030805, Int.negSucc 4095), (18343089493, Int.negSucc
    1023), (14316557653, Int.ofNat 3072), (18611524949, Int.ofNat 6144), (18091431253,
    Int.negSucc 2047), (14064899413, Int.ofNat 4096), (18359866709, Int.ofNat 12288),
    (14333334869, Int.negSucc 8191), (18628302165, Int.negSucc 16383), (14081676629, Int.negSucc
    2047), (18376643925, Int.negSucc 4095)],
  [(18628236627, Int.negSucc 2559), (18359866707, Int.negSucc 2559), (14333334867, Int.ofNat 2560),
    (18628302163, Int.ofNat 5120), (18628301892, Int.negSucc 511), (18628236612, Int.ofNat 512),
    (18628302148, Int.negSucc 1023), (18628301652, Int.ofNat 1024), (18628236372, Int.negSucc
    2047), (18627253332, Int.negSucc 1023), (18611524692, Int.ofNat 512), (18359866452,
    Int.ofNat 512), (14333334612, Int.ofNat 1024), (18628301908, Int.ofNat 10240), (18628232532,
    Int.ofNat 2560), (18359862612, Int.ofNat 2560), (14333330772, Int.negSucc 2559),
    (18628298068, Int.negSucc 5119), (18628171092, Int.ofNat 1024), (18627188052, Int.ofNat
    3584), (18611459412, Int.ofNat 2048), (18359801172, Int.negSucc 511), (14333269332,
    Int.negSucc 1023), (18628236628, Int.negSucc 13311), (18358818132, Int.ofNat 2560),
    (14332286292, Int.negSucc 2559), (18627253588, Int.negSucc 7167), (18343089492, Int.ofNat
    2560), (14316557652, Int.negSucc 2559), (18611524948, Int.negSucc 4095), (18359866708,
    Int.negSucc 2047), (14333334868, Int.ofNat 5120), (18628302164, Int.ofNat 22528),
    (18611524677, Int.ofNat 512), (14333334597, Int.negSucc 511), (18628301893, Int.negSucc
    1023), (18611459397, Int.negSucc 511), (14333269317, Int.ofNat 512), (18628236613, Int.ofNat
    1024), (18611524933, Int.ofNat 1024), (14333334853, Int.negSucc 1023), (18628302149,
    Int.negSucc 2047), (18627253077, Int.negSucc 1023), (18611524437, Int.negSucc 1023),
    (18628301653, Int.ofNat 2048), (18628297813, Int.negSucc 2047), (18627187797, Int.ofNat
    2048), (18611459157, Int.ofNat 2048), (18628236373, Int.negSucc 4095), (18626204757,
    Int.ofNat 1024), (18610476117, Int.ofNat 1024), (14332286037, Int.negSucc 1023),
    (18627253333, Int.negSucc 8191), (18594747477, Int.negSucc 511), (18343089237, Int.negSucc
    511), (14316557397, Int.negSucc 511), (18611524693, Int.negSucc 7167), (14064899157,
    Int.ofNat 512), (18359866453, Int.ofNat 1024), (14333334613, Int.ofNat 8192), (18628301909,
    Int.ofNat 20480), (18627183957, Int.negSucc 2559), (18611455317, Int.negSucc 2559),
    (18358814037, Int.negSucc 2559), (14332282197, Int.ofNat 2560), (18627249493, Int.ofNat
    5120), (18343085397, Int.negSucc 2559), (14316553557, Int.ofNat 2560), (18611520853,
    Int.ofNat 5120), (18359862613, Int.negSucc 2047), (14333330773, Int.ofNat 2048),
    (18627122517, Int.negSucc 1023), (18611393877, Int.negSucc 1023), (18628171093, Int.ofNat
    2048), (18626139477, Int.negSucc 1023), (18610410837, Int.negSucc 1023), (14332220757,
    Int.ofNat 1024), (18627188053, Int.ofNat 13312), (18594682197, Int.ofNat 512), (18343023957,
    Int.ofNat 512), (14316492117, Int.ofNat 512), (18611459413, Int.ofNat 12288), (14064833877,
    Int.negSucc 511), (18359801173, Int.negSucc 1023), (14333269333, Int.negSucc 8191),
    (18628236629, Int.negSucc 16383), (18626205013, Int.ofNat 2048), (18610476373, Int.ofNat
    2048), (18358818133, Int.ofNat 5120), (14332286293, Int.negSucc 7167), (18627253589,
    Int.negSucc 22527), (18594747733, Int.negSucc 1023), (18343089493, Int.ofNat 4096),
    (14316557653, Int.negSucc 6143), (18611524949, Int.negSucc 20479), (14064899413, Int.ofNat
    1024), (18359866709, Int.ofNat 6144), (14333334869, Int.ofNat 12288), (18628302165,
    Int.ofNat 24576)],
  [(18628301892, Int.negSucc 511), (18628236612, Int.ofNat 512), (18628302148, Int.negSucc 1023),
    (18628236372, Int.ofNat 512), (18611524692, Int.ofNat 512), (14333334612, Int.negSucc 511),
    (18628301908, Int.negSucc 1023), (18628171092, Int.negSucc 511), (18627188052, Int.negSucc
    2047), (18611459412, Int.negSucc 511), (14333269332, Int.ofNat 2560), (18628236628,
    Int.ofNat 6144), (18358818132, Int.negSucc 2047), (14332286292, Int.ofNat 2048),
    (18627253588, Int.ofNat 4096), (18611524948, Int.ofNat 1024), (14064899412, Int.ofNat 2048),
    (18359866708, Int.ofNat 4096), (10038367572, Int.negSucc 2047), (14333334868, Int.negSucc
    9215), (18628302164, Int.negSucc 10239), (18627253317, Int.ofNat 512), (18644030533,
    Int.ofNat 1024), (18611524677, Int.ofNat 512), (18628301893, Int.negSucc 4095),
    (14350111813, Int.negSucc 1023), (18645079109, Int.negSucc 2047), (18627188037, Int.negSucc
    511), (18643965253, Int.negSucc 1023), (18611459397, Int.negSucc 511), (18628236613,
    Int.ofNat 4096), (14350046533, Int.ofNat 1024), (18645013829, Int.ofNat 2048), (18642982213,
    Int.negSucc 1023), (18627253573, Int.ofNat 1024), (14349063493, Int.ofNat 2048),
    (18644030789, Int.ofNat 4096), (18611524933, Int.ofNat 1024), (18628302149, Int.negSucc
    8191), (10055144773, Int.negSucc 1023), (14350112069, Int.negSucc 4095), (18645079365,
    Int.negSucc 4095), (18628297557, Int.negSucc 511), (18611524437, Int.negSucc 511),
    (14333334357, Int.ofNat 512), (18628301653, Int.ofNat 1024), (18628232277, Int.ofNat 512),
    (18627249237, Int.ofNat 512), (18644026453, Int.negSucc 1023), (18359862357, Int.ofNat 512),
    (18628297813, Int.negSucc 1023), (14350107733, Int.ofNat 1024), (18645075029, Int.ofNat
    2048), (18627187797, Int.negSucc 511), (14333269077, Int.negSucc 511), (18628236373,
    Int.ofNat 3072), (18375595093, Int.negSucc 1023), (14349063253, Int.ofNat 1024),
    (18644030549, Int.ofNat 2048), (18594747477, Int.negSucc 511), (18343089237, Int.ofNat 512),
    (14316557397, Int.ofNat 512), (18611524693, Int.ofNat 4096), (14064899157, Int.negSucc 511),
    (18359866453, Int.negSucc 1023), (14333334613, Int.negSucc 3071), (18628301909, Int.negSucc
    6143), (14081676373, Int.ofNat 1024), (18376643669, Int.ofNat 2048), (10055144533,
    Int.negSucc 1023), (14350111829, Int.negSucc 4095), (18645079125, Int.negSucc 4095),
    (18627183957, Int.ofNat 1536), (18643961173, Int.ofNat 1024), (18359797077, Int.negSucc
    511), (14333265237, Int.negSucc 2047), (18628232533, Int.negSucc 4095), (14350042453,
    Int.negSucc 1023), (18645009749, Int.negSucc 2047), (18642978133, Int.ofNat 1024),
    (18358814037, Int.ofNat 2048), (14332282197, Int.negSucc 2047), (18627249493, Int.negSucc
    3071), (14349059413, Int.negSucc 2047), (18644026709, Int.negSucc 4095), (14064895317,
    Int.negSucc 2047), (18359862613, Int.negSucc 3071), (10038363477, Int.ofNat 2048),
    (14333330773, Int.ofNat 8192), (18628298069, Int.ofNat 8192), (10055140693, Int.ofNat 1024),
    (14350107989, Int.ofNat 4096), (18645075285, Int.ofNat 4096), (18627122517, Int.ofNat 512),
    (18611393877, Int.ofNat 512), (18628171093, Int.negSucc 4095), (18626139477, Int.ofNat
    2048), (14332220757, Int.negSucc 4095), (18627188053, Int.negSucc 9215), (18375529813,
    Int.ofNat 1024), (14348997973, Int.negSucc 1023), (18643965269, Int.negSucc 2047),
    (18594682197, Int.ofNat 512), (18343023957, Int.negSucc 511), (14316492117, Int.negSucc
    511), (18611459413, Int.negSucc 6143), (14064833877, Int.ofNat 512), (18359801173, Int.ofNat
    1024), (10038302037, Int.ofNat 2048), (14333269333, Int.ofNat 12288), (18628236629,
    Int.ofNat 24576), (14081611093, Int.negSucc 1023), (18376578389, Int.negSucc 2047),
    (10055079253, Int.ofNat 1024), (14350046549, Int.ofNat 4096), (18645013845, Int.ofNat 4096),
    (18357769557, Int.ofNat 2048), (14331237717, Int.negSucc 2047), (18626205013, Int.negSucc
    4095), (18374546773, Int.ofNat 1024), (14348014933, Int.negSucc 1023), (18642982229,
    Int.negSucc 2047), (14063850837, Int.negSucc 4095), (18358818133, Int.negSucc 8191),
    (10037318997, Int.ofNat 4096), (14332286293, Int.ofNat 16384), (18627253589, Int.ofNat
    16384), (14080628053, Int.negSucc 2047), (18375595349, Int.negSucc 4095), (10054096213,
    Int.ofNat 2048), (14349063509, Int.ofNat 8192), (18644030805, Int.ofNat 2048), (18594747733,
    Int.negSucc 1023), (18343089493, Int.ofNat 1024), (14316557653, Int.ofNat 1024),
    (18611524949, Int.ofNat 10240), (9769932117, Int.ofNat 2048), (14064899413, Int.ofNat 7168),
    (18359866709, Int.ofNat 6144), (5743400277, Int.negSucc 2047), (10038367573, Int.negSucc
    12287), (14333334869, Int.negSucc 32767), (18628302165, Int.negSucc 32767), (9786709333,
    Int.ofNat 1024), (14081676629, Int.ofNat 4096), (18376643925, Int.ofNat 4096), (5760177493,
    Int.negSucc 1023), (10055144789, Int.negSucc 6143), (14350112085, Int.negSucc 6143),
    (18645079381, Int.ofNat 4096)],
  [(18627253557, Int.negSucc 1023), (14333334837, Int.ofNat 1024), (18628302133, Int.ofNat 2048),
    (18627253317, Int.ofNat 1024), (18644030533, Int.negSucc 1023), (14333334597, Int.negSucc
    1023), (18628301893, Int.negSucc 2047), (14350111813, Int.ofNat 1024), (18645079109,
    Int.ofNat 2048), (18627249477, Int.ofNat 1024), (14333330757, Int.negSucc 1023),
    (18628298053, Int.negSucc 2047), (18643965253, Int.ofNat 1024), (14350046533, Int.negSucc
    1023), (18645013829, Int.negSucc 2047), (18626204997, Int.negSucc 1023), (18642982213,
    Int.ofNat 1024), (18610476357, Int.ofNat 1024), (18358818117, Int.ofNat 1024), (14332286277,
    Int.ofNat 1024), (18627253573, Int.ofNat 4096), (14349063493, Int.negSucc 2047),
    (18644030789, Int.negSucc 4095), (14316557637, Int.negSucc 1023), (18611524933, Int.negSucc
    2047), (14064899397, Int.negSucc 1023), (18359866693, Int.negSucc 2047), (14333334853,
    Int.negSucc 2047), (18628302149, Int.negSucc 4095), (10055144773, Int.ofNat 1024),
    (14350112069, Int.ofNat 4096), (18645079365, Int.ofNat 4096), (18627249237, Int.negSucc
    1023), (18644026453, Int.ofNat 1024), (14333330517, Int.ofNat 1024), (18628297813, Int.ofNat
    2048), (14350107733, Int.negSucc 1023), (18645075029, Int.negSucc 2047), (18358817877,
    Int.negSucc 1023), (14332286037, Int.ofNat 1024), (18627253333, Int.ofNat 2048),
    (18375595093, Int.ofNat 1024), (14349063253, Int.negSucc 1023), (18644030549, Int.negSucc
    2047), (14064899157, Int.ofNat 1024), (18359866453, Int.ofNat 2048), (10038367317,
    Int.negSucc 1023), (14333334613, Int.negSucc 4095), (18628301909, Int.negSucc 4095),
    (14081676373, Int.negSucc 1023), (18376643669, Int.negSucc 2047), (10055144533, Int.ofNat
    1024), (14350111829, Int.ofNat 4096), (18645079125, Int.ofNat 4096), (18627183957, Int.ofNat
    1024), (18643961173, Int.negSucc 1023), (14333265237, Int.negSucc 1023), (18628232533,
    Int.negSucc 2047), (14350042453, Int.ofNat 1024), (18645009749, Int.ofNat 2048),
    (18626200917, Int.ofNat 1024), (18642978133, Int.negSucc 1023), (18610472277, Int.negSucc
    1023), (14332282197, Int.negSucc 2047), (18627249493, Int.negSucc 6143), (14349059413,
    Int.ofNat 2048), (18644026709, Int.ofNat 4096), (14316553557, Int.ofNat 1024), (18611520853,
    Int.ofNat 2048), (10038363477, Int.ofNat 1024), (14333330773, Int.ofNat 6144), (18628298069,
    Int.ofNat 8192), (10055140693, Int.negSucc 1023), (14350107989, Int.negSucc 4095),
    (18645075285, Int.negSucc 4095), (14332220757, Int.negSucc 1023), (18627188053, Int.negSucc
    4095), (18375529813, Int.negSucc 1023), (14348997973, Int.ofNat 1024), (18643965269,
    Int.ofNat 2048), (10038302037, Int.ofNat 1024), (14333269333, Int.ofNat 6144), (18628236629,
    Int.ofNat 8192), (14081611093, Int.ofNat 1024), (18376578389, Int.ofNat 2048), (10055079253,
    Int.negSucc 1023), (14350046549, Int.negSucc 4095), (18645013845, Int.negSucc 4095),
    (18357769557, Int.ofNat 1024), (14331237717, Int.negSucc 1023), (18626205013, Int.negSucc
    2047), (18374546773, Int.negSucc 1023), (14348014933, Int.ofNat 1024), (18642982229,
    Int.ofNat 2048), (14063850837, Int.negSucc 2047), (18358818133, Int.negSucc 4095),
    (10037318997, Int.ofNat 2048), (14332286293, Int.ofNat 8192), (18627253589, Int.ofNat 8192),
    (14080628053, Int.ofNat 2048), (18375595349, Int.ofNat 4096), (10054096213, Int.negSucc
    2047), (14349063509, Int.negSucc 8191), (18644030805, Int.negSucc 2047), (9769932117,
    Int.ofNat 1024), (14064899413, Int.ofNat 4096), (18359866709, Int.ofNat 4096), (5743400277,
    Int.negSucc 1023), (10038367573, Int.negSucc 6143), (14333334869, Int.negSucc 12287),
    (18628302165, Int.negSucc 8191), (9786709333, Int.negSucc 1023), (14081676629, Int.negSucc
    4095), (18376643925, Int.negSucc 4095), (5760177493, Int.ofNat 1024), (10055144789,
    Int.ofNat 6144), (14350112085, Int.ofNat 6144), (18645079381, Int.negSucc 4095)],
  [(18628301907, Int.ofNat 2048), (18628236627, Int.negSucc 1535), (18627253587, Int.negSucc 2047),
    (18359866707, Int.ofNat 512), (14333334867, Int.ofNat 1536), (18628302163, Int.ofNat 3072),
    (18628301892, Int.negSucc 1535), (18645079108, Int.ofNat 1536), (18627253572, Int.ofNat
    1536), (18359866692, Int.ofNat 1536), (18628302148, Int.ofNat 2048), (18376643908,
    Int.negSucc 1535), (14350112068, Int.ofNat 1536), (18645079364, Int.ofNat 3072),
    (18628301652, Int.negSucc 1023), (18628297812, Int.negSucc 511), (18628236372, Int.ofNat
    2560), (18645013588, Int.negSucc 1535), (18627253332, Int.negSucc 1023), (18611524692,
    Int.negSucc 2047), (18359866452, Int.ofNat 1024), (14333334612, Int.ofNat 2048),
    (18628301908, Int.negSucc 511), (14350111828, Int.ofNat 1536), (18645079124, Int.ofNat
    3072), (18628232532, Int.ofNat 1536), (18627249492, Int.ofNat 512), (18359862612,
    Int.negSucc 2047), (14333330772, Int.negSucc 1535), (18628298068, Int.negSucc 5119),
    (18611459412, Int.ofNat 1536), (18359801172, Int.negSucc 2559), (14333269332, Int.negSucc
    2047), (18628236628, Int.negSucc 6143), (18376578388, Int.ofNat 1536), (14350046548,
    Int.negSucc 1535), (18645013844, Int.negSucc 3071), (18626205012, Int.ofNat 2048),
    (18610476372, Int.ofNat 2048), (18358818132, Int.negSucc 1535), (14332286292, Int.negSucc
    4607), (18627253588, Int.negSucc 6143), (18343089492, Int.negSucc 511), (14316557652,
    Int.negSucc 1535), (18611524948, Int.negSucc 3071), (14064899412, Int.ofNat 2048),
    (18359866708, Int.ofNat 8704), (10038367572, Int.ofNat 2048), (14333334868, Int.ofNat 6656),
    (18628302164, Int.ofNat 9216), (14081676628, Int.negSucc 1535), (18376643924, Int.negSucc
    3071), (10055144788, Int.ofNat 1536), (14350112084, Int.ofNat 6144), (18645079380,
    Int.negSucc 12287), (18628297797, Int.ofNat 1536), (18645075013, Int.negSucc 1535),
    (18627253317, Int.ofNat 1536), (18644030533, Int.negSucc 1535), (14333334597, Int.negSucc
    1535), (18628301893, Int.negSucc 3071), (14350111813, Int.ofNat 1536), (18645079109,
    Int.ofNat 3072), (18627249477, Int.negSucc 1535), (18359862597, Int.negSucc 1535),
    (18628298053, Int.negSucc 2047), (18376639813, Int.ofNat 1536), (14350107973, Int.negSucc
    1535), (18645075269, Int.negSucc 3071), (18626204997, Int.negSucc 1535), (18358818117,
    Int.negSucc 1535), (14332286277, Int.ofNat 1536), (18627253573, Int.ofNat 1024),
    (18375595333, Int.ofNat 1536), (14349063493, Int.negSucc 1535), (18644030789, Int.negSucc
    3071), (14064899397, Int.ofNat 1536), (18359866693, Int.ofNat 3072), (14333334853, Int.ofNat
    2048), (18628302149, Int.ofNat 4096), (14081676613, Int.negSucc 1535), (18376643909,
    Int.negSucc 3071), (10055144773, Int.ofNat 1536), (14350112069, Int.ofNat 6144),
    (18645079365, Int.ofNat 6144), (18628297557, Int.ofNat 1024), (18627253077, Int.ofNat 1024),
    (14333334357, Int.negSucc 1023), (18628301653, Int.negSucc 2047), (18628293717, Int.negSucc
    1535), (18628232277, Int.negSucc 2559), (18645009493, Int.ofNat 1536), (18627249237,
    Int.negSucc 2559), (18611520597, Int.ofNat 2048), (18359862357, Int.negSucc 1023),
    (14333330517, Int.ofNat 1536), (18628297813, Int.ofNat 7680), (14350107733, Int.negSucc
    1535), (18645075029, Int.negSucc 3071), (18627187797, Int.negSucc 2559), (18643965013,
    Int.ofNat 1536), (14333269077, Int.ofNat 2560), (18628236373, Int.ofNat 5120), (14350046293,
    Int.negSucc 1535), (18645013589, Int.negSucc 3071), (18626204757, Int.negSucc 1023),
    (18610476117, Int.ofNat 2048), (18358817877, Int.negSucc 1023), (14332286037, Int.ofNat
    1024), (18627253333, Int.ofNat 6656), (14349063253, Int.negSucc 1535), (18644030549,
    Int.negSucc 3071), (14316557397, Int.negSucc 2047), (18611524693, Int.negSucc 4095),
    (14064899157, Int.ofNat 1024), (18359866453, Int.ofNat 2048), (14333334613, Int.negSucc
    4607), (18628301909, Int.negSucc 9215), (10055144533, Int.ofNat 1536), (14350111829,
    Int.ofNat 6144), (18645079125, Int.ofNat 6144), (18627245397, Int.ofNat 1536), (18359858517,
    Int.ofNat 1536), (18628293973, Int.ofNat 2048), (18627183957, Int.ofNat 1536), (18611455317,
    Int.negSucc 1535), (18359797077, Int.ofNat 2560), (14333265237, Int.ofNat 512),
    (18628232533, Int.ofNat 3072), (18376574293, Int.negSucc 1535), (14350042453, Int.ofNat
    1536), (18645009749, Int.ofNat 3072), (18626200917, Int.ofNat 1536), (18610472277,
    Int.negSucc 2047), (18358814037, Int.ofNat 2560), (14332282197, Int.negSucc 511),
    (18627249493, Int.negSucc 2047), (18343085397, Int.ofNat 512), (14316553557, Int.ofNat
    1536), (18611520853, Int.ofNat 3072), (14064895317, Int.negSucc 3071), (18359862613,
    Int.negSucc 10751), (10038363477, Int.negSucc 511), (14333330773, Int.negSucc 2559),
    (18628298069, Int.negSucc 7167), (14081672533, Int.ofNat 1536), (18376639829, Int.ofNat
    3072), (10055140693, Int.negSucc 1535), (14350107989, Int.negSucc 6143), (18645075285,
    Int.ofNat 12288), (18626139477, Int.ofNat 1536), (18610410837, Int.negSucc 1535),
    (18358752597, Int.ofNat 2560), (14332220757, Int.negSucc 1023), (18375529813, Int.negSucc
    1535), (14348997973, Int.ofNat 1536), (18643965269, Int.ofNat 3072), (14316492117, Int.ofNat
    1536), (18611459413, Int.ofNat 3072), (14064833877, Int.negSucc 2559), (18359801173,
    Int.negSucc 5119), (10038302037, Int.negSucc 511), (14333269333, Int.negSucc 4095),
    (18628236629, Int.negSucc 6143), (14081611093, Int.ofNat 1536), (18376578389, Int.ofNat
    3072), (10055079253, Int.negSucc 1535), (14350046549, Int.negSucc 6143), (18645013845,
    Int.negSucc 6143), (18609427797, Int.negSucc 2047), (18357769557, Int.ofNat 1024),
    (14331237717, Int.ofNat 1024), (18626205013, Int.negSucc 1023), (18342040917, Int.ofNat
    512), (14315509077, Int.ofNat 3584), (18610476373, Int.ofNat 7168), (14063850837,
    Int.negSucc 2559), (18358818133, Int.negSucc 9727), (10037318997, Int.negSucc 1535),
    (14332286293, Int.negSucc 1535), (18627253589, Int.negSucc 1023), (14080628053, Int.ofNat
    1536), (18375595349, Int.ofNat 3072), (10054096213, Int.negSucc 1535), (14349063509,
    Int.negSucc 6143), (18644030805, Int.ofNat 12288), (14048122197, Int.negSucc 511),
    (18343089493, Int.negSucc 1023), (10021590357, Int.negSucc 1535), (14316557653, Int.negSucc
    6143), (18611524949, Int.negSucc 6143), (9769932117, Int.ofNat 1536), (14064899413,
    Int.ofNat 10752), (18359866709, Int.ofNat 15360), (5743400277, Int.ofNat 512), (10038367573,
    Int.ofNat 1536), (14333334869, Int.ofNat 4096), (18628302165, Int.ofNat 6144), (9786709333,
    Int.negSucc 1535), (14081676629, Int.negSucc 6143), (18376643925, Int.negSucc 6143),
    (5760177493, Int.ofNat 1536), (10055144789, Int.ofNat 9216), (18645079381, Int.negSucc
    24575)],
  [(18628301892, Int.ofNat 1536), (18645079108, Int.negSucc 1535), (18359866692, Int.negSucc 1535),
    (14333334852, Int.ofNat 1536), (18628302148, Int.ofNat 3072), (18376643908, Int.ofNat 1536),
    (14350112068, Int.negSucc 1535), (18645079364, Int.negSucc 3071), (18628236372, Int.negSucc
    1023), (18645013588, Int.ofNat 1536), (18611524692, Int.negSucc 1535), (18359866452,
    Int.negSucc 511), (14333334612, Int.ofNat 2048), (18628301908, Int.ofNat 9728),
    (14350111828, Int.negSucc 1535), (18645079124, Int.negSucc 3071), (18628171092, Int.negSucc
    511), (18627188052, Int.negSucc 511), (18359801172, Int.ofNat 2048), (14333269332,
    Int.negSucc 1535), (18628236628, Int.negSucc 2047), (18376578388, Int.negSucc 1535),
    (14350046548, Int.ofNat 1536), (18645013844, Int.ofNat 3072), (18358818132, Int.ofNat 512),
    (14332286292, Int.negSucc 511), (18627253588, Int.negSucc 5119), (18343089492, Int.ofNat
    1536), (14316557652, Int.negSucc 1535), (18611524948, Int.negSucc 3071), (14064899412,
    Int.negSucc 2047), (18359866708, Int.negSucc 10751), (10038367572, Int.ofNat 2048),
    (14333334868, Int.ofNat 8704), (18628302164, Int.ofNat 1024), (14081676628, Int.ofNat 1536),
    (18376643924, Int.ofNat 3072), (10055144788, Int.negSucc 1535), (14350112084, Int.negSucc
    6143), (18645079380, Int.ofNat 12288), (18628297797, Int.negSucc 1535), (18645075013,
    Int.ofNat 1536), (18627253317, Int.negSucc 1023), (18644030533, Int.ofNat 1536),
    (14333334597, Int.ofNat 2048), (18628301893, Int.ofNat 4096), (14350111813, Int.negSucc
    1535), (18645079109, Int.negSucc 3071), (18359862597, Int.ofNat 1536), (14333330757,
    Int.negSucc 1535), (18628298053, Int.negSucc 3071), (18376639813, Int.negSucc 1535),
    (14350107973, Int.ofNat 1536), (18645075269, Int.ofNat 3072), (18627188037, Int.negSucc
    511), (14333269317, Int.negSucc 511), (18628236613, Int.negSucc 1023), (18626204997,
    Int.negSucc 511), (18358818117, Int.ofNat 1536), (14332286277, Int.negSucc 1535),
    (18627253573, Int.negSucc 3071), (18375595333, Int.negSucc 1535), (14349063493, Int.ofNat
    1536), (18644030789, Int.ofNat 3072), (14064899397, Int.negSucc 1535), (18359866693,
    Int.negSucc 3071), (10038367557, Int.ofNat 2048), (14333334853, Int.ofNat 8192),
    (18628302149, Int.ofNat 8192), (14081676613, Int.ofNat 1536), (18376643909, Int.ofNat 3072),
    (10055144773, Int.negSucc 1535), (14350112069, Int.negSucc 6143), (18645079365, Int.negSucc
    6143), (18645074773, Int.negSucc 511), (18628301653, Int.negSucc 511), (14350111573,
    Int.ofNat 512), (18645078869, Int.ofNat 1024), (18628232277, Int.ofNat 1536), (18645009493,
    Int.negSucc 1023), (18627249237, Int.negSucc 511), (18644026453, Int.ofNat 512),
    (18611520597, Int.ofNat 1536), (14333330517, Int.negSucc 2047), (18628297813, Int.negSucc
    10751), (18376639573, Int.ofNat 512), (14350107733, Int.ofNat 512), (18645075029, Int.ofNat
    1024), (18627187797, Int.ofNat 1024), (18643965013, Int.negSucc 1535), (18611459157,
    Int.negSucc 511), (14333269077, Int.negSucc 1535), (18628236373, Int.negSucc 2559),
    (14350046293, Int.ofNat 1024), (18645013589, Int.ofNat 2048), (18610476117, Int.ofNat 1536),
    (14332286037, Int.negSucc 1535), (18627253333, Int.negSucc 8191), (14349063253, Int.ofNat
    1024), (18644030549, Int.ofNat 2048), (18343089237, Int.ofNat 512), (14316557397,
    Int.negSucc 2047), (18611524693, Int.negSucc 3071), (14064899157, Int.negSucc 511),
    (18359866453, Int.negSucc 511), (10038367317, Int.ofNat 2048), (14333334613, Int.ofNat
    13824), (18628301909, Int.ofNat 19456), (14081676373, Int.negSucc 511), (18376643669,
    Int.negSucc 1023), (10055144533, Int.negSucc 511), (14350111829, Int.negSucc 2047),
    (18645079125, Int.ofNat 4096), (18627183957, Int.ofNat 512), (18359797077, Int.negSucc
    1535), (14333265237, Int.ofNat 2048), (18628232533, Int.ofNat 4096), (18376574293, Int.ofNat
    1024), (14350042453, Int.negSucc 1023), (18645009749, Int.negSucc 2047), (18626200917,
    Int.ofNat 512), (18627249493, Int.ofNat 5120), (18375591253, Int.negSucc 511), (14349059413,
    Int.ofNat 512), (18644026709, Int.ofNat 1024), (18343085397, Int.negSucc 1535),
    (14316553557, Int.ofNat 1536), (18611520853, Int.ofNat 3072), (14064895317, Int.ofNat 1536),
    (18359862613, Int.ofNat 9728), (10038363477, Int.negSucc 2047), (14333330773, Int.negSucc
    9727), (18628298069, Int.negSucc 3071), (14081672533, Int.negSucc 1023), (18376639829,
    Int.negSucc 2047), (10055140693, Int.ofNat 1024), (14350107989, Int.ofNat 4096),
    (18645075285, Int.negSucc 14335), (18627122517, Int.ofNat 512), (18611393877, Int.ofNat
    512), (18626139477, Int.ofNat 512), (18610410837, Int.ofNat 512), (18358752597, Int.negSucc
    1535), (14332220757, Int.ofNat 1024), (18627188053, Int.ofNat 1024), (18375529813, Int.ofNat
    1536), (14348997973, Int.negSucc 1535), (18643965269, Int.negSucc 3071), (18343023957,
    Int.negSucc 511), (18611459413, Int.negSucc 1023), (14064833877, Int.ofNat 2048),
    (18359801173, Int.ofNat 3584), (10038302037, Int.negSucc 2047), (14333269333, Int.negSucc
    7679), (18628236629, Int.negSucc 7167), (14081611093, Int.negSucc 1023), (18376578389,
    Int.negSucc 2047), (10055079253, Int.ofNat 1024), (14350046549, Int.ofNat 4096),
    (18645013845, Int.negSucc 2047), (18626205013, Int.ofNat 4096), (18342040917, Int.negSucc
    2047), (14315509077, Int.ofNat 2048), (18610476373, Int.ofNat 3072), (14063850837, Int.ofNat
    2048), (18358818133, Int.ofNat 10240), (10037318997, Int.negSucc 2047), (14332286293,
    Int.negSucc 13311), (18627253589, Int.negSucc 10239), (14080628053, Int.negSucc 1023),
    (18375595349, Int.negSucc 2047), (10054096213, Int.ofNat 1024), (14349063509, Int.ofNat
    4096), (18644030805, Int.negSucc 20479), (14048122197, Int.ofNat 2048), (18343089493,
    Int.ofNat 4096), (10021590357, Int.negSucc 2047), (14316557653, Int.negSucc 7167),
    (18611524949, Int.negSucc 6143), (9769932117, Int.negSucc 2047), (14064899413, Int.negSucc
    14335), (18359866709, Int.negSucc 20479), (5743400277, Int.ofNat 2048), (10038367573,
    Int.ofNat 13312), (14333334869, Int.ofNat 20480), (18628302165, Int.ofNat 4096),
    (9786709333, Int.ofNat 1024), (14081676629, Int.ofNat 4096), (18376643925, Int.ofNat 4096),
    (5760177493, Int.negSucc 1023), (10055144789, Int.negSucc 6143), (14350112085, Int.ofNat
    12288), (18645079381, Int.ofNat 40960)],
  [(18628302148, Int.ofNat 2560), (18628301908, Int.negSucc 1023), (18628236628, Int.ofNat 1024),
    (18627253588, Int.ofNat 1024), (18611524948, Int.negSucc 2559), (18359866708, Int.negSucc
    2559), (14333334868, Int.negSucc 1023), (18628302164, Int.negSucc 9215), (18611524933,
    Int.negSucc 2559), (14333334853, Int.ofNat 2560), (18628302149, Int.ofNat 5120),
    (18628297557, Int.negSucc 511), (18645074773, Int.ofNat 512), (18611524437, Int.negSucc
    511), (14333334357, Int.ofNat 512), (18628301653, Int.ofNat 1536), (14350111573, Int.negSucc
    511), (18645078869, Int.negSucc 1023), (18628232277, Int.ofNat 512), (18645009493,
    Int.negSucc 511), (18627249237, Int.ofNat 512), (18644026453, Int.negSucc 511),
    (18359862357, Int.ofNat 512), (14333330517, Int.negSucc 1023), (18628297813, Int.negSucc
    511), (18376639573, Int.negSucc 511), (14350107733, Int.ofNat 1024), (18645075029, Int.ofNat
    2048), (18611459157, Int.ofNat 512), (14333269077, Int.negSucc 511), (18628236373,
    Int.negSucc 1535), (14350046293, Int.ofNat 512), (18645013589, Int.ofNat 1024),
    (18610476117, Int.ofNat 512), (14332286037, Int.negSucc 511), (18627253333, Int.negSucc
    511), (14349063253, Int.ofNat 512), (18644030549, Int.ofNat 1024), (18343089237, Int.ofNat
    512), (14316557397, Int.negSucc 1023), (18611524693, Int.ofNat 512), (14064899157,
    Int.negSucc 511), (18359866453, Int.negSucc 1535), (10038367317, Int.ofNat 1024),
    (14333334613, Int.ofNat 3584), (18628301909, Int.ofNat 7168), (14081676373, Int.ofNat 512),
    (18376643669, Int.ofNat 1024), (10055144533, Int.negSucc 1023), (14350111829, Int.negSucc
    4095), (18645079125, Int.negSucc 10239), (18359797077, Int.negSucc 511), (14333265237,
    Int.ofNat 512), (18628232533, Int.ofNat 1024), (18376574293, Int.ofNat 512), (14350042453,
    Int.negSucc 511), (18645009749, Int.negSucc 1023), (18358814037, Int.negSucc 511),
    (14332282197, Int.ofNat 512), (18627249493, Int.negSucc 511), (18375591253, Int.ofNat 512),
    (14349059413, Int.negSucc 511), (18644026709, Int.negSucc 1023), (14064895317, Int.ofNat
    512), (18359862613, Int.negSucc 511), (10038363477, Int.negSucc 511), (14333330773,
    Int.negSucc 2047), (18628298069, Int.negSucc 2047), (14081672533, Int.negSucc 511),
    (18376639829, Int.negSucc 1023), (10055140693, Int.ofNat 512), (14350107989, Int.ofNat
    2048), (18645075285, Int.ofNat 2048), (18627188053, Int.negSucc 1023), (18343023957,
    Int.negSucc 511), (14316492117, Int.ofNat 512), (14064833877, Int.ofNat 512), (18359801173,
    Int.ofNat 1536), (10038302037, Int.negSucc 511), (14333269333, Int.negSucc 2559),
    (18628236629, Int.negSucc 7167), (14081611093, Int.negSucc 511), (18376578389, Int.negSucc
    1023), (10055079253, Int.ofNat 512), (14350046549, Int.ofNat 2048), (18645013845, Int.ofNat
    8192), (18626205013, Int.negSucc 1023), (18342040917, Int.negSucc 511), (14315509077,
    Int.ofNat 512), (18610476373, Int.negSucc 1535), (14063850837, Int.ofNat 512), (18358818133,
    Int.ofNat 1536), (10037318997, Int.negSucc 511), (18627253589, Int.negSucc 2047),
    (14080628053, Int.negSucc 511), (18375595349, Int.negSucc 1023), (10054096213, Int.ofNat
    512), (14349063509, Int.ofNat 2048), (18644030805, Int.ofNat 8192), (18594747733, Int.ofNat
    2560), (14048122197, Int.ofNat 512), (18343089493, Int.ofNat 2048), (10021590357,
    Int.negSucc 511), (14316557653, Int.negSucc 3583), (18611524949, Int.ofNat 2048),
    (9769932117, Int.negSucc 511), (14064899413, Int.negSucc 3583), (18359866709, Int.negSucc
    5119), (5743400277, Int.ofNat 512), (10038367573, Int.ofNat 3584), (14333334869, Int.ofNat
    5120), (9786709333, Int.ofNat 512), (14081676629, Int.ofNat 2048), (18376643925, Int.ofNat
    2048), (5760177493, Int.negSucc 511), (10055144789, Int.negSucc 3071), (14350112085,
    Int.negSucc 12287), (18645079381, Int.negSucc 16383)],
  [(18628302148, Int.ofNat 512), (18628236628, Int.negSucc 511), (18611524948, Int.negSucc 511),
    (14333334868, Int.ofNat 512), (18628302164, Int.ofNat 1024), (18628301893, Int.negSucc
    1023), (18627253573, Int.negSucc 1023), (18611524933, Int.negSucc 511), (18359866693,
    Int.ofNat 1024), (14333334853, Int.negSucc 1535), (18628302149, Int.ofNat 8192),
    (18628297813, Int.negSucc 511), (18611524693, Int.ofNat 1536), (18359866453, Int.ofNat
    1024), (14333334613, Int.ofNat 512), (18628301909, Int.ofNat 4096), (18627249493, Int.ofNat
    512), (18359862613, Int.ofNat 512), (18628298069, Int.negSucc 4095), (18627188053, Int.ofNat
    512), (18611459413, Int.ofNat 512), (18628236629, Int.negSucc 7167), (18610476373, Int.ofNat
    512), (18358818133, Int.ofNat 512), (14332286293, Int.negSucc 1023), (18627253589,
    Int.negSucc 2047), (18594747733, Int.ofNat 512), (18343089493, Int.negSucc 1535),
    (14316557653, Int.ofNat 1024), (18611524949, Int.negSucc 5119), (18091431253, Int.negSucc
    1023), (14064899413, Int.ofNat 1024), (18359866709, Int.negSucc 5119), (14333334869,
    Int.ofNat 14336), (18628302165, Int.ofNat 28672)],
  [(18628236628, Int.ofNat 3584), (18359866708, Int.ofNat 3584), (14333334868, Int.negSucc 3583),
    (18628302164, Int.negSucc 7167), (18627188053, Int.negSucc 3583), (18611459413, Int.negSucc
    3583), (18628236629, Int.ofNat 1024), (18358818133, Int.negSucc 3583), (14332286293,
    Int.ofNat 3584), (18627253589, Int.ofNat 7168), (18343089493, Int.negSucc 3583),
    (14316557653, Int.ofNat 3584), (18611524949, Int.ofNat 7168), (18359866709, Int.ofNat 1024),
    (14333334869, Int.negSucc 1023), (18628302165, Int.negSucc 2047)]
]

/-- Expanded label coefficients for slot 3. -/
@[expose] def sdTraceLabel132Data3 : List LinComb :=
  sdTraceLabel132Packed3.map fun b => b.map fun (c, a) =>
    (List.ofFn (fun j : Fin 9 => (Int.ofNat (c / 16 ^ j.val % 16)) - 4), [a])

private theorem label_slot3_block0 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (0 * 12)).take 12) =
      sdTraceLabel132Data3.getD 0 [] := by
  decide +kernel

private theorem label_slot3_block1 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (1 * 12)).take 12) =
      sdTraceLabel132Data3.getD 1 [] := by
  decide +kernel

private theorem label_slot3_block2 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (2 * 12)).take 12) =
      sdTraceLabel132Data3.getD 2 [] := by
  decide +kernel

private theorem label_slot3_block3 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (3 * 12)).take 12) =
      sdTraceLabel132Data3.getD 3 [] := by
  decide +kernel

private theorem label_slot3_block4 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (4 * 12)).take 12) =
      sdTraceLabel132Data3.getD 4 [] := by
  decide +kernel

private theorem label_slot3_block5 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (5 * 12)).take 12) =
      sdTraceLabel132Data3.getD 5 [] := by
  decide +kernel

private theorem label_slot3_block6 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (6 * 12)).take 12) =
      sdTraceLabel132Data3.getD 6 [] := by
  decide +kernel

private theorem label_slot3_block7 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (7 * 12)).take 12) =
      sdTraceLabel132Data3.getD 7 [] := by
  decide +kernel

private theorem label_slot3_block8 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (8 * 12)).take 12) =
      sdTraceLabel132Data3.getD 8 [] := by
  decide +kernel

private theorem label_slot3_block9 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (9 * 12)).take 12) =
      sdTraceLabel132Data3.getD 9 [] := by
  decide +kernel

private theorem label_slot3_block10 :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (10 * 12)).take 12) =
      sdTraceLabel132Data3.getD 10 [] := by
  decide +kernel

/-- Exact substitution check for every label block in slot 3. -/
theorem sdTraceLabelBlockFast_eq_label132_3 (b : Fin 11) :
    sdTraceLabelBlockFast 1 3 ((sdTraceGram132Collapsed3.drop (b.val * 12)).take 12) =
      sdTraceLabel132Data3.getD b.val [] := by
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
