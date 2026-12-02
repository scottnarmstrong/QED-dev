/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelFast
public import QED.ThreeLoopD.SetDTraceCov213Gram3

/-!
# Laurent label expansions for ordering 213, insertion slot 3

The collapsed Gram terms and their coefficient blocks are certified by
kernel computation. Each block contains at most twelve Gram terms.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- Sorted, combined Gram terms for slot 3. -/
@[expose] def sdTraceGram213Collapsed3 : LinComb := [
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 49], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 14, Int.ofNat 49, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 15, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 16, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 25], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 49], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 49, Int.ofNat 60], [Int.negSucc 383]),
  ([Int.ofNat 0, Int.ofNat 25, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 26, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 0, Int.ofNat 27, Int.ofNat 60], [Int.ofNat 128]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 4, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 512]),
  ([Int.ofNat 1, Int.ofNat 5], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 5, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 1, Int.ofNat 25], [Int.negSucc 1279]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 49, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 25, Int.ofNat 60], [Int.negSucc 1279]),
  ([Int.ofNat 1, Int.ofNat 26], [Int.ofNat 768]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 38, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 1, Int.ofNat 26, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 1, Int.ofNat 27], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 1, Int.ofNat 27, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 3], [Int.ofNat 1024]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 49], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 49, Int.ofNat 60], [Int.ofNat 512]),
  ([Int.ofNat 2, Int.ofNat 3, Int.ofNat 60], [Int.ofNat 1024]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 38], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 4, Int.ofNat 38, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 5], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 5, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 2, Int.ofNat 14], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 49], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 49, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 14, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 15], [Int.ofNat 1792]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38], [Int.ofNat 1280]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 1280]),
  ([Int.ofNat 2, Int.ofNat 15, Int.ofNat 60], [Int.ofNat 1792]),
  ([Int.ofNat 2, Int.ofNat 16], [Int.ofNat 256]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 2, Int.ofNat 16, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 3], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 4, Int.ofNat 16, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 5, Int.ofNat 15, Int.ofNat 60], [Int.negSucc 1023]),
  ([Int.ofNat 3, Int.ofNat 13], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 49, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 13, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 15, Int.ofNat 27, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 16, Int.ofNat 26, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 49], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 49, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 3, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 4], [Int.ofNat 768]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 14], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 14, Int.ofNat 60], [Int.negSucc 511]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 25], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 5, Int.ofNat 25, Int.ofNat 60], [Int.ofNat 1024]),
  ([Int.ofNat 4, Int.ofNat 13], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 38, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 13, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 14, Int.ofNat 27, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 16, Int.ofNat 25, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 38], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 256]),
  ([Int.ofNat 4, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 5], [Int.negSucc 2303]),
  ([Int.ofNat 5, Int.ofNat 13], [Int.negSucc 1279]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37], [Int.negSucc 767]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 767]),
  ([Int.ofNat 5, Int.ofNat 13, Int.ofNat 60], [Int.negSucc 1279]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 14, Int.ofNat 26, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 15, Int.ofNat 25, Int.ofNat 60], [Int.negSucc 255]),
  ([Int.ofNat 5, Int.ofNat 37], [Int.negSucc 1279]),
  ([Int.ofNat 5, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 1279]),
  ([Int.ofNat 5, Int.ofNat 60], [Int.negSucc 2303]),
  ([Int.ofNat 14], [Int.ofNat 768]),
  ([Int.ofNat 14, Int.ofNat 49], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 49, Int.ofNat 60], [Int.ofNat 384]),
  ([Int.ofNat 14, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 15], [Int.ofNat 768]),
  ([Int.ofNat 15, Int.ofNat 38], [Int.ofNat 896]),
  ([Int.ofNat 15, Int.ofNat 38, Int.ofNat 60], [Int.ofNat 896]),
  ([Int.ofNat 15, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 16], [Int.ofNat 384]),
  ([Int.ofNat 16, Int.ofNat 37], [Int.negSucc 127]),
  ([Int.ofNat 16, Int.ofNat 37, Int.ofNat 60], [Int.negSucc 127]),
  ([Int.ofNat 16, Int.ofNat 60], [Int.ofNat 384]),
  ([Int.ofNat 25], [Int.negSucc 1535]),
  ([Int.ofNat 25, Int.ofNat 49], [Int.negSucc 639]),
  ([Int.ofNat 25, Int.ofNat 49, Int.ofNat 60], [Int.negSucc 639]),
  ([Int.ofNat 25, Int.ofNat 60], [Int.negSucc 1535]),
  ([Int.ofNat 26], [Int.ofNat 768]),
  ([Int.ofNat 26, Int.ofNat 38], [Int.negSucc 127]),
  ([Int.ofNat 26, Int.ofNat 38, Int.ofNat 60], [Int.negSucc 127]),
  ([Int.ofNat 26, Int.ofNat 60], [Int.ofNat 768]),
  ([Int.ofNat 27], [Int.ofNat 384]),
  ([Int.ofNat 27, Int.ofNat 37], [Int.ofNat 384]),
  ([Int.ofNat 27, Int.ofNat 37, Int.ofNat 60], [Int.ofNat 384]),
  ([Int.ofNat 27, Int.ofNat 60], [Int.ofNat 384])
]

/-- The blockwise contractions merge to the stated Gram terms. -/
theorem sdTraceGram213Collapsed_eq_3 :
    LinComb.sumTree 14 sdTraceGram213Data3 = sdTraceGram213Collapsed3 := by
  decide +kernel

/-- Packed input labels for slot 3, before dividing by 16. -/
@[expose] def sdTraceLabel213Packed3 : List (List (ℕ × ℤ)) := [
  [(18879960388, Int.ofNat 1024), (18879894868, Int.negSucc 511), (18863183188, Int.negSucc 1023),
    (18611524948, Int.negSucc 511), (14584993108, Int.ofNat 512), (18879960404, Int.ofNat 2048),
    (18879960133, Int.negSucc 1535), (18878911813, Int.negSucc 511), (18863183173, Int.negSucc
    1023), (18611524933, Int.ofNat 1536), (14584993093, Int.negSucc 1023), (18879960389,
    Int.negSucc 2047), (18879956053, Int.negSucc 511), (18863182933, Int.ofNat 1024),
    (18611524693, Int.ofNat 1536), (14584992853, Int.ofNat 512), (18878907733, Int.ofNat 512),
    (18611520853, Int.ofNat 512), (18879956309, Int.negSucc 1023), (18878846293, Int.ofNat 512),
    (18863117653, Int.ofNat 512), (18862134613, Int.ofNat 1024), (14583944533, Int.negSucc
    1023), (18878911829, Int.negSucc 2047), (18846405973, Int.ofNat 1024), (18594747733,
    Int.negSucc 511), (14568215893, Int.ofNat 512), (18863183189, Int.negSucc 1023),
    (18343089493, Int.negSucc 1535), (14316557653, Int.ofNat 512), (18611524949, Int.ofNat
    2048), (14584993109, Int.ofNat 1024), (18879960405, Int.ofNat 2048)],
  [(18879960147, Int.ofNat 1024), (18878911827, Int.negSucc 1023), (18611524947, Int.negSucc 1023),
    (18879960403, Int.ofNat 2048), (19148395588, Int.negSucc 511), (18879960388, Int.ofNat 512),
    (14853428548, Int.negSucc 511), (19148395844, Int.negSucc 1023), (18879956052, Int.negSucc
    2047), (18878911572, Int.negSucc 1023), (19131618388, Int.ofNat 512), (14584992852,
    Int.ofNat 1024), (18879960148, Int.ofNat 6656), (19148395604, Int.ofNat 4096), (18878907732,
    Int.ofNat 2048), (18611520852, Int.ofNat 2048), (18879956308, Int.negSucc 4095),
    (18879894868, Int.negSucc 2559), (18877863252, Int.ofNat 1024), (18610476372, Int.ofNat
    1024), (14583944532, Int.negSucc 1023), (18878911828, Int.negSucc 8191), (18863183188,
    Int.negSucc 511), (14836651348, Int.ofNat 512), (19131618644, Int.ofNat 1024), (14316557652,
    Int.negSucc 1023), (18611524948, Int.negSucc 5119), (14584993108, Int.ofNat 5120),
    (18879960404, Int.ofNat 10240), (14853428564, Int.ofNat 4096), (19148395860, Int.ofNat
    8192), (19148391493, Int.ofNat 512), (18879960133, Int.ofNat 512), (19148395589, Int.negSucc
    1023), (18879956293, Int.negSucc 511), (14853424453, Int.ofNat 512), (19148391749, Int.ofNat
    1024), (18878911813, Int.negSucc 511), (18611524933, Int.negSucc 511), (18879960389,
    Int.ofNat 2048), (14853428549, Int.negSucc 1023), (19148395845, Int.negSucc 2047),
    (18879951957, Int.ofNat 1024), (18878907477, Int.ofNat 1024), (19131614293, Int.negSucc
    511), (14584988757, Int.negSucc 1023), (18879956053, Int.negSucc 7167), (19148391509,
    Int.negSucc 4095), (18878911573, Int.negSucc 2047), (19131618389, Int.ofNat 1024),
    (18611524693, Int.negSucc 511), (14584992853, Int.ofNat 2560), (18879960149, Int.ofNat
    10240), (19148395605, Int.ofNat 8192), (18878903637, Int.negSucc 1023), (18611516757,
    Int.negSucc 1023), (18879952213, Int.ofNat 2048), (18879890773, Int.ofNat 2048),
    (18877859157, Int.negSucc 1023), (18610472277, Int.negSucc 1023), (14583940437, Int.ofNat
    1024), (18878907733, Int.ofNat 8704), (18863179093, Int.ofNat 512), (14836647253,
    Int.negSucc 511), (19131614549, Int.negSucc 1023), (14316553557, Int.ofNat 1024),
    (18611520853, Int.ofNat 5120), (14584989013, Int.negSucc 4607), (18879956309, Int.negSucc
    10239), (14853424469, Int.negSucc 4095), (19148391765, Int.negSucc 8191), (18878846293,
    Int.ofNat 512), (18863117653, Int.ofNat 512), (18879894869, Int.negSucc 4095), (18877863253,
    Int.ofNat 2048), (18610476373, Int.ofNat 3072), (14583944533, Int.negSucc 3071),
    (18878911829, Int.negSucc 14335), (18594747733, Int.ofNat 512), (14568215893, Int.negSucc
    511), (18863183189, Int.negSucc 2047), (14836651349, Int.ofNat 1024), (19131618645,
    Int.ofNat 2048), (18343089493, Int.ofNat 512), (14316557653, Int.negSucc 2559),
    (18611524949, Int.negSucc 7167), (14584993109, Int.ofNat 10240), (18879960405, Int.ofNat
    12288), (14853428565, Int.ofNat 8192), (19148395861, Int.ofNat 16384)],
  [(18879894867, Int.negSucc 511), (18611524947, Int.negSucc 511), (14584993107, Int.ofNat 512),
    (18879960403, Int.ofNat 1024), (18879960132, Int.negSucc 1023), (19148395588, Int.ofNat
    512), (18878911812, Int.ofNat 512), (18611524932, Int.ofNat 1024), (14584993092, Int.negSucc
    511), (18879960388, Int.negSucc 5631), (14853428548, Int.ofNat 512), (19148395844, Int.ofNat
    1024), (18879956052, Int.ofNat 512), (18863182932, Int.ofNat 512), (19131618388, Int.negSucc
    511), (18611524692, Int.ofNat 1024), (14584992852, Int.negSucc 511), (18879960148, Int.ofNat
    2560), (19148395604, Int.negSucc 4095), (18879890772, Int.ofNat 512), (18878907732,
    Int.negSucc 511), (14584989012, Int.negSucc 511), (18879956308, Int.ofNat 3072),
    (18878846292, Int.ofNat 512), (18863117652, Int.ofNat 512), (18879894868, Int.negSucc 1023),
    (18863183188, Int.ofNat 512), (14836651348, Int.negSucc 511), (19131618644, Int.negSucc
    1023), (18343089492, Int.negSucc 1023), (14316557652, Int.ofNat 1024), (18611524948,
    Int.ofNat 1536), (14584993108, Int.ofNat 512), (18879960404, Int.ofNat 5120), (14853428564,
    Int.negSucc 4095), (19148395860, Int.negSucc 8191), (18879956037, Int.ofNat 1024),
    (19148391493, Int.negSucc 511), (19147347013, Int.negSucc 1023), (18879960133, Int.negSucc
    2047), (14853428293, Int.ofNat 1024), (19148395589, Int.ofNat 3072), (18878907717,
    Int.negSucc 511), (18611520837, Int.negSucc 1023), (14584988997, Int.ofNat 512),
    (18879956293, Int.ofNat 5632), (14853424453, Int.negSucc 511), (19148391749, Int.negSucc
    1023), (19147281733, Int.ofNat 1024), (14853363013, Int.negSucc 1023), (19148330309,
    Int.negSucc 2047), (18878911813, Int.ofNat 1024), (19147347269, Int.negSucc 2047),
    (18611524933, Int.ofNat 2048), (14584993093, Int.negSucc 1023), (18879960389, Int.negSucc
    11263), (14853428549, Int.ofNat 3072), (19148395845, Int.ofNat 6144), (18879951957,
    Int.negSucc 511), (18863178837, Int.negSucc 511), (19131614293, Int.ofNat 512),
    (18611520597, Int.negSucc 1023), (14584988757, Int.ofNat 512), (18879956053, Int.negSucc
    1535), (19148391509, Int.ofNat 4096), (19130569813, Int.ofNat 1024), (18878911573, Int.ofNat
    1024), (19147347029, Int.ofNat 2048), (18863182933, Int.ofNat 1024), (14836651093,
    Int.negSucc 1023), (19131618389, Int.negSucc 3071), (18611524693, Int.ofNat 2048),
    (14584992853, Int.negSucc 2047), (18879960149, Int.ofNat 3072), (14853428309, Int.negSucc
    2047), (19148395605, Int.negSucc 12287), (18878903637, Int.ofNat 512), (18611516757,
    Int.ofNat 512), (18879952213, Int.negSucc 4095), (18878842197, Int.negSucc 511),
    (18863113557, Int.negSucc 511), (18878907733, Int.negSucc 1023), (18863179093, Int.negSucc
    511), (14836647253, Int.ofNat 512), (19131614549, Int.ofNat 1024), (18343085397, Int.ofNat
    1024), (14316553557, Int.negSucc 1023), (18611520853, Int.negSucc 3583), (14584989013,
    Int.ofNat 512), (18879956309, Int.ofNat 5120), (14853424469, Int.ofNat 4096), (19148391765,
    Int.ofNat 8192), (19130504533, Int.negSucc 1023), (19147281749, Int.negSucc 2047),
    (18863117653, Int.ofNat 1024), (14836585813, Int.ofNat 1024), (19131553109, Int.ofNat 2048),
    (14584927573, Int.ofNat 1024), (18879894869, Int.ofNat 2048), (14853363029, Int.ofNat 2048),
    (19148330325, Int.ofNat 4096), (19130570069, Int.ofNat 2048), (18878911829, Int.ofNat 2048),
    (19147347285, Int.ofNat 4096), (18863183189, Int.ofNat 1024), (14836651349, Int.negSucc
    3071), (19131618645, Int.negSucc 6143), (18343089493, Int.negSucc 2047), (14316557653,
    Int.ofNat 2048), (18611524949, Int.ofNat 5120), (14584993109, Int.negSucc 3071),
    (18879960405, Int.ofNat 2048), (14853428565, Int.negSucc 12287), (19148395861, Int.negSucc
    24575)],
  [(18879960132, Int.negSucc 511), (18879894852, Int.ofNat 512), (18879960388, Int.negSucc 1023),
    (18879959892, Int.negSucc 2047), (18879894612, Int.ofNat 3072), (18878911572, Int.ofNat
    2048), (18863182932, Int.ofNat 512), (18611524692, Int.ofNat 1536), (14584992852,
    Int.negSucc 1023), (18879960148, Int.negSucc 8191), (18879829332, Int.negSucc 1023),
    (18878846292, Int.negSucc 2047), (18863117652, Int.negSucc 511), (18611459412, Int.negSucc
    1535), (14584927572, Int.ofNat 1024), (18879894868, Int.ofNat 6144), (18878911828, Int.ofNat
    4096), (18863183188, Int.ofNat 1024), (18611524948, Int.ofNat 3072), (14584993108,
    Int.negSucc 2047), (18879960404, Int.negSucc 8191), (18878911557, Int.negSucc 1023),
    (19147347013, Int.ofNat 1024), (18863182917, Int.ofNat 512), (14584992837, Int.ofNat 512),
    (18879960133, Int.ofNat 1024), (14853428293, Int.negSucc 1023), (19148395589, Int.negSucc
    2047), (18878846277, Int.ofNat 1024), (19147281733, Int.negSucc 1023), (18863117637,
    Int.negSucc 511), (14584927557, Int.negSucc 511), (18879894853, Int.negSucc 1023),
    (14853363013, Int.ofNat 1024), (19148330309, Int.ofNat 2048), (18878911813, Int.negSucc
    2047), (19147347269, Int.ofNat 2048), (18863183173, Int.ofNat 1024), (14584993093, Int.ofNat
    1024), (18879960389, Int.ofNat 2048), (14853428549, Int.negSucc 2047), (19148395845,
    Int.negSucc 4095), (18879955797, Int.ofNat 1024), (18878911317, Int.ofNat 2048),
    (18863182677, Int.ofNat 1024), (14584992597, Int.negSucc 1023), (18879959893, Int.negSucc
    2047), (18879890517, Int.negSucc 1023), (18878907477, Int.negSucc 1023), (18611520597,
    Int.negSucc 1023), (18879956053, Int.ofNat 4096), (18878846037, Int.negSucc 3071),
    (18863117397, Int.negSucc 2047), (14584927317, Int.ofNat 1024), (18879894613, Int.ofNat
    2048), (18877862997, Int.negSucc 2047), (19130569813, Int.negSucc 1023), (14583944277,
    Int.ofNat 2048), (18878911573, Int.ofNat 11264), (19147347029, Int.negSucc 2047),
    (18846405717, Int.negSucc 511), (18594747477, Int.negSucc 511), (14568215637, Int.ofNat
    512), (18863182933, Int.ofNat 3072), (14836651093, Int.ofNat 1024), (19131618389, Int.ofNat
    2048), (14316557397, Int.ofNat 512), (18611524693, Int.ofNat 1024), (14584992853,
    Int.negSucc 5119), (18879960149, Int.negSucc 10239), (14853428309, Int.ofNat 2048),
    (19148395605, Int.ofNat 4096), (18878842197, Int.ofNat 1024), (18611455317, Int.ofNat 1024),
    (18879890773, Int.negSucc 2047), (18878907733, Int.negSucc 2047), (18611520853, Int.negSucc
    2047), (18879956309, Int.ofNat 4096), (18878780757, Int.ofNat 1024), (18863052117, Int.ofNat
    1024), (18877797717, Int.ofNat 2048), (19130504533, Int.ofNat 1024), (14583878997,
    Int.negSucc 2047), (18878846293, Int.negSucc 9215), (19147281749, Int.ofNat 2048),
    (18846340437, Int.ofNat 512), (18594682197, Int.ofNat 512), (14568150357, Int.negSucc 511),
    (18863117653, Int.negSucc 3071), (14836585813, Int.negSucc 1023), (19131553109, Int.negSucc
    2047), (14316492117, Int.negSucc 511), (18611459413, Int.negSucc 1023), (14584927573,
    Int.ofNat 3072), (18879894869, Int.ofNat 6144), (14853363029, Int.negSucc 2047),
    (19148330325, Int.negSucc 4095), (18877863253, Int.negSucc 4095), (19130570069, Int.negSucc
    2047), (14583944533, Int.ofNat 4096), (18878911829, Int.ofNat 14336), (19147347285,
    Int.negSucc 4095), (18846405973, Int.negSucc 1023), (18594747733, Int.negSucc 1023),
    (14568215893, Int.ofNat 1024), (18863183189, Int.ofNat 2048), (14836651349, Int.ofNat 2048),
    (19131618645, Int.ofNat 4096), (14316557653, Int.ofNat 1024), (18611524949, Int.ofNat 2048),
    (14584993109, Int.negSucc 6143), (18879960405, Int.negSucc 12287), (14853428565, Int.ofNat
    4096), (19148395861, Int.ofNat 8192)],
  [(18879960132, Int.negSucc 511), (18879894852, Int.ofNat 512), (18878911812, Int.ofNat 1024),
    (14584993092, Int.negSucc 1023), (18879960388, Int.negSucc 3071), (18879894612, Int.ofNat
    512), (18863182932, Int.ofNat 512), (14584992852, Int.negSucc 511), (18879960148,
    Int.negSucc 1023), (18879829332, Int.negSucc 511), (18878846292, Int.negSucc 1023),
    (18863117652, Int.negSucc 511), (14584927572, Int.ofNat 1536), (18879894868, Int.ofNat
    4096), (18862134612, Int.negSucc 1023), (14583944532, Int.ofNat 1024), (18878911828,
    Int.ofNat 2048), (14568215892, Int.ofNat 1024), (18863183188, Int.ofNat 3072), (10290025812,
    Int.negSucc 1023), (14584993108, Int.negSucc 5119), (18879960404, Int.negSucc 6143),
    (18878911557, Int.ofNat 512), (18863182917, Int.ofNat 512), (18879960133, Int.negSucc 2047),
    (18878907717, Int.negSucc 1023), (14584988997, Int.ofNat 1024), (18879956293, Int.ofNat
    2048), (18878846277, Int.negSucc 511), (18863117637, Int.negSucc 511), (18879894853,
    Int.ofNat 2048), (18877863237, Int.negSucc 1023), (14583944517, Int.ofNat 2048),
    (18878911813, Int.ofNat 5120), (18863183173, Int.ofNat 1024), (10290025797, Int.negSucc
    1023), (14584993093, Int.negSucc 4095), (18879960389, Int.negSucc 8191), (18879955797,
    Int.negSucc 2559), (18863182677, Int.negSucc 2559), (14584992597, Int.ofNat 2560),
    (18879959893, Int.ofNat 5120), (18879890517, Int.ofNat 2560), (18878907477, Int.ofNat 2560),
    (19147342933, Int.negSucc 2047), (18611520597, Int.ofNat 2560), (18879956053, Int.negSucc
    3071), (14853424213, Int.ofNat 2048), (19148391509, Int.ofNat 4096), (18878846037,
    Int.negSucc 511), (18863117397, Int.ofNat 2048), (14584927317, Int.negSucc 2559),
    (18879894613, Int.negSucc 3071), (18862134357, Int.ofNat 2048), (19130569813, Int.negSucc
    2047), (14583944277, Int.negSucc 2047), (18878911573, Int.negSucc 4095), (14852379733,
    Int.ofNat 2048), (19147347029, Int.ofNat 4096), (18846405717, Int.negSucc 511),
    (18594747477, Int.ofNat 2560), (14568215637, Int.ofNat 512), (14836651093, Int.ofNat 2048),
    (19131618389, Int.ofNat 4096), (14316557397, Int.negSucc 2559), (18611524693, Int.negSucc
    5119), (14584992853, Int.ofNat 1024), (18879960149, Int.ofNat 2048), (10558461013,
    Int.negSucc 2047), (14853428309, Int.negSucc 8191), (19148395605, Int.negSucc 8191),
    (18878842197, Int.negSucc 1535), (19147277653, Int.ofNat 2048), (18611455317, Int.negSucc
    2559), (14584923477, Int.negSucc 1023), (18879890773, Int.negSucc 4095), (14853358933,
    Int.negSucc 2047), (19148326229, Int.negSucc 4095), (19146294613, Int.ofNat 2048),
    (18862130517, Int.ofNat 1024), (14583940437, Int.negSucc 1023), (18878907733, Int.ofNat
    3072), (14852375893, Int.negSucc 4095), (19147343189, Int.negSucc 8191), (14568211797,
    Int.negSucc 1023), (18863179093, Int.negSucc 2047), (18611520853, Int.ofNat 5120),
    (10290021717, Int.ofNat 1024), (14584989013, Int.ofNat 4096), (18879956309, Int.ofNat 8192),
    (10558457173, Int.ofNat 2048), (14853424469, Int.ofNat 8192), (19148391765, Int.ofNat 8192),
    (18878780757, Int.ofNat 512), (18863052117, Int.ofNat 512), (18879829333, Int.negSucc 2047),
    (18877797717, Int.ofNat 1024), (18862069077, Int.negSucc 2047), (19130504533, Int.ofNat
    2048), (18878846293, Int.negSucc 1023), (14852314453, Int.negSucc 2047), (19147281749,
    Int.negSucc 4095), (18846340437, Int.ofNat 512), (18594682197, Int.negSucc 2559),
    (14568150357, Int.negSucc 511), (18863117653, Int.negSucc 6143), (14836585813, Int.negSucc
    2047), (19131553109, Int.negSucc 4095), (14316492117, Int.ofNat 2560), (18611459413,
    Int.ofNat 5120), (10289960277, Int.ofNat 1024), (14584927573, Int.ofNat 8192), (18879894869,
    Int.ofNat 16384), (10558395733, Int.ofNat 2048), (14853363029, Int.ofNat 8192),
    (19148330325, Int.ofNat 8192), (18861086037, Int.ofNat 1024), (19129521493, Int.ofNat 2048),
    (14582895957, Int.negSucc 1023), (18877863253, Int.negSucc 2047), (14851331413, Int.negSucc
    2047), (19146298709, Int.negSucc 4095), (14567167317, Int.negSucc 2047), (14835602773,
    Int.negSucc 4095), (19130570069, Int.negSucc 8191), (10288977237, Int.ofNat 2048),
    (14583944533, Int.ofNat 4096), (10557412693, Int.ofNat 4096), (14852379989, Int.ofNat
    16384), (19147347285, Int.ofNat 10240), (18846405973, Int.negSucc 1023), (18594747733,
    Int.ofNat 5120), (10273248597, Int.ofNat 1024), (14568215893, Int.ofNat 5120), (18863183189,
    Int.ofNat 14336), (10541684053, Int.ofNat 2048), (14836651349, Int.ofNat 8192),
    (19131618645, Int.ofNat 8192), (14316557653, Int.negSucc 5119), (18611524949, Int.negSucc
    10239), (5995058517, Int.negSucc 1023), (10290025813, Int.negSucc 6143), (14584993109,
    Int.negSucc 20479), (18879960405, Int.negSucc 24575), (6263493973, Int.negSucc 2047),
    (10558461269, Int.negSucc 12287), (14853428565, Int.negSucc 18431), (19148395861,
    Int.negSucc 4095)],
  [(18878911797, Int.negSucc 1023), (14584993077, Int.ofNat 1024), (18879960373, Int.ofNat 2048),
    (18878907717, Int.ofNat 1024), (14584988997, Int.negSucc 1023), (18879956293, Int.negSucc
    2047), (18878846277, Int.ofNat 1024), (14584927557, Int.negSucc 1023), (18879894853,
    Int.negSucc 2047), (18862134597, Int.ofNat 1024), (18610476357, Int.ofNat 1024),
    (14583944517, Int.negSucc 1023), (14568215877, Int.negSucc 1023), (18863183173, Int.negSucc
    2047), (14316557637, Int.negSucc 1023), (18611524933, Int.negSucc 2047), (10290025797,
    Int.ofNat 1024), (14584993093, Int.ofNat 2048), (18878907477, Int.negSucc 2047),
    (19147342933, Int.ofNat 2048), (14584988757, Int.ofNat 2048), (18879956053, Int.ofNat 4096),
    (14853424213, Int.negSucc 2047), (19148391509, Int.negSucc 4095), (18862134357, Int.negSucc
    2047), (19130569813, Int.ofNat 2048), (14583944277, Int.ofNat 2048), (18878911573, Int.ofNat
    4096), (14852379733, Int.negSucc 2047), (19147347029, Int.negSucc 4095), (14568215637,
    Int.ofNat 2048), (18863182933, Int.ofNat 4096), (14836651093, Int.negSucc 2047),
    (19131618389, Int.negSucc 4095), (10290025557, Int.negSucc 2047), (14584992853, Int.negSucc
    8191), (18879960149, Int.negSucc 8191), (10558461013, Int.ofNat 2048), (14853428309,
    Int.ofNat 8192), (19148395605, Int.ofNat 8192), (18878842197, Int.ofNat 2048), (19147277653,
    Int.negSucc 2047), (14584923477, Int.negSucc 2047), (18879890773, Int.negSucc 4095),
    (14853358933, Int.ofNat 2048), (19148326229, Int.ofNat 4096), (18877859157, Int.ofNat 2048),
    (19146294613, Int.negSucc 2047), (18862130517, Int.negSucc 1023), (14583940437, Int.negSucc
    4095), (18878907733, Int.negSucc 10239), (14852375893, Int.ofNat 4096), (19147343189,
    Int.ofNat 8192), (14568211797, Int.ofNat 1024), (18863179093, Int.ofNat 2048), (10290021717,
    Int.ofNat 2048), (14584989013, Int.ofNat 10240), (18879956309, Int.ofNat 12288),
    (10558457173, Int.negSucc 2047), (14853424469, Int.negSucc 8191), (19148391765, Int.negSucc
    8191), (18862069077, Int.ofNat 2048), (19130504533, Int.negSucc 2047), (18610410837,
    Int.negSucc 1023), (14583878997, Int.negSucc 2047), (18878846293, Int.negSucc 6143),
    (14852314453, Int.ofNat 2048), (19147281749, Int.ofNat 4096), (14568150357, Int.negSucc
    2047), (18863117653, Int.negSucc 4095), (14836585813, Int.ofNat 2048), (19131553109,
    Int.ofNat 4096), (14316492117, Int.ofNat 1024), (18611459413, Int.ofNat 2048), (10289960277,
    Int.ofNat 2048), (14584927573, Int.ofNat 10240), (18879894869, Int.ofNat 12288),
    (10558395733, Int.negSucc 2047), (14853363029, Int.negSucc 8191), (19148330325, Int.negSucc
    8191), (18861086037, Int.ofNat 2048), (19129521493, Int.negSucc 2047), (14582895957,
    Int.negSucc 2047), (18877863253, Int.negSucc 4095), (14851331413, Int.ofNat 2048),
    (19146298709, Int.ofNat 4096), (14567167317, Int.negSucc 4095), (18862134613, Int.negSucc
    8191), (14835602773, Int.ofNat 4096), (19130570069, Int.ofNat 8192), (10288977237, Int.ofNat
    4096), (14583944533, Int.ofNat 16384), (18878911829, Int.ofNat 16384), (10557412693,
    Int.negSucc 4095), (14852379989, Int.negSucc 16383), (19147347285, Int.negSucc 10239),
    (10273248597, Int.ofNat 2048), (14568215893, Int.ofNat 8192), (18863183189, Int.ofNat 8192),
    (10541684053, Int.negSucc 2047), (14836651349, Int.negSucc 8191), (19131618645, Int.negSucc
    8191), (5995058517, Int.negSucc 2047), (10290025813, Int.negSucc 12287), (14584993109,
    Int.negSucc 24575), (18879960405, Int.negSucc 16383), (6263493973, Int.ofNat 2048),
    (10558461269, Int.ofNat 12288), (14853428565, Int.ofNat 18432), (19148395861, Int.ofNat
    4096)],
  [(18879960147, Int.negSucc 1023), (18879894867, Int.ofNat 512), (18878911827, Int.ofNat 1024),
    (18611524947, Int.negSucc 511), (14584993107, Int.negSucc 511), (18879960403, Int.negSucc
    1023), (18879960132, Int.negSucc 511), (19148395588, Int.ofNat 512), (18878911812, Int.ofNat
    512), (18611524932, Int.ofNat 512), (18879960388, Int.negSucc 511), (14853428548, Int.ofNat
    512), (19148395844, Int.ofNat 1024), (18879959892, Int.ofNat 2048), (18879956052, Int.ofNat
    1536), (18879894612, Int.negSucc 1535), (19148330068, Int.negSucc 511), (18878911572,
    Int.negSucc 1023), (18863182932, Int.ofNat 1024), (19131618388, Int.negSucc 511),
    (18611524692, Int.negSucc 2047), (14584992852, Int.ofNat 2048), (18879960148, Int.ofNat
    3072), (14853428308, Int.ofNat 512), (19148395604, Int.ofNat 1024), (18879890772,
    Int.negSucc 511), (18878907732, Int.negSucc 1535), (14584989012, Int.ofNat 512),
    (18879956308, Int.ofNat 1024), (18878846292, Int.negSucc 1023), (18863117652, Int.negSucc
    511), (18611459412, Int.ofNat 1536), (14584927572, Int.negSucc 1023), (18879894868,
    Int.negSucc 1535), (14853363028, Int.negSucc 511), (19148330324, Int.negSucc 1023),
    (18877863252, Int.negSucc 1023), (18862134612, Int.negSucc 1023), (18610476372, Int.ofNat
    2560), (14583944532, Int.ofNat 512), (18878911828, Int.ofNat 2048), (18594747732, Int.ofNat
    512), (14568215892, Int.ofNat 512), (18863183188, Int.ofNat 1536), (14836651348, Int.negSucc
    511), (19131618644, Int.negSucc 1023), (14316557652, Int.negSucc 3071), (18611524948,
    Int.negSucc 5119), (10290025812, Int.ofNat 1024), (14584993108, Int.ofNat 3584),
    (18879960404, Int.ofNat 3072), (10558461268, Int.ofNat 512), (14853428564, Int.ofNat 2048),
    (19148395860, Int.ofNat 8192), (18879956037, Int.ofNat 512), (19148391493, Int.negSucc 511),
    (18878911557, Int.ofNat 512), (19147347013, Int.negSucc 511), (14584992837, Int.negSucc
    511), (18879960133, Int.negSucc 1023), (14853428293, Int.ofNat 512), (19148395589, Int.ofNat
    1024), (18878907717, Int.negSucc 511), (18611520837, Int.negSucc 511), (18879956293,
    Int.ofNat 512), (14853424453, Int.negSucc 511), (19148391749, Int.negSucc 1023),
    (18877863237, Int.negSucc 511), (18610476357, Int.negSucc 511), (14583944517, Int.ofNat
    512), (18878911813, Int.ofNat 1536), (14852379973, Int.negSucc 511), (19147347269,
    Int.negSucc 1023), (14316557637, Int.ofNat 512), (18611524933, Int.ofNat 1024),
    (14584993093, Int.negSucc 511), (18879960389, Int.negSucc 1023), (10558461253, Int.ofNat
    512), (14853428549, Int.ofNat 2048), (19148395845, Int.ofNat 2048), (18879955797,
    Int.negSucc 2047), (18878911317, Int.negSucc 2047), (14584992597, Int.ofNat 2048),
    (18879959893, Int.ofNat 4096), (18879951957, Int.negSucc 511), (18879890517, Int.ofNat
    1536), (19148325973, Int.ofNat 512), (18878907477, Int.ofNat 1536), (18863178837,
    Int.negSucc 1023), (19131614293, Int.ofNat 512), (18611520597, Int.ofNat 2048),
    (14584988757, Int.negSucc 2559), (18879956053, Int.negSucc 4095), (14853424213, Int.negSucc
    511), (19148391509, Int.negSucc 1023), (18878846037, Int.ofNat 1536), (19147281493,
    Int.ofNat 512), (14584927317, Int.negSucc 1535), (18879894613, Int.negSucc 3071),
    (14853362773, Int.negSucc 511), (19148330069, Int.negSucc 1023), (18877862997, Int.ofNat
    2048), (18862134357, Int.negSucc 1023), (19130569813, Int.ofNat 512), (18610476117,
    Int.ofNat 2048), (14583944277, Int.negSucc 5119), (18878911573, Int.negSucc 9215),
    (14852379733, Int.negSucc 511), (19147347029, Int.negSucc 1023), (14568215637, Int.ofNat
    1024), (18863182933, Int.ofNat 2048), (14836651093, Int.negSucc 511), (19131618389,
    Int.negSucc 1023), (14316557397, Int.negSucc 2047), (18611524693, Int.negSucc 4095),
    (10290025557, Int.ofNat 3072), (14584992853, Int.ofNat 11264), (18879960149, Int.ofNat
    10240), (10558461013, Int.ofNat 512), (14853428309, Int.ofNat 2048), (19148395605, Int.ofNat
    2048), (18878903637, Int.ofNat 512), (18611516757, Int.ofNat 512), (18878842197, Int.ofNat
    512), (18863113557, Int.ofNat 512), (18611455317, Int.negSucc 1535), (14584923477, Int.ofNat
    1536), (18879890773, Int.ofNat 2560), (14853358933, Int.ofNat 512), (19148326229, Int.ofNat
    1024), (18877859157, Int.ofNat 512), (18862130517, Int.ofNat 1024), (18610472277,
    Int.negSucc 1535), (14583940437, Int.ofNat 512), (18594743637, Int.negSucc 511),
    (14568211797, Int.negSucc 511), (18863179093, Int.negSucc 1535), (14836647253, Int.ofNat
    512), (19131614549, Int.ofNat 1024), (14316553557, Int.ofNat 2048), (18611520853, Int.ofNat
    3072), (10290021717, Int.negSucc 1535), (14584989013, Int.negSucc 5631), (18879956309,
    Int.negSucc 5119), (10558457173, Int.negSucc 511), (14853424469, Int.negSucc 2047),
    (19148391765, Int.negSucc 8191), (18877797717, Int.ofNat 512), (18862069077, Int.ofNat 512),
    (18610410837, Int.negSucc 1535), (14583878997, Int.ofNat 1024), (18878846293, Int.ofNat
    1536), (14852314453, Int.ofNat 512), (19147281749, Int.ofNat 1024), (14568150357,
    Int.negSucc 511), (18863117653, Int.negSucc 1023), (14316492117, Int.ofNat 1536),
    (18611459413, Int.ofNat 3072), (10289960277, Int.negSucc 1535), (14584927573, Int.negSucc
    5631), (18879894869, Int.negSucc 5119), (10558395733, Int.negSucc 511), (14853363029,
    Int.negSucc 2047), (19148330325, Int.negSucc 2047), (18861086037, Int.ofNat 1024),
    (18609427797, Int.negSucc 2047), (14582895957, Int.ofNat 1024), (18877863253, Int.ofNat
    1024), (18593699157, Int.negSucc 511), (14567167317, Int.negSucc 1535), (18862134613,
    Int.negSucc 3583), (14835602773, Int.ofNat 512), (19130570069, Int.ofNat 1024),
    (14315509077, Int.ofNat 4608), (18610476373, Int.ofNat 8192), (10288977237, Int.negSucc
    2559), (14583944533, Int.negSucc 8703), (18878911829, Int.negSucc 7167), (10557412693,
    Int.negSucc 511), (14852379989, Int.negSucc 2047), (19147347285, Int.negSucc 8191),
    (14299780437, Int.ofNat 512), (18594747733, Int.ofNat 1024), (10273248597, Int.ofNat 512),
    (14568215893, Int.ofNat 2560), (18863183189, Int.ofNat 3072), (10541684053, Int.negSucc
    511), (14836651349, Int.negSucc 2047), (19131618645, Int.negSucc 2047), (10021590357,
    Int.negSucc 2559), (14316557653, Int.negSucc 9215), (18611524949, Int.negSucc 8191),
    (5995058517, Int.ofNat 1536), (10290025813, Int.ofNat 8704), (14584993109, Int.ofNat 16384),
    (18879960405, Int.ofNat 10240), (6263493973, Int.ofNat 512), (10558461269, Int.ofNat 3072),
    (14853428565, Int.ofNat 12288), (19148395861, Int.ofNat 16384)],
  [(18879960132, Int.ofNat 512), (19148395588, Int.negSucc 511), (18611524932, Int.negSucc 511),
    (14584993092, Int.ofNat 512), (18879960388, Int.ofNat 1536), (14853428548, Int.negSucc 511),
    (19148395844, Int.negSucc 1023), (18879894612, Int.ofNat 1024), (19148330068, Int.ofNat
    512), (18863182932, Int.negSucc 511), (19131618388, Int.ofNat 512), (18611524692,
    Int.negSucc 1535), (14584992852, Int.ofNat 2048), (14853428308, Int.negSucc 511),
    (19148395604, Int.negSucc 1023), (18879829332, Int.negSucc 1535), (18878846292, Int.negSucc
    1535), (18611459412, Int.ofNat 2048), (14584927572, Int.negSucc 511), (18879894868,
    Int.ofNat 1536), (14853363028, Int.ofNat 512), (19148330324, Int.ofNat 1024), (18610476372,
    Int.ofNat 1536), (14583944532, Int.negSucc 1535), (18878911828, Int.ofNat 1024),
    (18594747732, Int.ofNat 512), (14568215892, Int.negSucc 511), (18863183188, Int.negSucc
    1535), (14836651348, Int.ofNat 512), (19131618644, Int.ofNat 1024), (14316557652,
    Int.negSucc 2047), (18611524948, Int.negSucc 3071), (10290025812, Int.ofNat 2048),
    (14584993108, Int.ofNat 5632), (18879960404, Int.ofNat 7168), (10558461268, Int.negSucc
    511), (14853428564, Int.negSucc 2047), (19148395860, Int.negSucc 8191), (18879956037,
    Int.negSucc 511), (19148391493, Int.ofNat 512), (18878911557, Int.ofNat 1024), (19147347013,
    Int.ofNat 512), (14584992837, Int.ofNat 2048), (18879960133, Int.ofNat 6144), (14853428293,
    Int.negSucc 511), (19148395589, Int.negSucc 1023), (18611520837, Int.ofNat 512),
    (14584988997, Int.negSucc 511), (18879956293, Int.negSucc 1535), (14853424453, Int.ofNat
    512), (19148391749, Int.ofNat 1024), (18878846277, Int.negSucc 1535), (14584927557,
    Int.negSucc 1535), (18879894853, Int.negSucc 5119), (18877863237, Int.negSucc 1535),
    (18610476357, Int.ofNat 512), (14583944517, Int.negSucc 511), (18878911813, Int.negSucc
    3583), (14852379973, Int.ofNat 512), (19147347269, Int.ofNat 1024), (14316557637,
    Int.negSucc 511), (18611524933, Int.negSucc 1023), (10290025797, Int.ofNat 2048),
    (14584993093, Int.ofNat 10752), (18879960389, Int.ofNat 13312), (10558461253, Int.negSucc
    511), (14853428549, Int.negSucc 2047), (19148395845, Int.negSucc 2047), (19148391253,
    Int.ofNat 512), (19131618133, Int.ofNat 512), (14853428053, Int.negSucc 511), (19148395349,
    Int.negSucc 1023), (18879890517, Int.ofNat 512), (19148325973, Int.negSucc 1023),
    (18878907477, Int.negSucc 1535), (19147342933, Int.negSucc 511), (18863178837, Int.ofNat
    512), (19131614293, Int.negSucc 511), (14584988757, Int.negSucc 2047), (18879956053,
    Int.negSucc 5631), (14853424213, Int.ofNat 1536), (19148391509, Int.ofNat 3072),
    (18878846037, Int.negSucc 1023), (19147281493, Int.negSucc 511), (18863117397, Int.negSucc
    1535), (19131552853, Int.negSucc 511), (14584927317, Int.negSucc 511), (18879894613,
    Int.negSucc 3071), (14853362773, Int.ofNat 1024), (19148330069, Int.ofNat 2048),
    (18862134357, Int.ofNat 512), (19130569813, Int.negSucc 1023), (14583944277, Int.negSucc
    511), (18878911573, Int.ofNat 3072), (14852379733, Int.ofNat 1024), (19147347029, Int.ofNat
    2048), (18594747477, Int.ofNat 1536), (14568215637, Int.negSucc 2047), (18863182933,
    Int.negSucc 1535), (14836651093, Int.ofNat 1536), (19131618389, Int.ofNat 3072),
    (14316557397, Int.negSucc 1535), (18611524693, Int.negSucc 3071), (10290025557, Int.ofNat
    2048), (14584992853, Int.ofNat 7680), (18879960149, Int.ofNat 11264), (10558461013,
    Int.negSucc 1535), (14853428309, Int.negSucc 6143), (19148395605, Int.negSucc 24575),
    (18878842197, Int.ofNat 1536), (18611455317, Int.negSucc 511), (14584923477, Int.ofNat
    2048), (18879890773, Int.ofNat 7168), (14853358933, Int.negSucc 1023), (19148326229,
    Int.negSucc 2047), (18877859157, Int.ofNat 1536), (18878907733, Int.ofNat 1536),
    (14852375893, Int.negSucc 511), (19147343189, Int.negSucc 1023), (18594743637, Int.negSucc
    511), (14568211797, Int.ofNat 512), (18863179093, Int.ofNat 1536), (14836647253, Int.negSucc
    511), (19131614549, Int.negSucc 1023), (14316553557, Int.ofNat 512), (10290021717,
    Int.negSucc 2047), (14584989013, Int.negSucc 11263), (18879956309, Int.negSucc 18431),
    (10558457173, Int.ofNat 1024), (14853424469, Int.ofNat 4096), (19148391765, Int.ofNat
    10240), (18878780757, Int.ofNat 1536), (18863052117, Int.ofNat 1536), (18879829333,
    Int.ofNat 2048), (18877797717, Int.ofNat 1536), (18862069077, Int.ofNat 1536), (18610410837,
    Int.negSucc 511), (14583878997, Int.negSucc 1023), (18878846293, Int.negSucc 2559),
    (14852314453, Int.negSucc 511), (19147281749, Int.negSucc 1023), (18594682197, Int.negSucc
    1535), (18863117653, Int.negSucc 2559), (14836585813, Int.negSucc 511), (19131553109,
    Int.negSucc 1023), (14316492117, Int.ofNat 2048), (18611459413, Int.ofNat 4096),
    (10289960277, Int.negSucc 2047), (14584927573, Int.negSucc 11263), (18879894869, Int.negSucc
    18431), (10558395733, Int.ofNat 1024), (14853363029, Int.ofNat 4096), (19148330325,
    Int.ofNat 22528), (18877863253, Int.negSucc 4095), (18593699157, Int.negSucc 2047),
    (14567167317, Int.ofNat 2048), (18862134613, Int.ofNat 2048), (14835602773, Int.negSucc
    1023), (19130570069, Int.negSucc 2047), (14315509077, Int.ofNat 2048), (18610476373,
    Int.ofNat 3072), (10288977237, Int.negSucc 2047), (14583944533, Int.negSucc 5119),
    (18878911829, Int.negSucc 10239), (10557412693, Int.ofNat 1024), (14852379989, Int.ofNat
    4096), (19147347285, Int.ofNat 28672), (14299780437, Int.ofNat 2048), (18594747733,
    Int.ofNat 4096), (10273248597, Int.negSucc 2047), (14568215893, Int.negSucc 6143),
    (18863183189, Int.negSucc 4095), (10541684053, Int.ofNat 1024), (14836651349, Int.ofNat
    4096), (19131618645, Int.ofNat 4096), (10021590357, Int.negSucc 2047), (14316557653,
    Int.negSucc 7167), (18611524949, Int.negSucc 6143), (5995058517, Int.ofNat 2048),
    (10290025813, Int.ofNat 13312), (14584993109, Int.ofNat 36864), (18879960405, Int.ofNat
    36864), (6263493973, Int.negSucc 1023), (10558461269, Int.negSucc 6143), (14853428565,
    Int.negSucc 36863), (19148395861, Int.negSucc 57343)],
  [(18879960388, Int.negSucc 1535), (18879960148, Int.ofNat 5120), (18879894868, Int.negSucc 5119),
    (18878911828, Int.negSucc 5119), (18863183188, Int.ofNat 1536), (18611524948, Int.ofNat
    1536), (14584993108, Int.ofNat 5120), (18879960404, Int.ofNat 13312), (18863183173,
    Int.ofNat 1536), (14584993093, Int.negSucc 1535), (18879960389, Int.negSucc 3071),
    (18879955797, Int.ofNat 512), (19148391253, Int.negSucc 511), (18863182677, Int.ofNat 512),
    (19131618133, Int.negSucc 511), (14584992597, Int.negSucc 511), (18879959893, Int.negSucc
    1023), (14853428053, Int.ofNat 512), (19148395349, Int.ofNat 1024), (18879890517,
    Int.negSucc 511), (19148325973, Int.ofNat 512), (18878907477, Int.negSucc 511),
    (19147342933, Int.ofNat 512), (18611520597, Int.negSucc 511), (14584988757, Int.ofNat 1024),
    (18879956053, Int.ofNat 6144), (14853424213, Int.negSucc 1023), (19148391509, Int.negSucc
    2047), (18863117397, Int.negSucc 511), (19131552853, Int.ofNat 512), (14584927317, Int.ofNat
    512), (18879894613, Int.ofNat 1024), (14853362773, Int.negSucc 511), (19148330069,
    Int.negSucc 1023), (18862134357, Int.negSucc 511), (19130569813, Int.ofNat 512),
    (14583944277, Int.ofNat 512), (18878911573, Int.negSucc 4095), (14852379733, Int.negSucc
    511), (19147347029, Int.negSucc 1023), (18594747477, Int.negSucc 511), (14568215637,
    Int.ofNat 1024), (18863182933, Int.ofNat 1024), (14836651093, Int.negSucc 1023),
    (19131618389, Int.negSucc 2047), (14316557397, Int.ofNat 512), (18611524693, Int.ofNat
    1024), (10290025557, Int.negSucc 1023), (14584992853, Int.negSucc 8191), (18879960149,
    Int.negSucc 20479), (10558461013, Int.ofNat 1024), (14853428309, Int.ofNat 4096),
    (19148395605, Int.ofNat 22528), (18611455317, Int.ofNat 512), (14584923477, Int.negSucc
    511), (18879890773, Int.negSucc 1535), (14853358933, Int.ofNat 512), (19148326229, Int.ofNat
    1024), (18610472277, Int.ofNat 512), (14583940437, Int.negSucc 511), (18878907733,
    Int.negSucc 5119), (14852375893, Int.ofNat 512), (19147343189, Int.ofNat 1024),
    (14316553557, Int.negSucc 511), (18611520853, Int.negSucc 4607), (10290021717, Int.ofNat
    512), (14584989013, Int.ofNat 2560), (18879956309, Int.ofNat 4096), (10558457173,
    Int.negSucc 511), (14853424469, Int.negSucc 2047), (19148391765, Int.negSucc 2047),
    (18878846293, Int.ofNat 5120), (18594682197, Int.ofNat 512), (14568150357, Int.negSucc 511),
    (18863117653, Int.ofNat 3584), (14836585813, Int.ofNat 512), (19131553109, Int.ofNat 1024),
    (14316492117, Int.negSucc 511), (18611459413, Int.negSucc 1023), (10289960277, Int.ofNat
    512), (14584927573, Int.ofNat 2560), (18879894869, Int.ofNat 11264), (10558395733,
    Int.negSucc 511), (14853363029, Int.negSucc 2047), (19148330325, Int.negSucc 20479),
    (18877863253, Int.ofNat 5120), (18593699157, Int.ofNat 512), (14567167317, Int.negSucc 511),
    (14835602773, Int.ofNat 512), (19130570069, Int.ofNat 1024), (14315509077, Int.negSucc 511),
    (18610476373, Int.negSucc 1023), (10288977237, Int.ofNat 512), (14583944533, Int.ofNat
    1024), (18878911829, Int.ofNat 8192), (10557412693, Int.negSucc 511), (14852379989,
    Int.negSucc 2047), (19147347285, Int.negSucc 20479), (18846405973, Int.negSucc 1535),
    (14299780437, Int.negSucc 511), (18594747733, Int.negSucc 6143), (10273248597, Int.ofNat
    512), (14568215893, Int.negSucc 1023), (18863183189, Int.negSucc 6143), (10541684053,
    Int.negSucc 511), (14836651349, Int.negSucc 2047), (19131618645, Int.negSucc 2047),
    (10021590357, Int.ofNat 512), (14316557653, Int.ofNat 7168), (18611524949, Int.ofNat 12288),
    (5995058517, Int.negSucc 511), (10290025813, Int.negSucc 3583), (14584993109, Int.negSucc
    14335), (18879960405, Int.negSucc 18431), (6263493973, Int.ofNat 512), (10558461269,
    Int.ofNat 3072), (14853428565, Int.ofNat 24576), (19148395861, Int.ofNat 40960)],
  [(18879960388, Int.ofNat 512), (18879894868, Int.negSucc 511), (18863183188, Int.negSucc 511),
    (14584993108, Int.ofNat 512), (18879960404, Int.ofNat 1024), (18879960133, Int.ofNat 3072),
    (18878911813, Int.negSucc 1023), (18863183173, Int.negSucc 511), (18611524933, Int.negSucc
    3071), (14584993093, Int.ofNat 2560), (18879960389, Int.ofNat 16384), (18879956053,
    Int.negSucc 511), (18863182933, Int.negSucc 2559), (18611524693, Int.negSucc 3071),
    (14584992853, Int.ofNat 512), (18879960149, Int.negSucc 6143), (18878907733, Int.ofNat 512),
    (18611520853, Int.ofNat 512), (18879956309, Int.negSucc 7167), (18878846293, Int.ofNat 512),
    (18863117653, Int.ofNat 512), (18879894869, Int.negSucc 4095), (18862134613, Int.ofNat 512),
    (18610476373, Int.ofNat 512), (14583944533, Int.negSucc 1023), (18878911829, Int.negSucc
    2047), (18846405973, Int.ofNat 512), (18594747733, Int.ofNat 2560), (14568215893,
    Int.negSucc 3071), (18863183189, Int.negSucc 10239), (18343089493, Int.ofNat 3072),
    (14316557653, Int.negSucc 3071), (18611524949, Int.negSucc 6143), (14584993109, Int.ofNat
    4096), (18879960405, Int.ofNat 8192)],
  [(18879894868, Int.ofNat 1536), (18611524948, Int.ofNat 1536), (14584993108, Int.negSucc 1535),
    (18879960404, Int.negSucc 3071), (18878846293, Int.negSucc 1535), (18863117653, Int.negSucc
    1535), (18610476373, Int.negSucc 1535), (14583944533, Int.ofNat 1536), (18878911829,
    Int.ofNat 3072), (18594747733, Int.negSucc 1535), (14568215893, Int.ofNat 1536),
    (18863183189, Int.ofNat 3072)]
]

/-- Expanded label coefficients for slot 3. -/
@[expose] def sdTraceLabel213Data3 : List LinComb :=
  sdTraceLabel213Packed3.map fun b => b.map fun (c, a) =>
    (List.ofFn (fun j : Fin 9 => (Int.ofNat (c / 16 ^ j.val % 16)) - 4), [a])

private theorem label_slot3_block0 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (0 * 12)).take 12) =
      sdTraceLabel213Data3.getD 0 [] := by
  decide +kernel

private theorem label_slot3_block1 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (1 * 12)).take 12) =
      sdTraceLabel213Data3.getD 1 [] := by
  decide +kernel

private theorem label_slot3_block2 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (2 * 12)).take 12) =
      sdTraceLabel213Data3.getD 2 [] := by
  decide +kernel

private theorem label_slot3_block3 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (3 * 12)).take 12) =
      sdTraceLabel213Data3.getD 3 [] := by
  decide +kernel

private theorem label_slot3_block4 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (4 * 12)).take 12) =
      sdTraceLabel213Data3.getD 4 [] := by
  decide +kernel

private theorem label_slot3_block5 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (5 * 12)).take 12) =
      sdTraceLabel213Data3.getD 5 [] := by
  decide +kernel

private theorem label_slot3_block6 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (6 * 12)).take 12) =
      sdTraceLabel213Data3.getD 6 [] := by
  decide +kernel

private theorem label_slot3_block7 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (7 * 12)).take 12) =
      sdTraceLabel213Data3.getD 7 [] := by
  decide +kernel

private theorem label_slot3_block8 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (8 * 12)).take 12) =
      sdTraceLabel213Data3.getD 8 [] := by
  decide +kernel

private theorem label_slot3_block9 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (9 * 12)).take 12) =
      sdTraceLabel213Data3.getD 9 [] := by
  decide +kernel

private theorem label_slot3_block10 :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (10 * 12)).take 12) =
      sdTraceLabel213Data3.getD 10 [] := by
  decide +kernel

/-- Exact substitution check for every label block in slot 3. -/
theorem sdTraceLabelBlockFast_eq_label213_3 (b : Fin 11) :
    sdTraceLabelBlockFast 2 3 ((sdTraceGram213Collapsed3.drop (b.val * 12)).take 12) =
      sdTraceLabel213Data3.getD b.val [] := by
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
