/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows10
public import QED.FourLoop.LoopD.NumD.System.Rows11

/-!
# The relations of the certificates at `d = 4`, part 7

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r5217-5220 r5222-5224 r5232-5240 r5243 r5262 r5267 r5269 r5271 r5273 r5286 r5291-5294 r5297-5298
r5300-5301 r5305-5306 r5308 r5310 r5313 r5316 r5320 r5322 r5325 r5328 r5330 r5332 r5334 r5336-5337
r5339-5341 r5343 r5345 r5347-5349 r5351 r5353-5354 r5358-5360 r5362 r5364 r5366 r5370-5372
r5376-5377 r5381 r5383 r5399 r5408-5409 r5411 r5414 r5417 r5419 r5422 r5425-5426 r5428-5430 r5432
r5435 r5475-5477 r5479 r5485 r5487-5488 r5499-5501 r5520 r5523 r5536 r5544 r5546 r5552 r5554-5556
r5560-5564 r5568 r5571-5573 r5598 r5600-5603 r5605 r5607 r5609 r5611 r5613 r5616-5617 r5621 r5623
r5627 r5629-5630 r5638 r5641 r5646-5647 r5649-5650 r5655 r5661-5662 r5666-5667 r5673 r5679 r5681
r5683-5684 r5687 r5698 r5701-5702 r5706-5707 r5711 r5713 r5715-5717 r5741 r5753 r5762 r5764 r5770
r5774 r5777-5780 r5784-5787 r5789-5792 r5794 r5802 r5804-5805 r5821 r5831 r5843-5844 r5846 r5848
r5852-5854 r5897-5900 r5902 r5906-5909 r5934-5935 r5937 r5946-5948 r5951 r5953-5956 r5960-5961
r5963 r5967 r5970 r5974 r5977 r5981-5983 r5988 r5994 r5996 r5999 r6001 r6003-6005 r6019-6023 r6031
r6033-6047 r6049 r6052-6053"

end QED.FourLoop.LoopD.NumD.System
