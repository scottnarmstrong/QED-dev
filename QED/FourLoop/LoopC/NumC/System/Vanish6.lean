/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows13
public import QED.FourLoop.LoopC.NumC.System.Rows14
public import QED.FourLoop.LoopC.NumC.System.Rows15
public import QED.FourLoop.LoopC.NumC.System.Rows16

/-!
# The relations of the certificates at `d = 4`, part 6

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r2494_vanishes :
    (tab.r2494.full K N tab).Vanishes bad value :=
  r2494_ok.vanishes tab_ready (by decide +kernel)

theorem r2496_vanishes :
    (tab.r2496.full K N tab).Vanishes bad value :=
  r2496_ok.vanishes tab_ready (by decide +kernel)

theorem r2499_vanishes :
    (tab.r2499.full K N tab).Vanishes bad value :=
  r2499_ok.vanishes tab_ready (by decide +kernel)

theorem r2500_vanishes :
    (tab.r2500.full K N tab).Vanishes bad value :=
  r2500_ok.vanishes tab_ready (by decide +kernel)

theorem r2501_vanishes :
    (tab.r2501.full K N tab).Vanishes bad value :=
  r2501_ok.vanishes tab_ready (by decide +kernel)

theorem r2502_vanishes :
    (tab.r2502.full K N tab).Vanishes bad value :=
  r2502_ok.vanishes tab_ready (by decide +kernel)

theorem r2503_vanishes :
    (tab.r2503.full K N tab).Vanishes bad value :=
  r2503_ok.vanishes tab_ready (by decide +kernel)

theorem r2507_vanishes :
    (tab.r2507.full K N tab).Vanishes bad value :=
  r2507_ok.vanishes tab_ready (by decide +kernel)

theorem r2511_vanishes :
    (tab.r2511.full K N tab).Vanishes bad value :=
  r2511_ok.vanishes tab_ready (by decide +kernel)

theorem r2513_vanishes :
    (tab.r2513.full K N tab).Vanishes bad value :=
  r2513_ok.vanishes tab_ready (by decide +kernel)

theorem r2514_vanishes :
    (tab.r2514.full K N tab).Vanishes bad value :=
  r2514_ok.vanishes tab_ready (by decide +kernel)

theorem r2519_vanishes :
    (tab.r2519.full K N tab).Vanishes bad value :=
  r2519_ok.vanishes tab_ready (by decide +kernel)

theorem r2528_vanishes :
    (tab.r2528.full K N tab).Vanishes bad value :=
  r2528_ok.vanishes tab_ready (by decide +kernel)

theorem r2529_vanishes :
    (tab.r2529.full K N tab).Vanishes bad value :=
  r2529_ok.vanishes tab_ready (by decide +kernel)

theorem r2530_vanishes :
    (tab.r2530.full K N tab).Vanishes bad value :=
  r2530_ok.vanishes tab_ready (by decide +kernel)

theorem r2533_vanishes :
    (tab.r2533.full K N tab).Vanishes bad value :=
  r2533_ok.vanishes tab_ready (by decide +kernel)

theorem r2534_vanishes :
    (tab.r2534.full K N tab).Vanishes bad value :=
  r2534_ok.vanishes tab_ready (by decide +kernel)

theorem r2536_vanishes :
    (tab.r2536.full K N tab).Vanishes bad value :=
  r2536_ok.vanishes tab_ready (by decide +kernel)

theorem r2538_vanishes :
    (tab.r2538.full K N tab).Vanishes bad value :=
  r2538_ok.vanishes tab_ready (by decide +kernel)

theorem r2539_vanishes :
    (tab.r2539.full K N tab).Vanishes bad value :=
  r2539_ok.vanishes tab_ready (by decide +kernel)

theorem r2540_vanishes :
    (tab.r2540.full K N tab).Vanishes bad value :=
  r2540_ok.vanishes tab_ready (by decide +kernel)

theorem r2541_vanishes :
    (tab.r2541.full K N tab).Vanishes bad value :=
  r2541_ok.vanishes tab_ready (by decide +kernel)

theorem r2544_vanishes :
    (tab.r2544.full K N tab).Vanishes bad value :=
  r2544_ok.vanishes tab_ready (by decide +kernel)

theorem r2546_vanishes :
    (tab.r2546.full K N tab).Vanishes bad value :=
  r2546_ok.vanishes tab_ready (by decide +kernel)

theorem r2547_vanishes :
    (tab.r2547.full K N tab).Vanishes bad value :=
  r2547_ok.vanishes tab_ready (by decide +kernel)

theorem r2548_vanishes :
    (tab.r2548.full K N tab).Vanishes bad value :=
  r2548_ok.vanishes tab_ready (by decide +kernel)

theorem r2549_vanishes :
    (tab.r2549.full K N tab).Vanishes bad value :=
  r2549_ok.vanishes tab_ready (by decide +kernel)

theorem r2554_vanishes :
    (tab.r2554.full K N tab).Vanishes bad value :=
  r2554_ok.vanishes tab_ready (by decide +kernel)

theorem r2555_vanishes :
    (tab.r2555.full K N tab).Vanishes bad value :=
  r2555_ok.vanishes tab_ready (by decide +kernel)

theorem r2559_vanishes :
    (tab.r2559.full K N tab).Vanishes bad value :=
  r2559_ok.vanishes tab_ready (by decide +kernel)

theorem r2567_vanishes :
    (tab.r2567.full K N tab).Vanishes bad value :=
  r2567_ok.vanishes tab_ready (by decide +kernel)

theorem r2568_vanishes :
    (tab.r2568.full K N tab).Vanishes bad value :=
  r2568_ok.vanishes tab_ready (by decide +kernel)

theorem r2569_vanishes :
    (tab.r2569.full K N tab).Vanishes bad value :=
  r2569_ok.vanishes tab_ready (by decide +kernel)

theorem r2571_vanishes :
    (tab.r2571.full K N tab).Vanishes bad value :=
  r2571_ok.vanishes tab_ready (by decide +kernel)

theorem r2575_vanishes :
    (tab.r2575.full K N tab).Vanishes bad value :=
  r2575_ok.vanishes tab_ready (by decide +kernel)

theorem r2582_vanishes :
    (tab.r2582.full K N tab).Vanishes bad value :=
  r2582_ok.vanishes tab_ready (by decide +kernel)

theorem r2583_vanishes :
    (tab.r2583.full K N tab).Vanishes bad value :=
  r2583_ok.vanishes tab_ready (by decide +kernel)

theorem r2586_vanishes :
    (tab.r2586.full K N tab).Vanishes bad value :=
  r2586_ok.vanishes tab_ready (by decide +kernel)

theorem r2592_vanishes :
    (tab.r2592.full K N tab).Vanishes bad value :=
  r2592_ok.vanishes tab_ready (by decide +kernel)

theorem r2593_vanishes :
    (tab.r2593.full K N tab).Vanishes bad value :=
  r2593_ok.vanishes tab_ready (by decide +kernel)

theorem r2597_vanishes :
    (tab.r2597.full K N tab).Vanishes bad value :=
  r2597_ok.vanishes tab_ready (by decide +kernel)

theorem r2601_vanishes :
    (tab.r2601.full K N tab).Vanishes bad value :=
  r2601_ok.vanishes tab_ready (by decide +kernel)

theorem r2605_vanishes :
    (tab.r2605.full K N tab).Vanishes bad value :=
  r2605_ok.vanishes tab_ready (by decide +kernel)

theorem r2606_vanishes :
    (tab.r2606.full K N tab).Vanishes bad value :=
  r2606_ok.vanishes tab_ready (by decide +kernel)

theorem r2608_vanishes :
    (tab.r2608.full K N tab).Vanishes bad value :=
  r2608_ok.vanishes tab_ready (by decide +kernel)

theorem r2609_vanishes :
    (tab.r2609.full K N tab).Vanishes bad value :=
  r2609_ok.vanishes tab_ready (by decide +kernel)

theorem r2632_vanishes :
    (tab.r2632.full K N tab).Vanishes bad value :=
  r2632_ok.vanishes tab_ready (by decide +kernel)

theorem r2633_vanishes :
    (tab.r2633.full K N tab).Vanishes bad value :=
  r2633_ok.vanishes tab_ready (by decide +kernel)

theorem r2671_vanishes :
    (tab.r2671.full K N tab).Vanishes bad value :=
  r2671_ok.vanishes tab_ready (by decide +kernel)

theorem r2672_vanishes :
    (tab.r2672.full K N tab).Vanishes bad value :=
  r2672_ok.vanishes tab_ready (by decide +kernel)

theorem r2673_vanishes :
    (tab.r2673.full K N tab).Vanishes bad value :=
  r2673_ok.vanishes tab_ready (by decide +kernel)

theorem r2674_vanishes :
    (tab.r2674.full K N tab).Vanishes bad value :=
  r2674_ok.vanishes tab_ready (by decide +kernel)

theorem r2675_vanishes :
    (tab.r2675.full K N tab).Vanishes bad value :=
  r2675_ok.vanishes tab_ready (by decide +kernel)

theorem r2676_vanishes :
    (tab.r2676.full K N tab).Vanishes bad value :=
  r2676_ok.vanishes tab_ready (by decide +kernel)

theorem r2677_vanishes :
    (tab.r2677.full K N tab).Vanishes bad value :=
  r2677_ok.vanishes tab_ready (by decide +kernel)

theorem r2678_vanishes :
    (tab.r2678.full K N tab).Vanishes bad value :=
  r2678_ok.vanishes tab_ready (by decide +kernel)

theorem r2679_vanishes :
    (tab.r2679.full K N tab).Vanishes bad value :=
  r2679_ok.vanishes tab_ready (by decide +kernel)

theorem r2680_vanishes :
    (tab.r2680.full K N tab).Vanishes bad value :=
  r2680_ok.vanishes tab_ready (by decide +kernel)

theorem r2681_vanishes :
    (tab.r2681.full K N tab).Vanishes bad value :=
  r2681_ok.vanishes tab_ready (by decide +kernel)

theorem r2682_vanishes :
    (tab.r2682.full K N tab).Vanishes bad value :=
  r2682_ok.vanishes tab_ready (by decide +kernel)

theorem r2683_vanishes :
    (tab.r2683.full K N tab).Vanishes bad value :=
  r2683_ok.vanishes tab_ready (by decide +kernel)

theorem r2684_vanishes :
    (tab.r2684.full K N tab).Vanishes bad value :=
  r2684_ok.vanishes tab_ready (by decide +kernel)

theorem r2685_vanishes :
    (tab.r2685.full K N tab).Vanishes bad value :=
  r2685_ok.vanishes tab_ready (by decide +kernel)

theorem r2686_vanishes :
    (tab.r2686.full K N tab).Vanishes bad value :=
  r2686_ok.vanishes tab_ready (by decide +kernel)

theorem r2687_vanishes :
    (tab.r2687.full K N tab).Vanishes bad value :=
  r2687_ok.vanishes tab_ready (by decide +kernel)

theorem r2688_vanishes :
    (tab.r2688.full K N tab).Vanishes bad value :=
  r2688_ok.vanishes tab_ready (by decide +kernel)

theorem r2689_vanishes :
    (tab.r2689.full K N tab).Vanishes bad value :=
  r2689_ok.vanishes tab_ready (by decide +kernel)

theorem r2690_vanishes :
    (tab.r2690.full K N tab).Vanishes bad value :=
  r2690_ok.vanishes tab_ready (by decide +kernel)

theorem r2691_vanishes :
    (tab.r2691.full K N tab).Vanishes bad value :=
  r2691_ok.vanishes tab_ready (by decide +kernel)

theorem r2692_vanishes :
    (tab.r2692.full K N tab).Vanishes bad value :=
  r2692_ok.vanishes tab_ready (by decide +kernel)

theorem r2693_vanishes :
    (tab.r2693.full K N tab).Vanishes bad value :=
  r2693_ok.vanishes tab_ready (by decide +kernel)

theorem r2694_vanishes :
    (tab.r2694.full K N tab).Vanishes bad value :=
  r2694_ok.vanishes tab_ready (by decide +kernel)

theorem r2695_vanishes :
    (tab.r2695.full K N tab).Vanishes bad value :=
  r2695_ok.vanishes tab_ready (by decide +kernel)

theorem r2696_vanishes :
    (tab.r2696.full K N tab).Vanishes bad value :=
  r2696_ok.vanishes tab_ready (by decide +kernel)

theorem r2697_vanishes :
    (tab.r2697.full K N tab).Vanishes bad value :=
  r2697_ok.vanishes tab_ready (by decide +kernel)

theorem r2698_vanishes :
    (tab.r2698.full K N tab).Vanishes bad value :=
  r2698_ok.vanishes tab_ready (by decide +kernel)

theorem r2699_vanishes :
    (tab.r2699.full K N tab).Vanishes bad value :=
  r2699_ok.vanishes tab_ready (by decide +kernel)

theorem r2700_vanishes :
    (tab.r2700.full K N tab).Vanishes bad value :=
  r2700_ok.vanishes tab_ready (by decide +kernel)

theorem r2701_vanishes :
    (tab.r2701.full K N tab).Vanishes bad value :=
  r2701_ok.vanishes tab_ready (by decide +kernel)

theorem r2702_vanishes :
    (tab.r2702.full K N tab).Vanishes bad value :=
  r2702_ok.vanishes tab_ready (by decide +kernel)

theorem r2705_vanishes :
    (tab.r2705.full K N tab).Vanishes bad value :=
  r2705_ok.vanishes tab_ready (by decide +kernel)

theorem r2706_vanishes :
    (tab.r2706.full K N tab).Vanishes bad value :=
  r2706_ok.vanishes tab_ready (by decide +kernel)

theorem r2707_vanishes :
    (tab.r2707.full K N tab).Vanishes bad value :=
  r2707_ok.vanishes tab_ready (by decide +kernel)

theorem r2708_vanishes :
    (tab.r2708.full K N tab).Vanishes bad value :=
  r2708_ok.vanishes tab_ready (by decide +kernel)

theorem r2709_vanishes :
    (tab.r2709.full K N tab).Vanishes bad value :=
  r2709_ok.vanishes tab_ready (by decide +kernel)

theorem r2710_vanishes :
    (tab.r2710.full K N tab).Vanishes bad value :=
  r2710_ok.vanishes tab_ready (by decide +kernel)

theorem r2711_vanishes :
    (tab.r2711.full K N tab).Vanishes bad value :=
  r2711_ok.vanishes tab_ready (by decide +kernel)

theorem r2712_vanishes :
    (tab.r2712.full K N tab).Vanishes bad value :=
  r2712_ok.vanishes tab_ready (by decide +kernel)

theorem r2714_vanishes :
    (tab.r2714.full K N tab).Vanishes bad value :=
  r2714_ok.vanishes tab_ready (by decide +kernel)

theorem r2715_vanishes :
    (tab.r2715.full K N tab).Vanishes bad value :=
  r2715_ok.vanishes tab_ready (by decide +kernel)

theorem r2716_vanishes :
    (tab.r2716.full K N tab).Vanishes bad value :=
  r2716_ok.vanishes tab_ready (by decide +kernel)

theorem r2717_vanishes :
    (tab.r2717.full K N tab).Vanishes bad value :=
  r2717_ok.vanishes tab_ready (by decide +kernel)

theorem r2718_vanishes :
    (tab.r2718.full K N tab).Vanishes bad value :=
  r2718_ok.vanishes tab_ready (by decide +kernel)

theorem r2719_vanishes :
    (tab.r2719.full K N tab).Vanishes bad value :=
  r2719_ok.vanishes tab_ready (by decide +kernel)

theorem r2720_vanishes :
    (tab.r2720.full K N tab).Vanishes bad value :=
  r2720_ok.vanishes tab_ready (by decide +kernel)

theorem r2721_vanishes :
    (tab.r2721.full K N tab).Vanishes bad value :=
  r2721_ok.vanishes tab_ready (by decide +kernel)

theorem r2724_vanishes :
    (tab.r2724.full K N tab).Vanishes bad value :=
  r2724_ok.vanishes tab_ready (by decide +kernel)

theorem r2726_vanishes :
    (tab.r2726.full K N tab).Vanishes bad value :=
  r2726_ok.vanishes tab_ready (by decide +kernel)

theorem r2727_vanishes :
    (tab.r2727.full K N tab).Vanishes bad value :=
  r2727_ok.vanishes tab_ready (by decide +kernel)

theorem r2728_vanishes :
    (tab.r2728.full K N tab).Vanishes bad value :=
  r2728_ok.vanishes tab_ready (by decide +kernel)

theorem r2729_vanishes :
    (tab.r2729.full K N tab).Vanishes bad value :=
  r2729_ok.vanishes tab_ready (by decide +kernel)

theorem r2730_vanishes :
    (tab.r2730.full K N tab).Vanishes bad value :=
  r2730_ok.vanishes tab_ready (by decide +kernel)

theorem r2731_vanishes :
    (tab.r2731.full K N tab).Vanishes bad value :=
  r2731_ok.vanishes tab_ready (by decide +kernel)

theorem r2732_vanishes :
    (tab.r2732.full K N tab).Vanishes bad value :=
  r2732_ok.vanishes tab_ready (by decide +kernel)

theorem r2734_vanishes :
    (tab.r2734.full K N tab).Vanishes bad value :=
  r2734_ok.vanishes tab_ready (by decide +kernel)

theorem r2735_vanishes :
    (tab.r2735.full K N tab).Vanishes bad value :=
  r2735_ok.vanishes tab_ready (by decide +kernel)

theorem r2736_vanishes :
    (tab.r2736.full K N tab).Vanishes bad value :=
  r2736_ok.vanishes tab_ready (by decide +kernel)

theorem r2741_vanishes :
    (tab.r2741.full K N tab).Vanishes bad value :=
  r2741_ok.vanishes tab_ready (by decide +kernel)

theorem r2742_vanishes :
    (tab.r2742.full K N tab).Vanishes bad value :=
  r2742_ok.vanishes tab_ready (by decide +kernel)

theorem r2743_vanishes :
    (tab.r2743.full K N tab).Vanishes bad value :=
  r2743_ok.vanishes tab_ready (by decide +kernel)

theorem r2744_vanishes :
    (tab.r2744.full K N tab).Vanishes bad value :=
  r2744_ok.vanishes tab_ready (by decide +kernel)

theorem r2747_vanishes :
    (tab.r2747.full K N tab).Vanishes bad value :=
  r2747_ok.vanishes tab_ready (by decide +kernel)

theorem r2748_vanishes :
    (tab.r2748.full K N tab).Vanishes bad value :=
  r2748_ok.vanishes tab_ready (by decide +kernel)

theorem r2749_vanishes :
    (tab.r2749.full K N tab).Vanishes bad value :=
  r2749_ok.vanishes tab_ready (by decide +kernel)

theorem r2750_vanishes :
    (tab.r2750.full K N tab).Vanishes bad value :=
  r2750_ok.vanishes tab_ready (by decide +kernel)

theorem r2751_vanishes :
    (tab.r2751.full K N tab).Vanishes bad value :=
  r2751_ok.vanishes tab_ready (by decide +kernel)

theorem r2752_vanishes :
    (tab.r2752.full K N tab).Vanishes bad value :=
  r2752_ok.vanishes tab_ready (by decide +kernel)

theorem r2753_vanishes :
    (tab.r2753.full K N tab).Vanishes bad value :=
  r2753_ok.vanishes tab_ready (by decide +kernel)

theorem r2754_vanishes :
    (tab.r2754.full K N tab).Vanishes bad value :=
  r2754_ok.vanishes tab_ready (by decide +kernel)

theorem r2755_vanishes :
    (tab.r2755.full K N tab).Vanishes bad value :=
  r2755_ok.vanishes tab_ready (by decide +kernel)

theorem r2756_vanishes :
    (tab.r2756.full K N tab).Vanishes bad value :=
  r2756_ok.vanishes tab_ready (by decide +kernel)

theorem r2757_vanishes :
    (tab.r2757.full K N tab).Vanishes bad value :=
  r2757_ok.vanishes tab_ready (by decide +kernel)

theorem r2758_vanishes :
    (tab.r2758.full K N tab).Vanishes bad value :=
  r2758_ok.vanishes tab_ready (by decide +kernel)

theorem r2759_vanishes :
    (tab.r2759.full K N tab).Vanishes bad value :=
  r2759_ok.vanishes tab_ready (by decide +kernel)

theorem r2763_vanishes :
    (tab.r2763.full K N tab).Vanishes bad value :=
  r2763_ok.vanishes tab_ready (by decide +kernel)

theorem r2764_vanishes :
    (tab.r2764.full K N tab).Vanishes bad value :=
  r2764_ok.vanishes tab_ready (by decide +kernel)

theorem r2765_vanishes :
    (tab.r2765.full K N tab).Vanishes bad value :=
  r2765_ok.vanishes tab_ready (by decide +kernel)

theorem r2766_vanishes :
    (tab.r2766.full K N tab).Vanishes bad value :=
  r2766_ok.vanishes tab_ready (by decide +kernel)

theorem r2767_vanishes :
    (tab.r2767.full K N tab).Vanishes bad value :=
  r2767_ok.vanishes tab_ready (by decide +kernel)

theorem r2768_vanishes :
    (tab.r2768.full K N tab).Vanishes bad value :=
  r2768_ok.vanishes tab_ready (by decide +kernel)

theorem r2769_vanishes :
    (tab.r2769.full K N tab).Vanishes bad value :=
  r2769_ok.vanishes tab_ready (by decide +kernel)

theorem r2770_vanishes :
    (tab.r2770.full K N tab).Vanishes bad value :=
  r2770_ok.vanishes tab_ready (by decide +kernel)

theorem r2771_vanishes :
    (tab.r2771.full K N tab).Vanishes bad value :=
  r2771_ok.vanishes tab_ready (by decide +kernel)

theorem r2772_vanishes :
    (tab.r2772.full K N tab).Vanishes bad value :=
  r2772_ok.vanishes tab_ready (by decide +kernel)

theorem r2773_vanishes :
    (tab.r2773.full K N tab).Vanishes bad value :=
  r2773_ok.vanishes tab_ready (by decide +kernel)

theorem r2774_vanishes :
    (tab.r2774.full K N tab).Vanishes bad value :=
  r2774_ok.vanishes tab_ready (by decide +kernel)

theorem r2777_vanishes :
    (tab.r2777.full K N tab).Vanishes bad value :=
  r2777_ok.vanishes tab_ready (by decide +kernel)

theorem r2778_vanishes :
    (tab.r2778.full K N tab).Vanishes bad value :=
  r2778_ok.vanishes tab_ready (by decide +kernel)

theorem r2779_vanishes :
    (tab.r2779.full K N tab).Vanishes bad value :=
  r2779_ok.vanishes tab_ready (by decide +kernel)

theorem r2781_vanishes :
    (tab.r2781.full K N tab).Vanishes bad value :=
  r2781_ok.vanishes tab_ready (by decide +kernel)

theorem r2782_vanishes :
    (tab.r2782.full K N tab).Vanishes bad value :=
  r2782_ok.vanishes tab_ready (by decide +kernel)

theorem r2783_vanishes :
    (tab.r2783.full K N tab).Vanishes bad value :=
  r2783_ok.vanishes tab_ready (by decide +kernel)

theorem r2784_vanishes :
    (tab.r2784.full K N tab).Vanishes bad value :=
  r2784_ok.vanishes tab_ready (by decide +kernel)

theorem r2785_vanishes :
    (tab.r2785.full K N tab).Vanishes bad value :=
  r2785_ok.vanishes tab_ready (by decide +kernel)

theorem r2787_vanishes :
    (tab.r2787.full K N tab).Vanishes bad value :=
  r2787_ok.vanishes tab_ready (by decide +kernel)

theorem r2788_vanishes :
    (tab.r2788.full K N tab).Vanishes bad value :=
  r2788_ok.vanishes tab_ready (by decide +kernel)

theorem r2789_vanishes :
    (tab.r2789.full K N tab).Vanishes bad value :=
  r2789_ok.vanishes tab_ready (by decide +kernel)

theorem r2791_vanishes :
    (tab.r2791.full K N tab).Vanishes bad value :=
  r2791_ok.vanishes tab_ready (by decide +kernel)

theorem r2792_vanishes :
    (tab.r2792.full K N tab).Vanishes bad value :=
  r2792_ok.vanishes tab_ready (by decide +kernel)

theorem r2793_vanishes :
    (tab.r2793.full K N tab).Vanishes bad value :=
  r2793_ok.vanishes tab_ready (by decide +kernel)

theorem r2794_vanishes :
    (tab.r2794.full K N tab).Vanishes bad value :=
  r2794_ok.vanishes tab_ready (by decide +kernel)

theorem r2795_vanishes :
    (tab.r2795.full K N tab).Vanishes bad value :=
  r2795_ok.vanishes tab_ready (by decide +kernel)

theorem r2796_vanishes :
    (tab.r2796.full K N tab).Vanishes bad value :=
  r2796_ok.vanishes tab_ready (by decide +kernel)

theorem r2798_vanishes :
    (tab.r2798.full K N tab).Vanishes bad value :=
  r2798_ok.vanishes tab_ready (by decide +kernel)

theorem r2816_vanishes :
    (tab.r2816.full K N tab).Vanishes bad value :=
  r2816_ok.vanishes tab_ready (by decide +kernel)

theorem r2817_vanishes :
    (tab.r2817.full K N tab).Vanishes bad value :=
  r2817_ok.vanishes tab_ready (by decide +kernel)

theorem r2818_vanishes :
    (tab.r2818.full K N tab).Vanishes bad value :=
  r2818_ok.vanishes tab_ready (by decide +kernel)

theorem r2819_vanishes :
    (tab.r2819.full K N tab).Vanishes bad value :=
  r2819_ok.vanishes tab_ready (by decide +kernel)

theorem r2820_vanishes :
    (tab.r2820.full K N tab).Vanishes bad value :=
  r2820_ok.vanishes tab_ready (by decide +kernel)

theorem r2821_vanishes :
    (tab.r2821.full K N tab).Vanishes bad value :=
  r2821_ok.vanishes tab_ready (by decide +kernel)

theorem r2822_vanishes :
    (tab.r2822.full K N tab).Vanishes bad value :=
  r2822_ok.vanishes tab_ready (by decide +kernel)

theorem r2823_vanishes :
    (tab.r2823.full K N tab).Vanishes bad value :=
  r2823_ok.vanishes tab_ready (by decide +kernel)

theorem r2824_vanishes :
    (tab.r2824.full K N tab).Vanishes bad value :=
  r2824_ok.vanishes tab_ready (by decide +kernel)

theorem r2825_vanishes :
    (tab.r2825.full K N tab).Vanishes bad value :=
  r2825_ok.vanishes tab_ready (by decide +kernel)

theorem r2826_vanishes :
    (tab.r2826.full K N tab).Vanishes bad value :=
  r2826_ok.vanishes tab_ready (by decide +kernel)

theorem r2834_vanishes :
    (tab.r2834.full K N tab).Vanishes bad value :=
  r2834_ok.vanishes tab_ready (by decide +kernel)

theorem r2835_vanishes :
    (tab.r2835.full K N tab).Vanishes bad value :=
  r2835_ok.vanishes tab_ready (by decide +kernel)

theorem r2836_vanishes :
    (tab.r2836.full K N tab).Vanishes bad value :=
  r2836_ok.vanishes tab_ready (by decide +kernel)

theorem r2837_vanishes :
    (tab.r2837.full K N tab).Vanishes bad value :=
  r2837_ok.vanishes tab_ready (by decide +kernel)

theorem r2840_vanishes :
    (tab.r2840.full K N tab).Vanishes bad value :=
  r2840_ok.vanishes tab_ready (by decide +kernel)

theorem r2842_vanishes :
    (tab.r2842.full K N tab).Vanishes bad value :=
  r2842_ok.vanishes tab_ready (by decide +kernel)

theorem r2843_vanishes :
    (tab.r2843.full K N tab).Vanishes bad value :=
  r2843_ok.vanishes tab_ready (by decide +kernel)

theorem r2845_vanishes :
    (tab.r2845.full K N tab).Vanishes bad value :=
  r2845_ok.vanishes tab_ready (by decide +kernel)

theorem r2846_vanishes :
    (tab.r2846.full K N tab).Vanishes bad value :=
  r2846_ok.vanishes tab_ready (by decide +kernel)

theorem r2847_vanishes :
    (tab.r2847.full K N tab).Vanishes bad value :=
  r2847_ok.vanishes tab_ready (by decide +kernel)

theorem r2854_vanishes :
    (tab.r2854.full K N tab).Vanishes bad value :=
  r2854_ok.vanishes tab_ready (by decide +kernel)

theorem r2855_vanishes :
    (tab.r2855.full K N tab).Vanishes bad value :=
  r2855_ok.vanishes tab_ready (by decide +kernel)

theorem r2858_vanishes :
    (tab.r2858.full K N tab).Vanishes bad value :=
  r2858_ok.vanishes tab_ready (by decide +kernel)

theorem r2859_vanishes :
    (tab.r2859.full K N tab).Vanishes bad value :=
  r2859_ok.vanishes tab_ready (by decide +kernel)

theorem r2860_vanishes :
    (tab.r2860.full K N tab).Vanishes bad value :=
  r2860_ok.vanishes tab_ready (by decide +kernel)

theorem r2861_vanishes :
    (tab.r2861.full K N tab).Vanishes bad value :=
  r2861_ok.vanishes tab_ready (by decide +kernel)

theorem r2863_vanishes :
    (tab.r2863.full K N tab).Vanishes bad value :=
  r2863_ok.vanishes tab_ready (by decide +kernel)

theorem r2865_vanishes :
    (tab.r2865.full K N tab).Vanishes bad value :=
  r2865_ok.vanishes tab_ready (by decide +kernel)

theorem r2866_vanishes :
    (tab.r2866.full K N tab).Vanishes bad value :=
  r2866_ok.vanishes tab_ready (by decide +kernel)

theorem r2867_vanishes :
    (tab.r2867.full K N tab).Vanishes bad value :=
  r2867_ok.vanishes tab_ready (by decide +kernel)

theorem r2868_vanishes :
    (tab.r2868.full K N tab).Vanishes bad value :=
  r2868_ok.vanishes tab_ready (by decide +kernel)

theorem r2870_vanishes :
    (tab.r2870.full K N tab).Vanishes bad value :=
  r2870_ok.vanishes tab_ready (by decide +kernel)

theorem r2871_vanishes :
    (tab.r2871.full K N tab).Vanishes bad value :=
  r2871_ok.vanishes tab_ready (by decide +kernel)

theorem r2881_vanishes :
    (tab.r2881.full K N tab).Vanishes bad value :=
  r2881_ok.vanishes tab_ready (by decide +kernel)

theorem r2923_vanishes :
    (tab.r2923.full K N tab).Vanishes bad value :=
  r2923_ok.vanishes tab_ready (by decide +kernel)

theorem r2928_vanishes :
    (tab.r2928.full K N tab).Vanishes bad value :=
  r2928_ok.vanishes tab_ready (by decide +kernel)

theorem r2929_vanishes :
    (tab.r2929.full K N tab).Vanishes bad value :=
  r2929_ok.vanishes tab_ready (by decide +kernel)

theorem r2932_vanishes :
    (tab.r2932.full K N tab).Vanishes bad value :=
  r2932_ok.vanishes tab_ready (by decide +kernel)

theorem r2933_vanishes :
    (tab.r2933.full K N tab).Vanishes bad value :=
  r2933_ok.vanishes tab_ready (by decide +kernel)

theorem r2942_vanishes :
    (tab.r2942.full K N tab).Vanishes bad value :=
  r2942_ok.vanishes tab_ready (by decide +kernel)

theorem r2959_vanishes :
    (tab.r2959.full K N tab).Vanishes bad value :=
  r2959_ok.vanishes tab_ready (by decide +kernel)

theorem r2960_vanishes :
    (tab.r2960.full K N tab).Vanishes bad value :=
  r2960_ok.vanishes tab_ready (by decide +kernel)

theorem r2963_vanishes :
    (tab.r2963.full K N tab).Vanishes bad value :=
  r2963_ok.vanishes tab_ready (by decide +kernel)

theorem r2974_vanishes :
    (tab.r2974.full K N tab).Vanishes bad value :=
  r2974_ok.vanishes tab_ready (by decide +kernel)

theorem r2975_vanishes :
    (tab.r2975.full K N tab).Vanishes bad value :=
  r2975_ok.vanishes tab_ready (by decide +kernel)

theorem r2977_vanishes :
    (tab.r2977.full K N tab).Vanishes bad value :=
  r2977_ok.vanishes tab_ready (by decide +kernel)

theorem r2978_vanishes :
    (tab.r2978.full K N tab).Vanishes bad value :=
  r2978_ok.vanishes tab_ready (by decide +kernel)

theorem r2979_vanishes :
    (tab.r2979.full K N tab).Vanishes bad value :=
  r2979_ok.vanishes tab_ready (by decide +kernel)

theorem r2981_vanishes :
    (tab.r2981.full K N tab).Vanishes bad value :=
  r2981_ok.vanishes tab_ready (by decide +kernel)

theorem r2982_vanishes :
    (tab.r2982.full K N tab).Vanishes bad value :=
  r2982_ok.vanishes tab_ready (by decide +kernel)

theorem r2991_vanishes :
    (tab.r2991.full K N tab).Vanishes bad value :=
  r2991_ok.vanishes tab_ready (by decide +kernel)

theorem r2993_vanishes :
    (tab.r2993.full K N tab).Vanishes bad value :=
  r2993_ok.vanishes tab_ready (by decide +kernel)

theorem r3007_vanishes :
    (tab.r3007.full K N tab).Vanishes bad value :=
  r3007_ok.vanishes tab_ready (by decide +kernel)

theorem r3015_vanishes :
    (tab.r3015.full K N tab).Vanishes bad value :=
  r3015_ok.vanishes tab_ready (by decide +kernel)

theorem r3016_vanishes :
    (tab.r3016.full K N tab).Vanishes bad value :=
  r3016_ok.vanishes tab_ready (by decide +kernel)

theorem r3020_vanishes :
    (tab.r3020.full K N tab).Vanishes bad value :=
  r3020_ok.vanishes tab_ready (by decide +kernel)

theorem r3021_vanishes :
    (tab.r3021.full K N tab).Vanishes bad value :=
  r3021_ok.vanishes tab_ready (by decide +kernel)

theorem r3022_vanishes :
    (tab.r3022.full K N tab).Vanishes bad value :=
  r3022_ok.vanishes tab_ready (by decide +kernel)

theorem r3029_vanishes :
    (tab.r3029.full K N tab).Vanishes bad value :=
  r3029_ok.vanishes tab_ready (by decide +kernel)

theorem r3033_vanishes :
    (tab.r3033.full K N tab).Vanishes bad value :=
  r3033_ok.vanishes tab_ready (by decide +kernel)

theorem r3034_vanishes :
    (tab.r3034.full K N tab).Vanishes bad value :=
  r3034_ok.vanishes tab_ready (by decide +kernel)

theorem r3036_vanishes :
    (tab.r3036.full K N tab).Vanishes bad value :=
  r3036_ok.vanishes tab_ready (by decide +kernel)

theorem r3037_vanishes :
    (tab.r3037.full K N tab).Vanishes bad value :=
  r3037_ok.vanishes tab_ready (by decide +kernel)

theorem r3048_vanishes :
    (tab.r3048.full K N tab).Vanishes bad value :=
  r3048_ok.vanishes tab_ready (by decide +kernel)

theorem r3053_vanishes :
    (tab.r3053.full K N tab).Vanishes bad value :=
  r3053_ok.vanishes tab_ready (by decide +kernel)

theorem r3062_vanishes :
    (tab.r3062.full K N tab).Vanishes bad value :=
  r3062_ok.vanishes tab_ready (by decide +kernel)

theorem r3067_vanishes :
    (tab.r3067.full K N tab).Vanishes bad value :=
  r3067_ok.vanishes tab_ready (by decide +kernel)

theorem r3077_vanishes :
    (tab.r3077.full K N tab).Vanishes bad value :=
  r3077_ok.vanishes tab_ready (by decide +kernel)

theorem r3085_vanishes :
    (tab.r3085.full K N tab).Vanishes bad value :=
  r3085_ok.vanishes tab_ready (by decide +kernel)

theorem r3087_vanishes :
    (tab.r3087.full K N tab).Vanishes bad value :=
  r3087_ok.vanishes tab_ready (by decide +kernel)

theorem r3089_vanishes :
    (tab.r3089.full K N tab).Vanishes bad value :=
  r3089_ok.vanishes tab_ready (by decide +kernel)

theorem r3091_vanishes :
    (tab.r3091.full K N tab).Vanishes bad value :=
  r3091_ok.vanishes tab_ready (by decide +kernel)

theorem r3092_vanishes :
    (tab.r3092.full K N tab).Vanishes bad value :=
  r3092_ok.vanishes tab_ready (by decide +kernel)

theorem r3096_vanishes :
    (tab.r3096.full K N tab).Vanishes bad value :=
  r3096_ok.vanishes tab_ready (by decide +kernel)

theorem r3100_vanishes :
    (tab.r3100.full K N tab).Vanishes bad value :=
  r3100_ok.vanishes tab_ready (by decide +kernel)

theorem r3102_vanishes :
    (tab.r3102.full K N tab).Vanishes bad value :=
  r3102_ok.vanishes tab_ready (by decide +kernel)

theorem r3111_vanishes :
    (tab.r3111.full K N tab).Vanishes bad value :=
  r3111_ok.vanishes tab_ready (by decide +kernel)

theorem r3116_vanishes :
    (tab.r3116.full K N tab).Vanishes bad value :=
  r3116_ok.vanishes tab_ready (by decide +kernel)

theorem r3117_vanishes :
    (tab.r3117.full K N tab).Vanishes bad value :=
  r3117_ok.vanishes tab_ready (by decide +kernel)

theorem r3118_vanishes :
    (tab.r3118.full K N tab).Vanishes bad value :=
  r3118_ok.vanishes tab_ready (by decide +kernel)

theorem r3122_vanishes :
    (tab.r3122.full K N tab).Vanishes bad value :=
  r3122_ok.vanishes tab_ready (by decide +kernel)

theorem r3123_vanishes :
    (tab.r3123.full K N tab).Vanishes bad value :=
  r3123_ok.vanishes tab_ready (by decide +kernel)

theorem r3145_vanishes :
    (tab.r3145.full K N tab).Vanishes bad value :=
  r3145_ok.vanishes tab_ready (by decide +kernel)

theorem r3146_vanishes :
    (tab.r3146.full K N tab).Vanishes bad value :=
  r3146_ok.vanishes tab_ready (by decide +kernel)

theorem r3150_vanishes :
    (tab.r3150.full K N tab).Vanishes bad value :=
  r3150_ok.vanishes tab_ready (by decide +kernel)

theorem r3152_vanishes :
    (tab.r3152.full K N tab).Vanishes bad value :=
  r3152_ok.vanishes tab_ready (by decide +kernel)

theorem r3153_vanishes :
    (tab.r3153.full K N tab).Vanishes bad value :=
  r3153_ok.vanishes tab_ready (by decide +kernel)

theorem r3155_vanishes :
    (tab.r3155.full K N tab).Vanishes bad value :=
  r3155_ok.vanishes tab_ready (by decide +kernel)

theorem r3156_vanishes :
    (tab.r3156.full K N tab).Vanishes bad value :=
  r3156_ok.vanishes tab_ready (by decide +kernel)

theorem r3158_vanishes :
    (tab.r3158.full K N tab).Vanishes bad value :=
  r3158_ok.vanishes tab_ready (by decide +kernel)

theorem r3178_vanishes :
    (tab.r3178.full K N tab).Vanishes bad value :=
  r3178_ok.vanishes tab_ready (by decide +kernel)

theorem r3179_vanishes :
    (tab.r3179.full K N tab).Vanishes bad value :=
  r3179_ok.vanishes tab_ready (by decide +kernel)

theorem r3180_vanishes :
    (tab.r3180.full K N tab).Vanishes bad value :=
  r3180_ok.vanishes tab_ready (by decide +kernel)

theorem r3219_vanishes :
    (tab.r3219.full K N tab).Vanishes bad value :=
  r3219_ok.vanishes tab_ready (by decide +kernel)

theorem r3223_vanishes :
    (tab.r3223.full K N tab).Vanishes bad value :=
  r3223_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
