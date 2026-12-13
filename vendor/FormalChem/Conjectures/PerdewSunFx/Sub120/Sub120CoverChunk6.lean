import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y150LLLLRLRL_ok : y150.left.left.left.left.right.left.right.left.ok sub120Knots samples sector150.right 10240 1024 = true := by decide +kernel
theorem y134LLLLRLL_ok : y134.left.left.left.left.right.left.left.ok sub120Knots samples sector134.right 8192 2048 = true := by decide +kernel
theorem x150LRLLL_ok : x150.left.right.left.left.left.ok sub120Knots samples sector150.left 65536 8192 = true := by decide +kernel
theorem y150LLLLRR_ok : y150.left.left.left.left.right.right.ok sub120Knots samples sector150.right 12288 4096 = true := by decide +kernel
theorem x150LLLLL_ok : x150.left.left.left.left.left.ok sub120Knots samples sector150.left 0 8192 = true := by decide +kernel
theorem y134LLRLL_ok : y134.left.left.right.left.left.ok sub120Knots samples sector134.right 32768 8192 = true := by decide +kernel
theorem x118LLLRLLR_ok : x118.left.left.left.right.left.left.right.ok sub120Knots samples sector118.left 18432 2048 = true := by decide +kernel
theorem y102LLLRR_ok : y102.left.left.left.right.right.ok sub120Knots samples sector102.right 24576 8192 = true := by decide +kernel
theorem x134LLRRL_ok : x134.left.left.right.right.left.ok sub120Knots samples sector134.left 49152 8192 = true := by decide +kernel
theorem x118LLRRL_ok : x118.left.left.right.right.left.ok sub120Knots samples sector118.left 49152 8192 = true := by decide +kernel
theorem x102LRLRR_ok : x102.left.right.left.right.right.ok sub120Knots samples sector102.left 90112 8192 = true := by decide +kernel
theorem x102LLRRR_ok : x102.left.left.right.right.right.ok sub120Knots samples sector102.left 57344 8192 = true := by decide +kernel
theorem y54LLLR_ok : y54.left.left.left.right.ok sub120Knots samples sector54.right 16384 16384 = true := by decide +kernel
theorem sector6_ok : sector6.ok ends = true := by decide +kernel
theorem sector118_ok : sector118.ok ends = true := by decide +kernel
theorem x54LRLR_ok : x54.left.right.left.right.ok sub120Knots samples sector54.left 81920 16384 = true := by decide +kernel
theorem y22_ok : y22.ok sub120Knots samples sector22.right 0 262144 = true := by decide +kernel
theorem y166LRLR_ok : y166.left.right.left.right.ok sub120Knots samples sector166.right 81920 16384 = true := by decide +kernel
theorem y86LLLLL_ok : y86.left.left.left.left.left.ok sub120Knots samples sector86.right 0 8192 = true := by decide +kernel
theorem tiles118AAABBA_ok : tiles118AAABBA.ok sector118 16384 8192 4096 x118.left.left.left.right.left.left y118.left.left.left.left.right.left = true := by decide +kernel
theorem tiles150ABBBA_ok : tiles150ABBBA.ok sector150 65536 49152 8192 x150.left.right.left.left.left y150.left.left.right.right.left = true := by decide +kernel
theorem tiles166AACAAC_ok : tiles166AACAAC.ok sector166 36864 36864 4096 x166.left.left.right.left.left.right y166.left.left.right.left.left.right = true := by decide +kernel
theorem tiles70AABA_ok : tiles70AABA.ok sector70 32768 0 16384 x70.left.left.right.left y70.left.left.left.left = true := by decide +kernel
theorem tiles54AA_ok : tiles54AA.ok sector54 0 0 65536 x54.left.left y54.left.left = true := by decide +kernel
theorem tiles102ABABD_ok : tiles102ABABD.ok sector102 73728 24576 8192 x102.left.right.left.left.right y102.left.left.left.right.right = true := by decide +kernel
theorem y166L_head : rootCheck sector166.right 0 131072 y166.left = true := by decide +kernel
theorem y166LL_head : rootCheck sector166.right 0 65536 y166.left.left = true := by decide +kernel
theorem y166LLLLR_head : rootCheck sector166.right 8192 8192 y166.left.left.left.left.right = true := by decide +kernel
theorem y150LL_head : rootCheck sector150.right 0 65536 y150.left.left = true := by decide +kernel
theorem y134LL_head : rootCheck sector134.right 0 65536 y134.left.left = true := by decide +kernel
theorem x166LRLL_head : rootCheck sector166.left 65536 16384 x166.left.right.left.left = true := by decide +kernel
theorem x166LLLL_head : rootCheck sector166.left 0 16384 x166.left.left.left.left = true := by decide +kernel
theorem y118_head : rootCheck sector118.right 0 262144 y118 = true := by decide +kernel
theorem x150_head : rootCheck sector150.left 0 262144 x150 = true := by decide +kernel
theorem x150LLLL_head : rootCheck sector150.left 0 16384 x150.left.left.left.left = true := by decide +kernel
theorem y102LLL_head : rootCheck sector102.right 0 32768 y102.left.left.left = true := by decide +kernel
theorem x134LLRR_head : rootCheck sector134.left 49152 16384 x134.left.left.right.right = true := by decide +kernel
theorem y86LR_ok : y86.left.right.ok sub120Knots samples sector86.right 65536 65536 = true := by decide +kernel
theorem x118LLL_head : rootCheck sector118.left 0 32768 x118.left.left.left = true := by decide +kernel
theorem tiles86ABC_ok : tiles86ABC.ok sector86 98304 0 32768 x86.left.right.right y86.left.left.left = true := by decide +kernel
theorem x102LRR_head : rootCheck sector102.left 98304 32768 x102.left.right.right = true := by decide +kernel
theorem x102LLLRR_head : rootCheck sector102.left 24576 8192 x102.left.left.left.right.right = true := by decide +kernel
theorem tiles118B_ok : tiles118B.ok sector118 131072 0 131072 x118.right y118.left = true := by decide +kernel
theorem tiles118ABBD_ok : tiles118ABBD.ok sector118 81920 49152 16384 x118.left.right.left.right y118.left.left.right.right = true := by decide +kernel
theorem x70LL_head : rootCheck sector70.left 0 65536 x70.left.left = true := by decide +kernel
theorem tiles118AABBD_ok : tiles118AABBD.ok sector118 40960 24576 8192 x118.left.left.right.left.right y118.left.left.left.right.right = true := by decide +kernel
theorem tiles150B_ok : tiles150B.ok sector150 131072 0 131072 x150.right y150.left = true := by decide +kernel
theorem tiles150AAAAB_ok : tiles150AAAAB.ok sector150 8192 0 8192 x150.left.left.left.left.right y150.left.left.left.left.left = true := by decide +kernel
theorem tiles166AAAAAB_ok : tiles166AAAAAB.ok sector166 4096 0 4096 x166.left.left.left.left.left.right y166.left.left.left.left.left.left = true := by decide +kernel
theorem tiles86AAC_ok : tiles86AAC.ok sector86 32768 32768 32768 x86.left.left.right y86.left.left.right = true := by decide +kernel
theorem tiles54AC_ok : tiles54AC.ok sector54 65536 65536 65536 x54.left.right y54.left.right = true := by decide +kernel
theorem tiles150ABBA_ok : tiles150ABBA.ok sector150 65536 32768 16384 x150.left.right.left.left y150.left.left.right.left = true := by decide +kernel
theorem tiles134AABBC_ok : tiles134AABBC.ok sector134 40960 16384 8192 x134.left.left.right.left.right y134.left.left.left.right.left = true := by decide +kernel
theorem tiles118AABBB_ok : tiles118AABBB.ok sector118 32768 24576 8192 x118.left.left.right.left.left y118.left.left.left.right.right = true := by decide +kernel
theorem tiles102ABBCB_ok : tiles102ABBCB.ok sector102 81920 40960 8192 x102.left.right.left.right.left y102.left.left.right.left.right = true := by decide +kernel
theorem y86R_ok : y86.right.ok sub120Knots samples sector86.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
