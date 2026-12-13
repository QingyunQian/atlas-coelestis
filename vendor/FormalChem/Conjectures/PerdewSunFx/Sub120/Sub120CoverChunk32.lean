import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLRRR_ok : y166.left.left.right.right.right.ok sub120Knots samples sector166.right 57344 8192 = true := by decide +kernel
theorem x166LLRLLL_ok : x166.left.left.right.left.left.left.ok sub120Knots samples sector166.left 32768 4096 = true := by decide +kernel
theorem y166LLLLRLR_ok : y166.left.left.left.left.right.left.right.ok sub120Knots samples sector166.right 10240 2048 = true := by decide +kernel
theorem x166LLLLRRL_ok : x166.left.left.left.left.right.right.left.ok sub120Knots samples sector166.left 12288 2048 = true := by decide +kernel
theorem x118LLLRLR_ok : x118.left.left.left.right.left.right.ok sub120Knots samples sector118.left 20480 4096 = true := by decide +kernel
theorem x166LLLRLLL_ok : x166.left.left.left.right.left.left.left.ok sub120Knots samples sector166.left 16384 2048 = true := by decide +kernel
theorem y118LLRLL_ok : y118.left.left.right.left.left.ok sub120Knots samples sector118.right 32768 8192 = true := by decide +kernel
theorem x102LLLRLRR_ok : x102.left.left.left.right.left.right.right.ok sub120Knots samples sector102.left 22528 2048 = true := by decide +kernel
theorem y86LLR_ok : y86.left.left.right.ok sub120Knots samples sector86.right 32768 32768 = true := by decide +kernel
theorem x118LLRLR_ok : x118.left.left.right.left.right.ok sub120Knots samples sector118.left 40960 8192 = true := by decide +kernel
theorem x102LRLRL_ok : x102.left.right.left.right.left.ok sub120Knots samples sector102.left 81920 8192 = true := by decide +kernel
theorem x102LLRRL_ok : x102.left.left.right.right.left.ok sub120Knots samples sector102.left 49152 8192 = true := by decide +kernel
theorem y102LLLLRR_ok : y102.left.left.left.left.right.right.ok sub120Knots samples sector102.right 12288 4096 = true := by decide +kernel
theorem x134LLLLRRRL_ok : x134.left.left.left.left.right.right.right.left.ok sub120Knots samples sector134.left 14336 1024 = true := by decide +kernel
theorem x150LLLLRL_ok : x150.left.left.left.left.right.left.ok sub120Knots samples sector150.left 8192 4096 = true := by decide +kernel
theorem x118LLLL_ok : x118.left.left.left.left.ok sub120Knots samples sector118.left 0 16384 = true := by decide +kernel
theorem x150LRR_ok : x150.left.right.right.ok sub120Knots samples sector150.left 98304 32768 = true := by decide +kernel
theorem tiles166AAACAC_ok : tiles166AAACAC.ok sector166 20480 20480 4096 x166.left.left.left.right.left.right y166.left.left.left.right.left.right = true := by decide +kernel
theorem x38LRLR_ok : x38.left.right.left.right.ok sub120Knots samples sector38.left 81920 16384 = true := by decide +kernel
theorem tiles150AAACB_ok : tiles150AAACB.ok sector150 24576 16384 8192 x150.left.left.left.right.right y150.left.left.left.right.left = true := by decide +kernel
theorem y102LR_ok : y102.left.right.ok sub120Knots samples sector102.right 65536 65536 = true := by decide +kernel
theorem x54LLL_ok : x54.left.left.left.ok sub120Knots samples sector54.left 0 32768 = true := by decide +kernel
theorem tiles150AACBB_ok : tiles150AACBB.ok sector150 49152 40960 8192 x150.left.left.right.right.left y150.left.left.right.left.right = true := by decide +kernel
theorem tiles38ABA_ok : tiles38ABA.ok sector38 65536 0 32768 x38.left.right.left y38.left.left.left = true := by decide +kernel
theorem tiles166AACACAC_ok : tiles166AACACAC.ok sector166 43008 43008 2048 x166.left.left.right.left.right.left.right y166.left.left.right.left.right.left.right = true := by decide +kernel
theorem tiles102ABDAB_ok : tiles102ABDAB.ok sector102 98304 40960 8192 x102.left.right.right.left.left y102.left.left.right.left.right = true := by decide +kernel
theorem y166LLL_head : rootCheck sector166.right 0 32768 y166.left.left.left = true := by decide +kernel
theorem y166LLLLLRL_head : rootCheck sector166.right 4096 2048 y166.left.left.left.left.left.right.left = true := by decide +kernel
theorem y150LLLL_head : rootCheck sector150.right 0 16384 y150.left.left.left.left = true := by decide +kernel
theorem y134LLLLR_head : rootCheck sector134.right 8192 8192 y134.left.left.left.left.right = true := by decide +kernel
theorem x166LLRLL_head : rootCheck sector166.left 32768 8192 x166.left.left.right.left.left = true := by decide +kernel
theorem x166LLLLLRR_head : rootCheck sector166.left 6144 2048 x166.left.left.left.left.left.right.right = true := by decide +kernel
theorem y118LLLR_head : rootCheck sector118.right 16384 16384 y118.left.left.left.right = true := by decide +kernel
theorem x150LLRR_head : rootCheck sector150.left 49152 16384 x150.left.left.right.right = true := by decide +kernel
theorem y102_head : rootCheck sector102.right 0 262144 y102 = true := by decide +kernel
theorem y102LLLL_head : rootCheck sector102.right 0 16384 y102.left.left.left.left = true := by decide +kernel
theorem x134LLL_head : rootCheck sector134.left 0 32768 x134.left.left.left = true := by decide +kernel
theorem tiles118ABBAC_ok : tiles118ABBAC.ok sector118 73728 32768 8192 x118.left.right.left.left.right y118.left.left.right.left.left = true := by decide +kernel
theorem x118LLLRL_head : rootCheck sector118.left 16384 8192 x118.left.left.left.right.left = true := by decide +kernel
theorem tiles166AACCB_ok : tiles166AACCB.ok sector166 57344 49152 8192 x166.left.left.right.right.right y166.left.left.right.right.left = true := by decide +kernel
theorem x102LRLR_head : rootCheck sector102.left 81920 16384 x102.left.right.left.right = true := by decide +kernel
theorem x102LLLRL_head : rootCheck sector102.left 16384 8192 x102.left.left.left.right.left = true := by decide +kernel
theorem tiles166AAB_ok : tiles166AAB.ok sector166 32768 0 32768 x166.left.left.right y166.left.left.left = true := by decide +kernel
theorem x86LRRL_head : rootCheck sector86.left 98304 16384 x86.left.right.right.left = true := by decide +kernel
theorem tiles134AC_ok : tiles134AC.ok sector134 65536 65536 65536 x134.left.right y134.left.right = true := by decide +kernel
theorem x54LRL_head : rootCheck sector54.left 65536 32768 x54.left.right.left = true := by decide +kernel
theorem tiles134AAABD_ok : tiles134AAABD.ok sector134 24576 8192 8192 x134.left.left.left.right.right y134.left.left.left.left.right = true := by decide +kernel
theorem tiles102ABDC_ok : tiles102ABDC.ok sector102 114688 32768 16384 x102.left.right.right.right y102.left.left.right.left = true := by decide +kernel
theorem tiles134ABD_ok : tiles134ABD.ok sector134 98304 32768 32768 x134.left.right.right y134.left.left.right = true := by decide +kernel
theorem tiles70C_ok : tiles70C.ok sector70 131072 131072 131072 x70.right y70.right = true := by decide +kernel
theorem tiles54ABB_ok : tiles54ABB.ok sector54 65536 32768 32768 x54.left.right.left y54.left.left.right = true := by decide +kernel
theorem tiles150AACBC_ok : tiles150AACBC.ok sector150 57344 32768 8192 x150.left.left.right.right.right y150.left.left.right.left.left = true := by decide +kernel
theorem tiles134AAABC_ok : tiles134AAABC.ok sector134 24576 0 8192 x134.left.left.left.right.right y134.left.left.left.left.left = true := by decide +kernel
theorem tiles118AAABC_ok : tiles118AAABC.ok sector118 24576 0 8192 x118.left.left.left.right.right y118.left.left.left.left.left = true := by decide +kernel
theorem tiles102ABAD_ok : tiles102ABAD.ok sector102 81920 16384 16384 x102.left.right.left.right y102.left.left.left.right = true := by decide +kernel
theorem y70LR_ok : y70.left.right.ok sub120Knots samples sector70.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
