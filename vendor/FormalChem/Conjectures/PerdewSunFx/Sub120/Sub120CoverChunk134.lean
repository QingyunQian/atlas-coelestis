import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y150LLLRL_ok : y150.left.left.left.right.left.ok sub120Knots samples sector150.right 16384 8192 = true := by decide +kernel
theorem y166LLLLRRL_ok : y166.left.left.left.left.right.right.left.ok sub120Knots samples sector166.right 12288 2048 = true := by decide +kernel
theorem x166LRLLL_ok : x166.left.right.left.left.left.ok sub120Knots samples sector166.left 65536 8192 = true := by decide +kernel
theorem y166LLRLLR_ok : y166.left.left.right.left.left.right.ok sub120Knots samples sector166.right 36864 4096 = true := by decide +kernel
theorem y150LLLLRLRR_ok : y150.left.left.left.left.right.left.right.right.ok sub120Knots samples sector150.right 11264 1024 = true := by decide +kernel
theorem y150LLLRR_ok : y150.left.left.left.right.right.ok sub120Knots samples sector150.right 24576 8192 = true := by decide +kernel
theorem x166LLRLRR_ok : x166.left.left.right.left.right.right.ok sub120Knots samples sector166.left 45056 4096 = true := by decide +kernel
theorem x150LLRRR_ok : x150.left.left.right.right.right.ok sub120Knots samples sector150.left 57344 8192 = true := by decide +kernel
theorem y150LLRRR_ok : y150.left.left.right.right.right.ok sub120Knots samples sector150.right 57344 8192 = true := by decide +kernel
theorem x118LLRLL_ok : x118.left.left.right.left.left.ok sub120Knots samples sector118.left 32768 8192 = true := by decide +kernel
theorem x102LRLLR_ok : x102.left.right.left.left.right.ok sub120Knots samples sector102.left 73728 8192 = true := by decide +kernel
theorem x54R_ok : x54.right.ok sub120Knots samples sector54.left 131072 131072 = true := by decide +kernel
theorem x86R_ok : x86.right.ok sub120Knots samples sector86.left 131072 131072 = true := by decide +kernel
theorem x86LLRLR_ok : x86.left.left.right.left.right.ok sub120Knots samples sector86.left 40960 8192 = true := by decide +kernel
theorem sector102_ok : sector102.ok ends = true := by decide +kernel
theorem tiles150AAAACBB_ok : tiles150AAAACBB.ok sector150 12288 10240 2048 x150.left.left.left.left.right.right.left y150.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles134AAABB_ok : tiles134AAABB.ok sector134 16384 8192 8192 x134.left.left.left.right.left y134.left.left.left.left.right = true := by decide +kernel
theorem y166LRR_ok : y166.left.right.right.ok sub120Knots samples sector166.right 98304 32768 = true := by decide +kernel
theorem x102LLLL_ok : x102.left.left.left.left.ok sub120Knots samples sector102.left 0 16384 = true := by decide +kernel
theorem x70LLL_ok : x70.left.left.left.ok sub120Knots samples sector70.left 0 32768 = true := by decide +kernel
theorem tiles166AACAAA_ok : tiles166AACAAA.ok sector166 32768 32768 4096 x166.left.left.right.left.left.left y166.left.left.right.left.left.left = true := by decide +kernel
theorem tiles150ABBBD_ok : tiles150ABBBD.ok sector150 73728 57344 8192 x150.left.right.left.left.right y150.left.left.right.right.right = true := by decide +kernel
theorem tiles102ABBCC_ok : tiles102ABBCC.ok sector102 90112 32768 8192 x102.left.right.left.right.right y102.left.left.right.left.left = true := by decide +kernel
theorem tiles134AACBC_ok : tiles134AACBC.ok sector134 57344 32768 8192 x134.left.left.right.right.right y134.left.left.right.left.left = true := by decide +kernel
theorem tiles166AACAB_ok : tiles166AACAB.ok sector166 40960 32768 8192 x166.left.left.right.left.right y166.left.left.right.left.left = true := by decide +kernel
theorem tiles70ABCD_ok : tiles70ABCD.ok sector70 114688 16384 16384 x70.left.right.right.right y70.left.left.left.right = true := by decide +kernel
theorem y166LLRLR_head : rootCheck sector166.right 40960 8192 y166.left.left.right.left.right = true := by decide +kernel
theorem y166LLLLLR_head : rootCheck sector166.right 4096 4096 y166.left.left.left.left.left.right = true := by decide +kernel
theorem y150LLL_head : rootCheck sector150.right 0 32768 y150.left.left.left = true := by decide +kernel
theorem y134LLLR_head : rootCheck sector134.right 16384 16384 y134.left.left.left.right = true := by decide +kernel
theorem x166LLRL_head : rootCheck sector166.left 32768 16384 x166.left.left.right.left = true := by decide +kernel
theorem x166LLLLL_head : rootCheck sector166.left 0 8192 x166.left.left.left.left.left = true := by decide +kernel
theorem y118LLRL_head : rootCheck sector118.right 32768 16384 y118.left.left.right.left = true := by decide +kernel
theorem x150LL_head : rootCheck sector150.left 0 65536 x150.left.left = true := by decide +kernel
theorem tiles134AABBB_ok : tiles134AABBB.ok sector134 32768 24576 8192 x134.left.left.right.left.left y134.left.left.left.right.right = true := by decide +kernel
theorem x134LL_head : rootCheck sector134.left 0 65536 x134.left.left = true := by decide +kernel
theorem tiles70B_ok : tiles70B.ok sector70 131072 0 131072 x70.right y70.left = true := by decide +kernel
theorem tiles118ABD_ok : tiles118ABD.ok sector118 98304 32768 32768 x118.left.right.right y118.left.left.right = true := by decide +kernel
theorem x118LLRL_head : rootCheck sector118.left 32768 16384 x118.left.left.right.left = true := by decide +kernel
theorem y70LLL_head : rootCheck sector70.right 0 32768 y70.left.left.left = true := by decide +kernel
theorem x102L_head : rootCheck sector102.left 0 131072 x102.left = true := by decide +kernel
theorem x102LLL_head : rootCheck sector102.left 0 32768 x102.left.left.left = true := by decide +kernel
theorem tiles150AACBA_ok : tiles150AACBA.ok sector150 49152 32768 8192 x150.left.left.right.right.left y150.left.left.right.left.left = true := by decide +kernel
theorem x86LLL_head : rootCheck sector86.left 0 32768 x86.left.left.left = true := by decide +kernel
theorem x70LRR_head : rootCheck sector70.left 98304 32768 x70.left.right.right = true := by decide +kernel
theorem tiles166AACAAB_ok : tiles166AACAAB.ok sector166 36864 32768 4096 x166.left.left.right.left.left.right y166.left.left.right.left.left.left = true := by decide +kernel
theorem tiles166AAAB_ok : tiles166AAAB.ok sector166 16384 0 16384 x166.left.left.left.right y166.left.left.left.left = true := by decide +kernel
theorem tiles102ABDD_ok : tiles102ABDD.ok sector102 114688 49152 16384 x102.left.right.right.right y102.left.left.right.right = true := by decide +kernel
theorem tiles86C_ok : tiles86C.ok sector86 131072 131072 131072 x86.right y86.right = true := by decide +kernel
theorem tiles86AC_ok : tiles86AC.ok sector86 65536 65536 65536 x86.left.right y86.left.right = true := by decide +kernel
theorem tiles86ABAC_ok : tiles86ABAC.ok sector86 81920 0 16384 x86.left.right.left.right y86.left.left.left.left = true := by decide +kernel
theorem tiles70AABB_ok : tiles70AABB.ok sector70 32768 16384 16384 x70.left.left.right.left y70.left.left.left.right = true := by decide +kernel
theorem tiles150ABBC_ok : tiles150ABBC.ok sector150 81920 32768 16384 x150.left.right.left.right y150.left.left.right.left = true := by decide +kernel
theorem tiles134AACA_ok : tiles134AACA.ok sector134 32768 32768 16384 x134.left.left.right.left y134.left.left.right.left = true := by decide +kernel
theorem tiles118ABA_ok : tiles118ABA.ok sector118 65536 0 32768 x118.left.right.left y118.left.left.left = true := by decide +kernel
theorem tiles102ABBD_ok : tiles102ABBD.ok sector102 81920 49152 16384 x102.left.right.left.right y102.left.left.right.right = true := by decide +kernel
theorem tiles102AAAC_ok : tiles102AAAC.ok sector102 16384 16384 16384 x102.left.left.left.right y102.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
