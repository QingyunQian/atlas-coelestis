import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLLRLL_ok : y166.left.left.left.left.left.right.left.left.ok sub120Knots samples sector166.right 4096 1024 = true := by decide +kernel
theorem x166LLLLLLRR_ok : x166.left.left.left.left.left.left.right.right.ok sub120Knots samples sector166.left 3072 1024 = true := by decide +kernel
theorem x166LLLRLLR_ok : x166.left.left.left.right.left.left.right.ok sub120Knots samples sector166.left 18432 2048 = true := by decide +kernel
theorem y166LLRRL_ok : y166.left.left.right.right.left.ok sub120Knots samples sector166.right 49152 8192 = true := by decide +kernel
theorem y150LLLLRLL_ok : y150.left.left.left.left.right.left.left.ok sub120Knots samples sector150.right 8192 2048 = true := by decide +kernel
theorem y166LLLRLR_ok : y166.left.left.left.right.left.right.ok sub120Knots samples sector166.right 20480 4096 = true := by decide +kernel
theorem y134LLLRR_ok : y134.left.left.left.right.right.ok sub120Knots samples sector134.right 24576 8192 = true := by decide +kernel
theorem y166LLLRLLL_ok : y166.left.left.left.right.left.left.left.ok sub120Knots samples sector166.right 16384 2048 = true := by decide +kernel
theorem x166LLLRLR_ok : x166.left.left.left.right.left.right.ok sub120Knots samples sector166.left 20480 4096 = true := by decide +kernel
theorem y166LLLRRL_ok : y166.left.left.left.right.right.left.ok sub120Knots samples sector166.right 24576 4096 = true := by decide +kernel
theorem x166LLLRRL_ok : x166.left.left.left.right.right.left.ok sub120Knots samples sector166.left 24576 4096 = true := by decide +kernel
theorem x86LRLL_ok : x86.left.right.left.left.ok sub120Knots samples sector86.left 65536 16384 = true := by decide +kernel
theorem x86LRRLL_ok : x86.left.right.right.left.left.ok sub120Knots samples sector86.left 98304 8192 = true := by decide +kernel
theorem sector86_ok : sector86.ok ends = true := by decide +kernel
theorem sector150_ok : sector150.ok ends = true := by decide +kernel
theorem x54LRRR_ok : x54.left.right.right.right.ok sub120Knots samples sector54.left 114688 16384 = true := by decide +kernel
theorem tiles166AAAAAAC_ok : tiles166AAAAAAC.ok sector166 2048 2048 2048 x166.left.left.left.left.left.left.right y166.left.left.left.left.left.left.right = true := by decide +kernel
theorem y102LLRR_ok : y102.left.left.right.right.ok sub120Knots samples sector102.right 49152 16384 = true := by decide +kernel
theorem x38LRLL_ok : x38.left.right.left.left.ok sub120Knots samples sector38.left 65536 16384 = true := by decide +kernel
theorem tiles150AAACA_ok : tiles150AAACA.ok sector150 16384 16384 8192 x150.left.left.left.right.left y150.left.left.left.right.left = true := by decide +kernel
theorem tiles150AAB_ok : tiles150AAB.ok sector150 32768 0 32768 x150.left.left.right y150.left.left.left = true := by decide +kernel
theorem tiles150AAAACBA_ok : tiles150AAAACBA.ok sector150 12288 8192 2048 x150.left.left.left.left.right.right.left y150.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles86ABAD_ok : tiles86ABAD.ok sector86 81920 16384 16384 x86.left.right.left.right y86.left.left.left.right = true := by decide +kernel
theorem tiles166AACACC_ok : tiles166AACACC.ok sector166 45056 45056 4096 x166.left.left.right.left.right.right y166.left.left.right.left.right.right = true := by decide +kernel
theorem tiles22A_ok : tiles22A.ok sector22 0 0 131072 x22.left y22.left = true := by decide +kernel
theorem tiles38ABC_ok : tiles38ABC.ok sector38 98304 0 32768 x38.left.right.right y38.left.left.left = true := by decide +kernel
theorem y166LLLRL_head : rootCheck sector166.right 16384 8192 y166.left.left.left.right.left = true := by decide +kernel
theorem y166LLLLLLL_head : rootCheck sector166.right 0 2048 y166.left.left.left.left.left.left.left = true := by decide +kernel
theorem y150LLLLRLR_head : rootCheck sector150.right 10240 2048 y150.left.left.left.left.right.left.right = true := by decide +kernel
theorem x166L_head : rootCheck sector166.left 0 131072 x166.left = true := by decide +kernel
theorem x166LLLRR_head : rootCheck sector166.left 24576 8192 x166.left.left.left.right.right = true := by decide +kernel
theorem x166LLLLLLR_head : rootCheck sector166.left 2048 2048 x166.left.left.left.left.left.left.right = true := by decide +kernel
theorem y118LLLLRL_head : rootCheck sector118.right 8192 4096 y118.left.left.left.left.right.left = true := by decide +kernel
theorem x150LLLR_head : rootCheck sector150.left 16384 16384 x150.left.left.left.right = true := by decide +kernel
theorem y102LLR_head : rootCheck sector102.right 32768 32768 y102.left.left.right = true := by decide +kernel
theorem x134L_head : rootCheck sector134.left 0 131072 x134.left = true := by decide +kernel
theorem x134LLLL_head : rootCheck sector134.left 0 16384 x134.left.left.left.left = true := by decide +kernel
theorem y86LLL_head : rootCheck sector86.right 0 32768 y86.left.left.left = true := by decide +kernel
theorem x118LRLL_head : rootCheck sector118.left 65536 16384 x118.left.right.left.left = true := by decide +kernel
theorem tiles102AABDD_ok : tiles102AABDD.ok sector102 57344 24576 8192 x102.left.left.right.right.right y102.left.left.left.right.right = true := by decide +kernel
theorem x102LLRR_head : rootCheck sector102.left 49152 16384 x102.left.left.right.right = true := by decide +kernel
theorem y54L_head : rootCheck sector54.right 0 131072 y54.left = true := by decide +kernel
theorem tiles166AAAACB_ok : tiles166AAAACB.ok sector166 12288 8192 4096 x166.left.left.left.left.right.right y166.left.left.left.left.right.left = true := by decide +kernel
theorem x86LLR_head : rootCheck sector86.left 32768 32768 x86.left.left.right = true := by decide +kernel
theorem x70L_head : rootCheck sector70.left 0 131072 x70.left = true := by decide +kernel
theorem tiles38AA_ok : tiles38AA.ok sector38 0 0 65536 x38.left.left y38.left.left = true := by decide +kernel
theorem x38_head : rootCheck sector38.left 0 262144 x38 = true := by decide +kernel
theorem x38LR_head : rootCheck sector38.left 65536 65536 x38.left.right = true := by decide +kernel
theorem tiles150C_ok : tiles150C.ok sector150 131072 131072 131072 x150.right y150.right = true := by decide +kernel
theorem tiles70ABCC_ok : tiles70ABCC.ok sector70 114688 0 16384 x70.left.right.right.right y70.left.left.left.left = true := by decide +kernel
theorem tiles38ABD_ok : tiles38ABD.ok sector38 98304 32768 32768 x38.left.right.right y38.left.left.right = true := by decide +kernel
theorem tiles134ABC_ok : tiles134ABC.ok sector134 98304 0 32768 x134.left.right.right y134.left.left.left = true := by decide +kernel
theorem tiles118ABC_ok : tiles118ABC.ok sector118 98304 0 32768 x118.left.right.right y118.left.left.left = true := by decide +kernel
theorem tiles102C_ok : tiles102C.ok sector102 131072 131072 131072 x102.right y102.right = true := by decide +kernel
theorem tiles102ABABA_ok : tiles102ABABA.ok sector102 65536 16384 8192 x102.left.right.left.left.left y102.left.left.left.right.left = true := by decide +kernel
theorem y134R_ok : y134.right.ok sub120Knots samples sector134.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
