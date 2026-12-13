import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLLLLR_ok : y166.left.left.left.left.left.left.left.right.ok sub120Knots samples sector166.right 1024 1024 = true := by decide +kernel
theorem x150LLRRL_ok : x150.left.left.right.right.left.ok sub120Knots samples sector150.left 49152 8192 = true := by decide +kernel
theorem y166LRLL_ok : y166.left.right.left.left.ok sub120Knots samples sector166.right 65536 16384 = true := by decide +kernel
theorem x150LLLLRRRL_ok : x150.left.left.left.left.right.right.right.left.ok sub120Knots samples sector150.left 14336 1024 = true := by decide +kernel
theorem x166LLLRRR_ok : x166.left.left.left.right.right.right.ok sub120Knots samples sector166.left 28672 4096 = true := by decide +kernel
theorem x150LLLRLR_ok : x150.left.left.left.right.left.right.ok sub120Knots samples sector150.left 20480 4096 = true := by decide +kernel
theorem y118LLLRR_ok : y118.left.left.left.right.right.ok sub120Knots samples sector118.right 24576 8192 = true := by decide +kernel
theorem y70LLLR_ok : y70.left.left.left.right.ok sub120Knots samples sector70.right 16384 16384 = true := by decide +kernel
theorem x134LLLRR_ok : x134.left.left.left.right.right.ok sub120Knots samples sector134.left 24576 8192 = true := by decide +kernel
theorem y166LLLLRRR_ok : y166.left.left.left.left.right.right.right.ok sub120Knots samples sector166.right 14336 2048 = true := by decide +kernel
theorem x166LLLLRRR_ok : x166.left.left.left.left.right.right.right.ok sub120Knots samples sector166.left 14336 2048 = true := by decide +kernel
theorem y54LLLL_ok : y54.left.left.left.left.ok sub120Knots samples sector54.right 0 16384 = true := by decide +kernel
theorem x134LRR_ok : x134.left.right.right.ok sub120Knots samples sector134.left 98304 32768 = true := by decide +kernel
theorem sector22_ok : sector22.ok ends = true := by decide +kernel
theorem x70LLRR_ok : x70.left.left.right.right.ok sub120Knots samples sector70.left 49152 16384 = true := by decide +kernel
theorem x54LRLL_ok : x54.left.right.left.left.ok sub120Knots samples sector54.left 65536 16384 = true := by decide +kernel
theorem x38LRR_ok : x38.left.right.right.ok sub120Knots samples sector38.left 98304 32768 = true := by decide +kernel
theorem y166R_ok : y166.right.ok sub120Knots samples sector166.right 131072 131072 = true := by decide +kernel
theorem tiles150AAAACBD_ok : tiles150AAAACBD.ok sector150 14336 10240 2048 x150.left.left.left.left.right.right.right y150.left.left.left.left.right.left.right = true := by decide +kernel
theorem y150R_ok : y150.right.ok sub120Knots samples sector150.right 131072 131072 = true := by decide +kernel
theorem tiles134AAAC_ok : tiles134AAAC.ok sector134 16384 16384 16384 x134.left.left.left.right y134.left.left.left.right = true := by decide +kernel
theorem tiles54ABC_ok : tiles54ABC.ok sector54 98304 0 32768 x54.left.right.right y54.left.left.left = true := by decide +kernel
theorem tiles86AABA_ok : tiles86AABA.ok sector86 32768 0 16384 x86.left.left.right.left y86.left.left.left.left = true := by decide +kernel
theorem tiles6_ok : tiles6.ok sector6 0 0 262144 x6 y6 = true := by decide +kernel
theorem tiles86ABAB_ok : tiles86ABAB.ok sector86 65536 16384 16384 x86.left.right.left.left y86.left.left.left.right = true := by decide +kernel
theorem tiles166AACACB_ok : tiles166AACACB.ok sector166 45056 40960 4096 x166.left.left.right.left.right.right y166.left.left.right.left.right.left = true := by decide +kernel
theorem y166LLLRLL_head : rootCheck sector166.right 16384 4096 y166.left.left.left.right.left.left = true := by decide +kernel
theorem y150_head : rootCheck sector150.right 0 262144 y150 = true := by decide +kernel
theorem y134_head : rootCheck sector134.right 0 262144 y134 = true := by decide +kernel
theorem x166LR_head : rootCheck sector166.left 65536 65536 x166.left.right = true := by decide +kernel
theorem x166LLLRL_head : rootCheck sector166.left 16384 8192 x166.left.left.left.right.left = true := by decide +kernel
theorem x166LLLLLLL_head : rootCheck sector166.left 0 2048 x166.left.left.left.left.left.left.left = true := by decide +kernel
theorem tiles150AAAACA_ok : tiles150AAAACA.ok sector150 8192 8192 4096 x150.left.left.left.left.right.left y150.left.left.left.left.right.left = true := by decide +kernel
theorem x150LLLRL_head : rootCheck sector150.left 16384 8192 x150.left.left.left.right.left = true := by decide +kernel
theorem y102LLRL_head : rootCheck sector102.right 32768 16384 y102.left.left.right.left = true := by decide +kernel
theorem x134LRLL_head : rootCheck sector134.left 65536 16384 x134.left.right.left.left = true := by decide +kernel
theorem x134LLLLRRR_head : rootCheck sector134.left 14336 2048 x134.left.left.left.left.right.right.right = true := by decide +kernel
theorem tiles86ABDC_ok : tiles86ABDC.ok sector86 114688 32768 16384 x86.left.right.right.right y86.left.left.right.left = true := by decide +kernel
theorem x118LLRR_head : rootCheck sector118.left 49152 16384 x118.left.left.right.right = true := by decide +kernel
theorem y70LL_head : rootCheck sector70.right 0 65536 y70.left.left = true := by decide +kernel
theorem x102_head : rootCheck sector102.left 0 262144 x102 = true := by decide +kernel
theorem x102LLRL_head : rootCheck sector102.left 32768 16384 x102.left.left.right.left = true := by decide +kernel
theorem tiles150AACC_ok : tiles150AACC.ok sector150 49152 49152 16384 x150.left.left.right.right y150.left.left.right.right = true := by decide +kernel
theorem x86LLRL_head : rootCheck sector86.left 32768 16384 x86.left.left.right.left = true := by decide +kernel
theorem x70LR_head : rootCheck sector70.left 65536 65536 x70.left.right = true := by decide +kernel
theorem tiles134AAAAA_ok : tiles134AAAAA.ok sector134 0 0 8192 x134.left.left.left.left.left y134.left.left.left.left.left = true := by decide +kernel
theorem x38L_head : rootCheck sector38.left 0 131072 x38.left = true := by decide +kernel
theorem x38LRL_head : rootCheck sector38.left 65536 32768 x38.left.right.left = true := by decide +kernel
theorem tiles150ABBBB_ok : tiles150ABBBB.ok sector150 65536 57344 8192 x150.left.right.left.left.left y150.left.left.right.right.right = true := by decide +kernel
theorem tiles70AAC_ok : tiles70AAC.ok sector70 32768 32768 32768 x70.left.left.right y70.left.left.right = true := by decide +kernel
theorem tiles150ABD_ok : tiles150ABD.ok sector150 98304 32768 32768 x150.left.right.right y150.left.left.right = true := by decide +kernel
theorem tiles134AACC_ok : tiles134AACC.ok sector134 49152 49152 16384 x134.left.left.right.right y134.left.left.right.right = true := by decide +kernel
theorem tiles118ABBB_ok : tiles118ABBB.ok sector118 65536 49152 16384 x118.left.right.left.left y118.left.left.right.right = true := by decide +kernel
theorem tiles102ABDAC_ok : tiles102ABDAC.ok sector102 106496 32768 8192 x102.left.right.right.left.right y102.left.left.right.left.left = true := by decide +kernel
theorem tiles102AABDB_ok : tiles102AABDB.ok sector102 49152 24576 8192 x102.left.left.right.right.left y102.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
