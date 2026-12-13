import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLRLLL_ok : y166.left.left.right.left.left.left.ok sub120Knots samples sector166.right 32768 4096 = true := by decide +kernel
theorem x166LLLLRLL_ok : x166.left.left.left.left.right.left.left.ok sub120Knots samples sector166.left 8192 2048 = true := by decide +kernel
theorem y166LLLLLLLL_ok : y166.left.left.left.left.left.left.left.left.ok sub120Knots samples sector166.right 0 1024 = true := by decide +kernel
theorem y86LLLR_ok : y86.left.left.left.right.ok sub120Knots samples sector86.right 16384 16384 = true := by decide +kernel
theorem x166LLLLLRRL_ok : x166.left.left.left.left.left.right.right.left.ok sub120Knots samples sector166.left 6144 1024 = true := by decide +kernel
theorem x150LLLLRRLL_ok : x150.left.left.left.left.right.right.left.left.ok sub120Knots samples sector150.left 12288 1024 = true := by decide +kernel
theorem y118LLLRL_ok : y118.left.left.left.right.left.ok sub120Knots samples sector118.right 16384 8192 = true := by decide +kernel
theorem y102LLRLL_ok : y102.left.left.right.left.left.ok sub120Knots samples sector102.right 32768 8192 = true := by decide +kernel
theorem x134LRLLL_ok : x134.left.right.left.left.left.ok sub120Knots samples sector134.left 65536 8192 = true := by decide +kernel
theorem x118LLRRR_ok : x118.left.left.right.right.right.ok sub120Knots samples sector118.left 57344 8192 = true := by decide +kernel
theorem x118LRLRR_ok : x118.left.right.left.right.right.ok sub120Knots samples sector118.left 90112 8192 = true := by decide +kernel
theorem x102LRLLL_ok : x102.left.right.left.left.left.ok sub120Knots samples sector102.left 65536 8192 = true := by decide +kernel
theorem x86LRLRR_ok : x86.left.right.left.right.right.ok sub120Knots samples sector86.left 90112 8192 = true := by decide +kernel
theorem sector166_ok : sector166.ok ends = true := by decide +kernel
theorem x150LLLLRRRR_ok : x150.left.left.left.left.right.right.right.right.ok sub120Knots samples sector150.left 15360 1024 = true := by decide +kernel
theorem x134LLLRLR_ok : x134.left.left.left.right.left.right.ok sub120Knots samples sector134.left 20480 4096 = true := by decide +kernel
theorem tiles166AAAACC_ok : tiles166AAAACC.ok sector166 12288 12288 4096 x166.left.left.left.left.right.right y166.left.left.left.left.right.right = true := by decide +kernel
theorem x166LRR_ok : x166.left.right.right.ok sub120Knots samples sector166.left 98304 32768 = true := by decide +kernel
theorem x102LRRR_ok : x102.left.right.right.right.ok sub120Knots samples sector102.left 114688 16384 = true := by decide +kernel
theorem tiles166AACCA_ok : tiles166AACCA.ok sector166 49152 49152 8192 x166.left.left.right.right.left y166.left.left.right.right.left = true := by decide +kernel
theorem tiles166ACA_ok : tiles166ACA.ok sector166 65536 65536 32768 x166.left.right.left y166.left.right.left = true := by decide +kernel
theorem tiles118AABD_ok : tiles118AABD.ok sector118 49152 16384 16384 x118.left.left.right.right y118.left.left.left.right = true := by decide +kernel
theorem tiles54ABA_ok : tiles54ABA.ok sector54 65536 0 32768 x54.left.right.left y54.left.left.left = true := by decide +kernel
theorem tiles102ABABB_ok : tiles102ABABB.ok sector102 65536 24576 8192 x102.left.right.left.left.left y102.left.left.left.right.right = true := by decide +kernel
theorem x86LLLL_ok : x86.left.left.left.left.ok sub120Knots samples sector86.left 0 16384 = true := by decide +kernel
theorem tiles102AABDA_ok : tiles102AABDA.ok sector102 49152 16384 8192 x102.left.left.right.right.left y102.left.left.left.right.left = true := by decide +kernel
theorem y166LLLR_head : rootCheck sector166.right 16384 16384 y166.left.left.left.right = true := by decide +kernel
theorem y166LLLLLL_head : rootCheck sector166.right 0 4096 y166.left.left.left.left.left.left = true := by decide +kernel
theorem y150LLLLR_head : rootCheck sector150.right 8192 8192 y150.left.left.left.left.right = true := by decide +kernel
theorem y134LLLLRL_head : rootCheck sector134.right 8192 4096 y134.left.left.left.left.right.left = true := by decide +kernel
theorem x166LLL_head : rootCheck sector166.left 0 32768 x166.left.left.left = true := by decide +kernel
theorem x166LLLLLRL_head : rootCheck sector166.left 4096 2048 x166.left.left.left.left.left.right.left = true := by decide +kernel
theorem y118LLLL_head : rootCheck sector118.right 0 16384 y118.left.left.left.left = true := by decide +kernel
theorem x150LLRL_head : rootCheck sector150.left 32768 16384 x150.left.left.right.left = true := by decide +kernel
theorem y102L_head : rootCheck sector102.right 0 131072 y102.left = true := by decide +kernel
theorem y102LLLLR_head : rootCheck sector102.right 8192 8192 y102.left.left.left.left.right = true := by decide +kernel
theorem x134LLLR_head : rootCheck sector134.left 16384 16384 x134.left.left.left.right = true := by decide +kernel
theorem y86_head : rootCheck sector86.right 0 262144 y86 = true := by decide +kernel
theorem x118LR_head : rootCheck sector118.left 65536 65536 x118.left.right = true := by decide +kernel
theorem tiles22B_ok : tiles22B.ok sector22 131072 0 131072 x22.right y22.left = true := by decide +kernel
theorem x102LRLL_head : rootCheck sector102.left 65536 16384 x102.left.right.left.left = true := by decide +kernel
theorem x102LLLRLR_head : rootCheck sector102.left 20480 4096 x102.left.left.left.right.left.right = true := by decide +kernel
theorem tiles102B_ok : tiles102B.ok sector102 131072 0 131072 x102.right y102.left = true := by decide +kernel
theorem x86LRL_head : rootCheck sector86.left 65536 32768 x86.left.right.left = true := by decide +kernel
theorem tiles102AABDC_ok : tiles102AABDC.ok sector102 57344 16384 8192 x102.left.left.right.right.right y102.left.left.left.right.left = true := by decide +kernel
theorem x54LL_head : rootCheck sector54.left 0 65536 x54.left.left = true := by decide +kernel
theorem tiles134AAAAB_ok : tiles134AAAAB.ok sector134 8192 0 8192 x134.left.left.left.left.right y134.left.left.left.left.left = true := by decide +kernel
theorem tiles166C_ok : tiles166C.ok sector166 131072 131072 131072 x166.right y166.right = true := by decide +kernel
theorem tiles118AC_ok : tiles118AC.ok sector118 65536 65536 65536 x118.left.right y118.left.right = true := by decide +kernel
theorem tiles86ABB_ok : tiles86ABB.ok sector86 65536 32768 32768 x86.left.right.left y86.left.left.right = true := by decide +kernel
theorem tiles70AABD_ok : tiles70AABD.ok sector70 49152 16384 16384 x70.left.left.right.right y70.left.left.left.right = true := by decide +kernel
theorem tiles150ABC_ok : tiles150ABC.ok sector150 98304 0 32768 x150.left.right.right y150.left.left.left = true := by decide +kernel
theorem tiles134AACBB_ok : tiles134AACBB.ok sector134 49152 40960 8192 x134.left.left.right.right.left y134.left.left.right.left.right = true := by decide +kernel
theorem tiles118ABBAB_ok : tiles118ABBAB.ok sector118 65536 40960 8192 x118.left.right.left.left.left y118.left.left.right.left.right = true := by decide +kernel
theorem tiles102ABC_ok : tiles102ABC.ok sector102 98304 0 32768 x102.left.right.right y102.left.left.left = true := by decide +kernel
theorem tiles102AABC_ok : tiles102AABC.ok sector102 49152 0 16384 x102.left.left.right.right y102.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
