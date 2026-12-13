import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLLLRR_ok : y166.left.left.left.left.left.left.right.right.ok sub120Knots samples sector166.right 3072 1024 = true := by decide +kernel
theorem x166LLLLLLRL_ok : x166.left.left.left.left.left.left.right.left.ok sub120Knots samples sector166.left 2048 1024 = true := by decide +kernel
theorem x166LLLLRLR_ok : x166.left.left.left.left.right.left.right.ok sub120Knots samples sector166.left 10240 2048 = true := by decide +kernel
theorem x166LLRRL_ok : x166.left.left.right.right.left.ok sub120Knots samples sector166.left 49152 8192 = true := by decide +kernel
theorem y102LLLLRLL_ok : y102.left.left.left.left.right.left.left.ok sub120Knots samples sector102.right 8192 2048 = true := by decide +kernel
theorem y150LR_ok : y150.left.right.ok sub120Knots samples sector150.right 65536 65536 = true := by decide +kernel
theorem y134LLLRL_ok : y134.left.left.left.right.left.ok sub120Knots samples sector134.right 16384 8192 = true := by decide +kernel
theorem x86LLLR_ok : x86.left.left.left.right.ok sub120Knots samples sector86.left 16384 16384 = true := by decide +kernel
theorem y118LLRR_ok : y118.left.left.right.right.ok sub120Knots samples sector118.right 49152 16384 = true := by decide +kernel
theorem x118LRLLR_ok : x118.left.right.left.left.right.ok sub120Knots samples sector118.left 73728 8192 = true := by decide +kernel
theorem x102LLRLR_ok : x102.left.left.right.left.right.ok sub120Knots samples sector102.left 40960 8192 = true := by decide +kernel
theorem x86LRRR_ok : x86.left.right.right.right.ok sub120Knots samples sector86.left 114688 16384 = true := by decide +kernel
theorem y134LLLLRR_ok : y134.left.left.left.left.right.right.ok sub120Knots samples sector134.right 12288 4096 = true := by decide +kernel
theorem sector70_ok : sector70.ok ends = true := by decide +kernel
theorem sector134_ok : sector134.ok ends = true := by decide +kernel
theorem x54LRRL_ok : x54.left.right.right.left.ok sub120Knots samples sector54.left 98304 16384 = true := by decide +kernel
theorem tiles166AAAAAAA_ok : tiles166AAAAAAA.ok sector166 0 0 2048 x166.left.left.left.left.left.left.left y166.left.left.left.left.left.left.left = true := by decide +kernel
theorem tiles134AAAAC_ok : tiles134AAAAC.ok sector134 8192 8192 8192 x134.left.left.left.left.right y134.left.left.left.left.right = true := by decide +kernel
theorem x102LLLRLRL_ok : x102.left.left.left.right.left.right.left.ok sub120Knots samples sector102.left 20480 2048 = true := by decide +kernel
theorem x22R_ok : x22.right.ok sub120Knots samples sector22.left 131072 131072 = true := by decide +kernel
theorem tiles166AACCC_ok : tiles166AACCC.ok sector166 57344 57344 8192 x166.left.left.right.right.right y166.left.left.right.right.right = true := by decide +kernel
theorem tiles134ABBD_ok : tiles134ABBD.ok sector134 81920 49152 16384 x134.left.right.left.right y134.left.left.right.right = true := by decide +kernel
theorem tiles102ABBCA_ok : tiles102ABBCA.ok sector102 81920 32768 8192 x102.left.right.left.right.left y102.left.left.right.left.left = true := by decide +kernel
theorem tiles134AACBA_ok : tiles134AACBA.ok sector134 49152 32768 8192 x134.left.left.right.right.left y134.left.left.right.left.left = true := by decide +kernel
theorem tiles150AACBD_ok : tiles150AACBD.ok sector150 57344 40960 8192 x150.left.left.right.right.right y150.left.left.right.left.right = true := by decide +kernel
theorem tiles166AAACAB_ok : tiles166AAACAB.ok sector166 20480 16384 4096 x166.left.left.left.right.left.right y166.left.left.left.right.left.left = true := by decide +kernel
theorem y166LLRL_head : rootCheck sector166.right 32768 16384 y166.left.left.right.left = true := by decide +kernel
theorem y166LLLLL_head : rootCheck sector166.right 0 8192 y166.left.left.left.left.left = true := by decide +kernel
theorem y150LLRL_head : rootCheck sector150.right 32768 16384 y150.left.left.right.left = true := by decide +kernel
theorem y134LLL_head : rootCheck sector134.right 0 32768 y134.left.left.left = true := by decide +kernel
theorem x166LLRR_head : rootCheck sector166.left 49152 16384 x166.left.left.right.right = true := by decide +kernel
theorem x166LLLLRL_head : rootCheck sector166.left 8192 4096 x166.left.left.left.left.right.left = true := by decide +kernel
theorem y118LLR_head : rootCheck sector118.right 32768 32768 y118.left.left.right = true := by decide +kernel
theorem x150LRL_head : rootCheck sector150.left 65536 32768 x150.left.right.left = true := by decide +kernel
theorem x150LLLLRRR_head : rootCheck sector150.left 14336 2048 x150.left.left.left.left.right.right.right = true := by decide +kernel
theorem x134LR_head : rootCheck sector134.left 65536 65536 x134.left.right = true := by decide +kernel
theorem x134LLLLR_head : rootCheck sector134.left 8192 8192 x134.left.left.left.left.right = true := by decide +kernel
theorem y86LLLL_head : rootCheck sector86.right 0 16384 y86.left.left.left.left = true := by decide +kernel
theorem x118LL_head : rootCheck sector118.left 0 65536 x118.left.left = true := by decide +kernel
theorem y70_head : rootCheck sector70.right 0 262144 y70 = true := by decide +kernel
theorem tiles166AAAACAB_ok : tiles166AAAACAB.ok sector166 10240 8192 2048 x166.left.left.left.left.right.left.right y166.left.left.left.left.right.left.left = true := by decide +kernel
theorem y54LL_head : rootCheck sector54.right 0 65536 y54.left.left = true := by decide +kernel
theorem x86_head : rootCheck sector86.left 0 262144 x86 = true := by decide +kernel
theorem x86LR_head : rootCheck sector86.left 65536 65536 x86.left.right = true := by decide +kernel
theorem tiles166AACB_ok : tiles166AACB.ok sector166 49152 32768 16384 x166.left.left.right.right y166.left.left.right.left = true := by decide +kernel
theorem x54LR_head : rootCheck sector54.left 65536 65536 x54.left.right = true := by decide +kernel
theorem tiles118AAABBD_ok : tiles118AAABBD.ok sector118 20480 12288 4096 x118.left.left.left.right.left.right y118.left.left.left.left.right.right = true := by decide +kernel
theorem tiles102ABBA_ok : tiles102ABBA.ok sector102 65536 32768 16384 x102.left.right.left.left y102.left.left.right.left = true := by decide +kernel
theorem tiles150ABBD_ok : tiles150ABBD.ok sector150 81920 49152 16384 x150.left.right.left.right y150.left.left.right.right = true := by decide +kernel
theorem tiles70ABCA_ok : tiles70ABCA.ok sector70 98304 0 16384 x70.left.right.right.left y70.left.left.left.left = true := by decide +kernel
theorem tiles38ABB_ok : tiles38ABB.ok sector38 65536 32768 32768 x38.left.right.left y38.left.left.right = true := by decide +kernel
theorem tiles134ABBC_ok : tiles134ABBC.ok sector134 81920 32768 16384 x134.left.right.left.right y134.left.left.right.left = true := by decide +kernel
theorem tiles118ABBCC_ok : tiles118ABBCC.ok sector118 90112 32768 8192 x118.left.right.left.right.right y118.left.left.right.left.left = true := by decide +kernel
theorem tiles102AC_ok : tiles102AC.ok sector102 65536 65536 65536 x102.left.right y102.left.right = true := by decide +kernel
theorem tiles102ABAA_ok : tiles102ABAA.ok sector102 65536 0 16384 x102.left.right.left.left y102.left.left.left.left = true := by decide +kernel
theorem y118R_ok : y118.right.ok sub120Knots samples sector118.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
