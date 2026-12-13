import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLLLRL_ok : y166.left.left.left.left.left.left.right.left.ok sub120Knots samples sector166.right 2048 1024 = true := by decide +kernel
theorem x166LLLLLLLR_ok : x166.left.left.left.left.left.left.left.right.ok sub120Knots samples sector166.left 1024 1024 = true := by decide +kernel
theorem x166LLLLLLLL_ok : x166.left.left.left.left.left.left.left.left.ok sub120Knots samples sector166.left 0 1024 = true := by decide +kernel
theorem x134LRLR_ok : x134.left.right.left.right.ok sub120Knots samples sector134.left 81920 16384 = true := by decide +kernel
theorem y166LLLRRR_ok : y166.left.left.left.right.right.right.ok sub120Knots samples sector166.right 28672 4096 = true := by decide +kernel
theorem x102LRRL_ok : x102.left.right.right.left.ok sub120Knots samples sector102.left 98304 16384 = true := by decide +kernel
theorem x150LLRLL_ok : x150.left.left.right.left.left.ok sub120Knots samples sector150.left 32768 8192 = true := by decide +kernel
theorem y102LLLRL_ok : y102.left.left.left.right.left.ok sub120Knots samples sector102.right 16384 8192 = true := by decide +kernel
theorem x134LLRLR_ok : x134.left.left.right.left.right.ok sub120Knots samples sector134.left 40960 8192 = true := by decide +kernel
theorem x70LRRL_ok : x70.left.right.right.left.ok sub120Knots samples sector70.left 98304 16384 = true := by decide +kernel
theorem y102LLLLRLR_ok : y102.left.left.left.left.right.left.right.ok sub120Knots samples sector102.right 10240 2048 = true := by decide +kernel
theorem tiles166AAACAA_ok : tiles166AAACAA.ok sector166 16384 16384 4096 x166.left.left.left.right.left.left y166.left.left.left.right.left.left = true := by decide +kernel
theorem x70LRRR_ok : x70.left.right.right.right.ok sub120Knots samples sector70.left 114688 16384 = true := by decide +kernel
theorem sector38_ok : sector38.ok ends = true := by decide +kernel
theorem x102LLLRRR_ok : x102.left.left.left.right.right.right.ok sub120Knots samples sector102.left 28672 4096 = true := by decide +kernel
theorem x134LLLLL_ok : x134.left.left.left.left.left.ok sub120Knots samples sector134.left 0 8192 = true := by decide +kernel
theorem x38R_ok : x38.right.ok sub120Knots samples sector38.left 131072 131072 = true := by decide +kernel
theorem x54LLRL_ok : x54.left.left.right.left.ok sub120Knots samples sector54.left 32768 16384 = true := by decide +kernel
theorem tiles166AAAAACA_ok : tiles166AAAAACA.ok sector166 4096 4096 2048 x166.left.left.left.left.left.right.left y166.left.left.left.left.left.right.left = true := by decide +kernel
theorem x166R_ok : x166.right.ok sub120Knots samples sector166.left 131072 131072 = true := by decide +kernel
theorem tiles134AABBA_ok : tiles134AABBA.ok sector134 32768 16384 8192 x134.left.left.right.left.left y134.left.left.left.right.left = true := by decide +kernel
theorem tiles118AAABD_ok : tiles118AAABD.ok sector118 24576 8192 8192 x118.left.left.left.right.right y118.left.left.left.left.right = true := by decide +kernel
theorem tiles70ABA_ok : tiles70ABA.ok sector70 65536 0 32768 x70.left.right.left y70.left.left.left = true := by decide +kernel
theorem tiles70ABCB_ok : tiles70ABCB.ok sector70 98304 16384 16384 x70.left.right.right.left y70.left.left.left.right = true := by decide +kernel
theorem tiles134ABBB_ok : tiles134ABBB.ok sector134 65536 49152 16384 x134.left.right.left.left y134.left.left.right.right = true := by decide +kernel
theorem y166_head : rootCheck sector166.right 0 262144 y166 = true := by decide +kernel
theorem y166LRL_head : rootCheck sector166.right 65536 32768 y166.left.right.left = true := by decide +kernel
theorem y166LLLL_head : rootCheck sector166.right 0 16384 y166.left.left.left.left = true := by decide +kernel
theorem y150L_head : rootCheck sector150.right 0 131072 y150.left = true := by decide +kernel
theorem y134L_head : rootCheck sector134.right 0 131072 y134.left = true := by decide +kernel
theorem x166LRL_head : rootCheck sector166.left 65536 32768 x166.left.right.left = true := by decide +kernel
theorem x166LLLRLL_head : rootCheck sector166.left 16384 4096 x166.left.left.left.right.left.left = true := by decide +kernel
theorem tiles150AC_ok : tiles150AC.ok sector150 65536 65536 65536 x150.left.right y150.left.right = true := by decide +kernel
theorem x150LRLL_head : rootCheck sector150.left 65536 16384 x150.left.right.left.left = true := by decide +kernel
theorem x150LLLLRRL_head : rootCheck sector150.left 12288 2048 x150.left.left.left.left.right.right.left = true := by decide +kernel
theorem x134LRL_head : rootCheck sector134.left 65536 32768 x134.left.right.left = true := by decide +kernel
theorem x134LLLLRR_head : rootCheck sector134.left 12288 4096 x134.left.left.left.left.right.right = true := by decide +kernel
theorem x22LL_ok : x22.left.left.ok sub120Knots samples sector22.left 0 65536 = true := by decide +kernel
theorem x118LLR_head : rootCheck sector118.left 32768 32768 x118.left.left.right = true := by decide +kernel
theorem y70L_head : rootCheck sector70.right 0 131072 y70.left = true := by decide +kernel
theorem tiles102ABDAD_ok : tiles102ABDAD.ok sector102 106496 40960 8192 x102.left.right.right.left.right y102.left.left.right.left.right = true := by decide +kernel
theorem y54LLL_head : rootCheck sector54.right 0 32768 y54.left.left.left = true := by decide +kernel
theorem x86L_head : rootCheck sector86.left 0 131072 x86.left = true := by decide +kernel
theorem x86LRR_head : rootCheck sector86.left 98304 32768 x86.left.right.right = true := by decide +kernel
theorem tiles150AAAACC_ok : tiles150AAAACC.ok sector150 12288 12288 4096 x150.left.left.left.left.right.right y150.left.left.left.left.right.right = true := by decide +kernel
theorem x54LRR_head : rootCheck sector54.left 98304 32768 x54.left.right.right = true := by decide +kernel
theorem tiles166ACC_ok : tiles166ACC.ok sector166 98304 98304 32768 x166.left.right.right y166.left.right.right = true := by decide +kernel
theorem tiles134AABD_ok : tiles134AABD.ok sector134 49152 16384 16384 x134.left.left.right.right y134.left.left.left.right = true := by decide +kernel
theorem tiles166B_ok : tiles166B.ok sector166 131072 0 131072 x166.right y166.left = true := by decide +kernel
theorem tiles86ABDB_ok : tiles86ABDB.ok sector86 98304 49152 16384 x86.left.right.right.left y86.left.left.right.right = true := by decide +kernel
theorem tiles70ABB_ok : tiles70ABB.ok sector70 65536 32768 32768 x70.left.right.left y70.left.left.right = true := by decide +kernel
theorem tiles22C_ok : tiles22C.ok sector22 131072 131072 131072 x22.right y22.right = true := by decide +kernel
theorem tiles134ABA_ok : tiles134ABA.ok sector134 65536 0 32768 x134.left.right.left y134.left.left.left = true := by decide +kernel
theorem tiles118ABBCA_ok : tiles118ABBCA.ok sector118 81920 32768 8192 x118.left.right.left.right.left y118.left.left.right.left.left = true := by decide +kernel
theorem tiles102ABDB_ok : tiles102ABDB.ok sector102 98304 49152 16384 x102.left.right.right.left y102.left.left.right.right = true := by decide +kernel
theorem tiles102AAC_ok : tiles102AAC.ok sector102 32768 32768 32768 x102.left.left.right y102.left.left.right = true := by decide +kernel
theorem y102R_ok : y102.right.ok sub120Knots samples sector102.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
