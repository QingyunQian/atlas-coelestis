import Conjectures.PerdewSunFx.Core.CertChecks0
import Conjectures.PerdewSunFx.Core.CertChecks1
import Conjectures.PerdewSunFx.Core.CertChecks2
import Conjectures.PerdewSunFx.Core.CertChecks3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace PerdewSunReflect
theorem checkedPrimitivesLLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLLLL
  · exact checkedPrimitivesLLLLR
theorem checkedPrimitivesLLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLLRL
  · exact checkedPrimitivesLLLRR
theorem checkedPrimitivesLLL : (primOK cfg polys (Map.left (Map.left (Map.left prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLLL
  · exact checkedPrimitivesLLLR
theorem checkedPrimitivesLLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLRLL
  · exact checkedPrimitivesLLRLR
theorem checkedPrimitivesLLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLRRL
  · exact checkedPrimitivesLLRRR
theorem checkedPrimitivesLLR : (primOK cfg polys (Map.right (Map.left (Map.left prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLRL
  · exact checkedPrimitivesLLRR
theorem checkedPrimitivesLL : (primOK cfg polys (Map.left (Map.left prims))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLLL
  · exact checkedPrimitivesLLR
theorem checkedPrimitivesLRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRLLL
  · exact checkedPrimitivesLRLLR
theorem checkedPrimitivesLRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRLRL
  · exact checkedPrimitivesLRLRR
theorem checkedPrimitivesLRL : (primOK cfg polys (Map.left (Map.right (Map.left prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRLL
  · exact checkedPrimitivesLRLR
theorem checkedPrimitivesLRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRRLL
  · exact checkedPrimitivesLRRLR
theorem checkedPrimitivesLRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.left prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRRRL
  · exact checkedPrimitivesLRRRR
theorem checkedPrimitivesLRR : (primOK cfg polys (Map.right (Map.right (Map.left prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRRL
  · exact checkedPrimitivesLRRR
theorem checkedPrimitivesLR : (primOK cfg polys (Map.right (Map.left prims))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLRL
  · exact checkedPrimitivesLRR
theorem checkedPrimitivesL : (primOK cfg polys (Map.left prims)) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesLL
  · exact checkedPrimitivesLR
theorem checkedPrimitivesRLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLLLL
  · exact checkedPrimitivesRLLLR
theorem checkedPrimitivesRLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLLRL
  · exact checkedPrimitivesRLLRR
theorem checkedPrimitivesRLL : (primOK cfg polys (Map.left (Map.left (Map.right prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLLL
  · exact checkedPrimitivesRLLR
theorem checkedPrimitivesRLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLRLL
  · exact checkedPrimitivesRLRLR
theorem checkedPrimitivesRLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLRRL
  · exact checkedPrimitivesRLRRR
theorem checkedPrimitivesRLR : (primOK cfg polys (Map.right (Map.left (Map.right prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLRL
  · exact checkedPrimitivesRLRR
theorem checkedPrimitivesRL : (primOK cfg polys (Map.left (Map.right prims))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRLL
  · exact checkedPrimitivesRLR
theorem checkedPrimitivesRRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRLLL
  · exact checkedPrimitivesRRLLR
theorem checkedPrimitivesRRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRLRL
  · exact checkedPrimitivesRRLRR
theorem checkedPrimitivesRRL : (primOK cfg polys (Map.left (Map.right (Map.right prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRLL
  · exact checkedPrimitivesRRLR
theorem checkedPrimitivesRRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRRLL
  · exact checkedPrimitivesRRRLR
theorem checkedPrimitivesRRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.right prims))))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRRRL
  · exact checkedPrimitivesRRRRR
theorem checkedPrimitivesRRR : (primOK cfg polys (Map.right (Map.right (Map.right prims)))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRRL
  · exact checkedPrimitivesRRRR
theorem checkedPrimitivesRR : (primOK cfg polys (Map.right (Map.right prims))) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRRL
  · exact checkedPrimitivesRRR
theorem checkedPrimitivesR : (primOK cfg polys (Map.right prims)) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesRL
  · exact checkedPrimitivesRR
theorem checkedPrimitives : (primOK cfg polys prims) = true := by
  apply primJoin
  · decide +kernel
  · exact checkedPrimitivesL
  · exact checkedPrimitivesR
theorem axis_128_128 : (axisOK cfg kmap ss prims 128 128 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_128_64
  · exact axis_192_64
theorem axis_0_256 : (axisOK cfg kmap ss prims 0 256 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_128
  · exact axis_128_128
theorem axis_256_256 : (axisOK cfg kmap ss prims 256 256 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_256_128
  · exact axis_384_128
theorem axis_0_512 : (axisOK cfg kmap ss prims 0 512 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_256
  · exact axis_256_256
theorem axis_512_256 : (axisOK cfg kmap ss prims 512 256 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_512_128
  · exact axis_640_128
theorem axis_768_256 : (axisOK cfg kmap ss prims 768 256 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_768_128
  · exact axis_896_128
theorem axis_512_512 : (axisOK cfg kmap ss prims 512 512 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_512_256
  · exact axis_768_256
theorem axis_0_1024 : (axisOK cfg kmap ss prims 0 1024 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_512
  · exact axis_512_512
theorem axis_1024_256 : (axisOK cfg kmap ss prims 1024 256 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1024_128
  · exact axis_1152_128
theorem axis_1280_256 : (axisOK cfg kmap ss prims 1280 256 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1280_128
  · exact axis_1408_128
theorem axis_1024_512 : (axisOK cfg kmap ss prims 1024 512 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1024_256
  · exact axis_1280_256
theorem axis_1536_256 : (axisOK cfg kmap ss prims 1536 256 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1536_128
  · exact axis_1664_128
theorem axis_1792_256 : (axisOK cfg kmap ss prims 1792 256 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1792_128
  · exact axis_1920_128
theorem axis_1536_512 : (axisOK cfg kmap ss prims 1536 512 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1536_256
  · exact axis_1792_256
theorem axis_1024_1024 : (axisOK cfg kmap ss prims 1024 1024 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_1024_512
  · exact axis_1536_512
theorem axis_0_2048 : (axisOK cfg kmap ss prims 0 2048 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_1024
  · exact axis_1024_1024
theorem axis_2048_256 : (axisOK cfg kmap ss prims 2048 256 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2048_128
  · exact axis_2176_128
theorem axis_2304_256 : (axisOK cfg kmap ss prims 2304 256 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2304_128
  · exact axis_2432_128
theorem axis_2048_512 : (axisOK cfg kmap ss prims 2048 512 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2048_256
  · exact axis_2304_256
theorem axis_2560_256 : (axisOK cfg kmap ss prims 2560 256 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2560_128
  · exact axis_2688_128
theorem axis_2816_256 : (axisOK cfg kmap ss prims 2816 256 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2816_128
  · exact axis_2944_128
theorem axis_2560_512 : (axisOK cfg kmap ss prims 2560 512 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2560_256
  · exact axis_2816_256
theorem axis_2048_1024 : (axisOK cfg kmap ss prims 2048 1024 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2048_512
  · exact axis_2560_512
theorem axis_3072_512 : (axisOK cfg kmap ss prims 3072 512 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_3072_256
  · exact axis_3328_256
theorem axis_3584_512 : (axisOK cfg kmap ss prims 3584 512 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_3584_256
  · exact axis_3840_256
theorem axis_3072_1024 : (axisOK cfg kmap ss prims 3072 1024 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_3072_512
  · exact axis_3584_512
theorem axis_2048_2048 : (axisOK cfg kmap ss prims 2048 2048 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_2048_1024
  · exact axis_3072_1024
theorem axis_0_4096 : (axisOK cfg kmap ss prims 0 4096 (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_2048
  · exact axis_2048_2048
theorem axis_4096_1024 : (axisOK cfg kmap ss prims 4096 1024 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_4096_512
  · exact axis_4608_512
theorem axis_4096_2048 : (axisOK cfg kmap ss prims 4096 2048 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_4096_1024
  · exact axis_5120_1024
theorem axis_6144_2048 : (axisOK cfg kmap ss prims 6144 2048 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_6144_1024
  · exact axis_7168_1024
theorem axis_4096_4096 : (axisOK cfg kmap ss prims 4096 4096 (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_4096_2048
  · exact axis_6144_2048
theorem axis_0_8192 : (axisOK cfg kmap ss prims 0 8192 (Axis.left (Axis.left (Axis.left axisData)))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_4096
  · exact axis_4096_4096
theorem axis_8192_2048 : (axisOK cfg kmap ss prims 8192 2048 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_8192_1024
  · exact axis_9216_1024
theorem axis_10240_1024 : (axisOK cfg kmap ss prims 10240 1024 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_10240_512
  · exact axis_10752_512
theorem axis_10240_2048 : (axisOK cfg kmap ss prims 10240 2048 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_10240_1024
  · exact axis_11264_1024
theorem axis_8192_4096 : (axisOK cfg kmap ss prims 8192 4096 (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_8192_2048
  · exact axis_10240_2048
theorem axis_12288_2048 : (axisOK cfg kmap ss prims 12288 2048 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_12288_1024
  · exact axis_13312_1024
theorem axis_12288_4096 : (axisOK cfg kmap ss prims 12288 4096 (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_12288_2048
  · exact axis_14336_2048
theorem axis_8192_8192 : (axisOK cfg kmap ss prims 8192 8192 (Axis.right (Axis.left (Axis.left axisData)))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_8192_4096
  · exact axis_12288_4096
theorem axis_0_16384 : (axisOK cfg kmap ss prims 0 16384 (Axis.left (Axis.left axisData))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_8192
  · exact axis_8192_8192
theorem axis_18432_2048 : (axisOK cfg kmap ss prims 18432 2048 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_18432_1024
  · exact axis_19456_1024
theorem axis_16384_4096 : (axisOK cfg kmap ss prims 16384 4096 (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_16384_2048
  · exact axis_18432_2048
theorem axis_21504_1024 : (axisOK cfg kmap ss prims 21504 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_21504_512
  · exact axis_22016_512
theorem axis_20480_2048 : (axisOK cfg kmap ss prims 20480 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_20480_1024
  · exact axis_21504_1024
theorem axis_20480_4096 : (axisOK cfg kmap ss prims 20480 4096 (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_20480_2048
  · exact axis_22528_2048
theorem axis_16384_8192 : (axisOK cfg kmap ss prims 16384 8192 (Axis.left (Axis.right (Axis.left axisData)))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_16384_4096
  · exact axis_20480_4096
theorem axis_24576_8192 : (axisOK cfg kmap ss prims 24576 8192 (Axis.right (Axis.right (Axis.left axisData)))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_24576_4096
  · exact axis_28672_4096
theorem axis_16384_16384 : (axisOK cfg kmap ss prims 16384 16384 (Axis.right (Axis.left axisData))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_16384_8192
  · exact axis_24576_8192
theorem axis_0_32768 : (axisOK cfg kmap ss prims 0 32768 (Axis.left axisData)) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_16384
  · exact axis_16384_16384
theorem axis_32768_16384 : (axisOK cfg kmap ss prims 32768 16384 (Axis.left (Axis.right axisData))) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_32768_8192
  · exact axis_40960_8192
theorem axis_32768_32768 : (axisOK cfg kmap ss prims 32768 32768 (Axis.right axisData)) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_32768_16384
  · exact axis_49152_16384
theorem axis_0_65536 : (axisOK cfg kmap ss prims 0 65536 axisData) = true := by
  apply axisJoin
  · decide +kernel
  · exact axis_0_32768
  · exact axis_32768_32768
theorem quad_0_0_256 : (quadOK cfg ss tailV 0 0 256 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_0_0_256) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_128
  · exact quad_128_0_128
  · exact quad_128_128_128
theorem quad_0_0_512 : (quadOK cfg ss tailV 0 0 512 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_0_0_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_256
  · exact quad_256_0_256
  · exact quad_256_256_256
theorem quad_512_512_512 : (quadOK cfg ss tailV 512 512 512 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_512_512_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_512_512_256
  · exact quad_768_512_256
  · exact quad_768_768_256
theorem quad_0_0_1024 : (quadOK cfg ss tailV 0 0 1024 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_0_0_1024) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_512
  · exact quad_512_0_512
  · exact quad_512_512_512
theorem quad_1024_1024_512 : (quadOK cfg ss tailV 1024 1024 512 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_1024_1024_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_1024_1024_256
  · exact quad_1280_1024_256
  · exact quad_1280_1280_256
theorem quad_1536_1536_512 : (quadOK cfg ss tailV 1536 1536 512 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_1536_1536_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_1536_1536_256
  · exact quad_1792_1536_256
  · exact quad_1792_1792_256
theorem quad_1024_1024_1024 : (quadOK cfg ss tailV 1024 1024 1024 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_1024_1024_1024) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_1024_1024_512
  · exact quad_1536_1024_512
  · exact quad_1536_1536_512
theorem quad_0_0_2048 : (quadOK cfg ss tailV 0 0 2048 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) dquad_0_0_2048) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_1024
  · exact quad_1024_0_1024
  · exact quad_1024_1024_1024
theorem quad_2048_2048_512 : (quadOK cfg ss tailV 2048 2048 512 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_2048_2048_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_2048_2048_256
  · exact quad_2304_2048_256
  · exact quad_2304_2304_256
theorem quad_2560_2560_512 : (quadOK cfg ss tailV 2560 2560 512 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_2560_2560_512) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_2560_2560_256
  · exact quad_2816_2560_256
  · exact quad_2816_2816_256
theorem quad_2048_2048_1024 : (quadOK cfg ss tailV 2048 2048 1024 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_2048_2048_1024) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_2048_2048_512
  · exact quad_2560_2048_512
  · exact quad_2560_2560_512
theorem quad_3072_3072_1024 : (quadOK cfg ss tailV 3072 3072 1024 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_3072_3072_1024) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_3072_3072_512
  · exact quad_3584_3072_512
  · exact quad_3584_3584_512
theorem quad_2048_2048_2048 : (quadOK cfg ss tailV 2048 2048 2048 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) dquad_2048_2048_2048) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_2048_2048_1024
  · exact quad_3072_2048_1024
  · exact quad_3072_3072_1024
theorem quad_0_0_4096 : (quadOK cfg ss tailV 0 0 4096 (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_0_0_4096) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_2048
  · exact quad_2048_0_2048
  · exact quad_2048_2048_2048
theorem quad_4096_4096_2048 : (quadOK cfg ss tailV 4096 4096 2048 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_4096_4096_2048) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_4096_4096_1024
  · exact quad_5120_4096_1024
  · exact quad_5120_5120_1024
theorem quad_6144_6144_2048 : (quadOK cfg ss tailV 6144 6144 2048 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_6144_6144_2048) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_6144_6144_1024
  · exact quad_7168_6144_1024
  · exact quad_7168_7168_1024
theorem quad_4096_4096_4096 : (quadOK cfg ss tailV 4096 4096 4096 (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_4096_4096_4096) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_4096_4096_2048
  · exact quad_6144_4096_2048
  · exact quad_6144_6144_2048
theorem quad_0_0_8192 : (quadOK cfg ss tailV 0 0 8192 (Axis.left (Axis.left (Axis.left axisData))) (Axis.left (Axis.left (Axis.left axisData))) dquad_0_0_8192) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_4096
  · exact quad_4096_0_4096
  · exact quad_4096_4096_4096
theorem quad_8192_6144_2048 : (quadOK cfg ss tailV 8192 6144 2048 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_8192_6144_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_8192_6144_1024
  · exact quad_8192_7168_1024
  · exact quad_9216_6144_1024
  · exact quad_9216_7168_1024
theorem quad_8192_4096_4096 : (quadOK cfg ss tailV 8192 4096 4096 (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_8192_4096_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_8192_4096_2048
  · exact quad_8192_6144_2048
  · exact quad_10240_4096_2048
  · exact quad_10240_6144_2048
theorem quad_12288_6144_2048 : (quadOK cfg ss tailV 12288 6144 2048 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_12288_6144_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_12288_6144_1024
  · exact quad_12288_7168_1024
  · exact quad_13312_6144_1024
  · exact quad_13312_7168_1024
theorem quad_12288_4096_4096 : (quadOK cfg ss tailV 12288 4096 4096 (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_12288_4096_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_12288_4096_2048
  · exact quad_12288_6144_2048
  · exact quad_14336_4096_2048
  · exact quad_14336_6144_2048
theorem quad_8192_0_8192 : (quadOK cfg ss tailV 8192 0 8192 (Axis.right (Axis.left (Axis.left axisData))) (Axis.left (Axis.left (Axis.left axisData))) dquad_8192_0_8192) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_8192_0_4096
  · exact quad_8192_4096_4096
  · exact quad_12288_0_4096
  · exact quad_12288_4096_4096
theorem quad_8192_8192_4096 : (quadOK cfg ss tailV 8192 8192 4096 (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) dquad_8192_8192_4096) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_8192_8192_2048
  · exact quad_10240_8192_2048
  · exact quad_10240_10240_2048
theorem quad_14336_8192_2048 : (quadOK cfg ss tailV 14336 8192 2048 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_14336_8192_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_14336_8192_1024
  · exact quad_14336_9216_1024
  · exact quad_15360_8192_1024
  · exact quad_15360_9216_1024
theorem quad_12288_8192_4096 : (quadOK cfg ss tailV 12288 8192 4096 (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) dquad_12288_8192_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_12288_8192_2048
  · exact quad_12288_10240_2048
  · exact quad_14336_8192_2048
  · exact quad_14336_10240_2048
theorem quad_8192_8192_8192 : (quadOK cfg ss tailV 8192 8192 8192 (Axis.right (Axis.left (Axis.left axisData))) (Axis.right (Axis.left (Axis.left axisData))) dquad_8192_8192_8192) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_8192_8192_4096
  · exact quad_12288_8192_4096
  · exact quad_12288_12288_4096
theorem quad_0_0_16384 : (quadOK cfg ss tailV 0 0 16384 (Axis.left (Axis.left axisData)) (Axis.left (Axis.left axisData)) dquad_0_0_16384) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_8192
  · exact quad_8192_0_8192
  · exact quad_8192_8192_8192
theorem quad_20480_4096_4096 : (quadOK cfg ss tailV 20480 4096 4096 (Axis.right (Axis.left (Axis.right (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_20480_4096_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_20480_4096_2048
  · exact quad_20480_6144_2048
  · exact quad_22528_4096_2048
  · exact quad_22528_6144_2048
theorem quad_16384_0_8192 : (quadOK cfg ss tailV 16384 0 8192 (Axis.left (Axis.right (Axis.left axisData))) (Axis.left (Axis.left (Axis.left axisData))) dquad_16384_0_8192) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_0_4096
  · exact quad_16384_4096_4096
  · exact quad_20480_0_4096
  · exact quad_20480_4096_4096
theorem quad_16384_8192_2048 : (quadOK cfg ss tailV 16384 8192 2048 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_16384_8192_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_8192_1024
  · exact quad_16384_9216_1024
  · exact quad_17408_8192_1024
  · exact quad_17408_9216_1024
theorem quad_16384_8192_4096 : (quadOK cfg ss tailV 16384 8192 4096 (Axis.left (Axis.left (Axis.right (Axis.left axisData)))) (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) dquad_16384_8192_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_8192_2048
  · exact quad_16384_10240_2048
  · exact quad_18432_8192_2048
  · exact quad_18432_10240_2048
theorem quad_16384_12288_4096 : (quadOK cfg ss tailV 16384 12288 4096 (Axis.left (Axis.left (Axis.right (Axis.left axisData)))) (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) dquad_16384_12288_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_12288_2048
  · exact quad_16384_14336_2048
  · exact quad_18432_12288_2048
  · exact quad_18432_14336_2048
theorem quad_20480_10240_2048 : (quadOK cfg ss tailV 20480 10240 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_20480_10240_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_20480_10240_1024
  · exact quad_20480_11264_1024
  · exact quad_21504_10240_1024
  · exact quad_21504_11264_1024
theorem quad_22528_10240_2048 : (quadOK cfg ss tailV 22528 10240 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_22528_10240_2048) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_22528_10240_1024
  · exact quad_22528_11264_1024
  · exact quad_23552_10240_1024
  · exact quad_23552_11264_1024
theorem quad_20480_8192_4096 : (quadOK cfg ss tailV 20480 8192 4096 (Axis.right (Axis.left (Axis.right (Axis.left axisData)))) (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) dquad_20480_8192_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_20480_8192_2048
  · exact quad_20480_10240_2048
  · exact quad_22528_8192_2048
  · exact quad_22528_10240_2048
theorem quad_20480_12288_4096 : (quadOK cfg ss tailV 20480 12288 4096 (Axis.right (Axis.left (Axis.right (Axis.left axisData)))) (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) dquad_20480_12288_4096) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_20480_12288_2048
  · exact quad_20480_14336_2048
  · exact quad_22528_12288_2048
  · exact quad_22528_14336_2048
theorem quad_16384_8192_8192 : (quadOK cfg ss tailV 16384 8192 8192 (Axis.left (Axis.right (Axis.left axisData))) (Axis.right (Axis.left (Axis.left axisData))) dquad_16384_8192_8192) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_8192_4096
  · exact quad_16384_12288_4096
  · exact quad_20480_8192_4096
  · exact quad_20480_12288_4096
theorem quad_24576_0_8192 : (quadOK cfg ss tailV 24576 0 8192 (Axis.right (Axis.right (Axis.left axisData))) (Axis.left (Axis.left (Axis.left axisData))) dquad_24576_0_8192) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_24576_0_4096
  · exact quad_24576_4096_4096
  · exact quad_28672_0_4096
  · exact quad_28672_4096_4096
theorem quad_16384_0_16384 : (quadOK cfg ss tailV 16384 0 16384 (Axis.right (Axis.left axisData)) (Axis.left (Axis.left axisData)) dquad_16384_0_16384) = true := by
  apply fullJoin
  · decide +kernel
  · exact quad_16384_0_8192
  · exact quad_16384_8192_8192
  · exact quad_24576_0_8192
  · exact quad_24576_8192_8192
theorem quad_0_0_32768 : (quadOK cfg ss tailV 0 0 32768 (Axis.left axisData) (Axis.left axisData) dquad_0_0_32768) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_16384
  · exact quad_16384_0_16384
  · exact quad_16384_16384_16384
theorem quad_0_0_65536 : (quadOK cfg ss tailV 0 0 65536 axisData axisData dquad_0_0_65536) = true := by
  apply diagJoin
  · decide +kernel
  · exact quad_0_0_32768
  · exact quad_32768_0_32768
  · exact quad_32768_32768_32768
theorem checkedCertificate : (metaOK cfg ks ws tailV (q (5922489) 5000000) (q (1880273) 2000000) (q (12729339) 10000000)) = true ∧ (sectorOK ws ss) = true ∧ (kmap.ordered == ks) = true ∧ (blocksOK polys) = true ∧ (primOK cfg polys prims) = true ∧ (axisOK cfg kmap ss prims 0 65536 axisData) = true ∧ (quadOK cfg ss tailV 0 0 65536 axisData axisData dquad_0_0_65536) = true ∧ (dquad_0_0_65536.leaves == 1858) = true ∧ (q (momentNum ks*cfg.cutoff^2) (6*cfg.n^2*cfg.pDen) == (q (4207449771231) 214748364800000)) = true ∧ (27*(q 3141592654 1000000000)*(q (momentNum ks*cfg.cutoff^2) (6*cfg.n^2*cfg.pDen)) == (q (178444259460539416850499) 107374182400000000000000)) = true := And.intro checkedMeta (And.intro checkedSectors (And.intro checkedKnots (And.intro checkedPolynomials (And.intro checkedPrimitives (And.intro axis_0_65536 (And.intro quad_0_0_65536 (And.intro checkedLeafCount (And.intro checkedMoment checkedCube))))))))
#print axioms checkedCertificate
end PerdewSunReflect
