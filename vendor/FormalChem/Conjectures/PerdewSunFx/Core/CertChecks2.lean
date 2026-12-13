import Conjectures.PerdewSunFx.Core.CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace PerdewSunReflect
theorem checkedPrimitivesLLLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLLRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLRLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_128_64 : (axisOK cfg kmap ss prims 128 64 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))))) = true := by decide +kernel
theorem axis_1024_128 : (axisOK cfg kmap ss prims 1024 128 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2048_128 : (axisOK cfg kmap ss prims 2048 128 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_3072_256 : (axisOK cfg kmap ss prims 3072 256 (Axis.left (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by decide +kernel
theorem axis_7168_1024 : (axisOK cfg kmap ss prims 7168 1024 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_14336_2048 : (axisOK cfg kmap ss prims 14336 2048 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) = true := by decide +kernel
theorem axis_24576_4096 : (axisOK cfg kmap ss prims 24576 4096 (Axis.left (Axis.right (Axis.right (Axis.left axisData))))) = true := by decide +kernel
theorem quad_256_0_256 : (quadOK cfg ss tailV 256 0 256 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_256_0_256) = true := by decide +kernel
theorem quad_1280_1024_256 : (quadOK cfg ss tailV 1280 1024 256 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1280_1024_256) = true := by decide +kernel
theorem quad_2304_2048_256 : (quadOK cfg ss tailV 2304 2048 256 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2304_2048_256) = true := by decide +kernel
theorem quad_3584_3072_512 : (quadOK cfg ss tailV 3584 3072 512 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_3584_3072_512) = true := by decide +kernel
theorem quad_7168_6144_1024 : (quadOK cfg ss tailV 7168 6144 1024 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_7168_6144_1024) = true := by decide +kernel
theorem quad_10240_4096_2048 : (quadOK cfg ss tailV 10240 4096 2048 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_10240_4096_2048) = true := by decide +kernel
theorem quad_14336_4096_2048 : (quadOK cfg ss tailV 14336 4096 2048 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_14336_4096_2048) = true := by decide +kernel
theorem quad_14336_9216_1024 : (quadOK cfg ss tailV 14336 9216 1024 (Axis.left (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_14336_9216_1024) = true := by decide +kernel
theorem quad_20480_4096_2048 : (quadOK cfg ss tailV 20480 4096 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_20480_4096_2048) = true := by decide +kernel
theorem quad_16384_10240_2048 : (quadOK cfg ss tailV 16384 10240 2048 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_16384_10240_2048) = true := by decide +kernel
theorem quad_20480_10240_1024 : (quadOK cfg ss tailV 20480 10240 1024 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_20480_10240_1024) = true := by decide +kernel
theorem quad_23552_11264_1024 : (quadOK cfg ss tailV 23552 11264 1024 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_23552_11264_1024) = true := by decide +kernel
theorem quad_28672_4096_4096 : (quadOK cfg ss tailV 28672 4096 4096 (Axis.right (Axis.right (Axis.right (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_28672_4096_4096) = true := by decide +kernel
theorem checkedKnots : (kmap.ordered == ks) = true := by decide +kernel
theorem checkedPrimitivesLRRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_384_128 : (axisOK cfg kmap ss prims 384 128 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1152_128 : (axisOK cfg kmap ss prims 1152 128 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2176_128 : (axisOK cfg kmap ss prims 2176 128 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_3328_256 : (axisOK cfg kmap ss prims 3328 256 (Axis.right (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by decide +kernel
theorem axis_8192_1024 : (axisOK cfg kmap ss prims 8192 1024 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_16384_2048 : (axisOK cfg kmap ss prims 16384 2048 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) = true := by decide +kernel
theorem axis_28672_4096 : (axisOK cfg kmap ss prims 28672 4096 (Axis.right (Axis.right (Axis.right (Axis.left axisData))))) = true := by decide +kernel
theorem quad_256_256_256 : (quadOK cfg ss tailV 256 256 256 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_256_256_256) = true := by decide +kernel
theorem quad_1280_1280_256 : (quadOK cfg ss tailV 1280 1280 256 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1280_1280_256) = true := by decide +kernel
theorem quad_2304_2304_256 : (quadOK cfg ss tailV 2304 2304 256 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2304_2304_256) = true := by decide +kernel
theorem quad_3584_3584_512 : (quadOK cfg ss tailV 3584 3584 512 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_3584_3584_512) = true := by decide +kernel
theorem quad_7168_7168_1024 : (quadOK cfg ss tailV 7168 7168 1024 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_7168_7168_1024) = true := by decide +kernel
theorem quad_10240_6144_2048 : (quadOK cfg ss tailV 10240 6144 2048 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_10240_6144_2048) = true := by decide +kernel
theorem quad_14336_6144_2048 : (quadOK cfg ss tailV 14336 6144 2048 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_14336_6144_2048) = true := by decide +kernel
theorem quad_15360_8192_1024 : (quadOK cfg ss tailV 15360 8192 1024 (Axis.right (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_15360_8192_1024) = true := by decide +kernel
theorem quad_20480_6144_2048 : (quadOK cfg ss tailV 20480 6144 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_20480_6144_2048) = true := by decide +kernel
theorem quad_18432_8192_2048 : (quadOK cfg ss tailV 18432 8192 2048 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_18432_8192_2048) = true := by decide +kernel
theorem quad_20480_11264_1024 : (quadOK cfg ss tailV 20480 11264 1024 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_20480_11264_1024) = true := by decide +kernel
theorem quad_20480_12288_2048 : (quadOK cfg ss tailV 20480 12288 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_20480_12288_2048) = true := by decide +kernel
theorem quad_24576_8192_8192 : (quadOK cfg ss tailV 24576 8192 8192 (Axis.right (Axis.right (Axis.left axisData))) (Axis.right (Axis.left (Axis.left axisData))) dquad_24576_8192_8192) = true := by decide +kernel
end PerdewSunReflect
