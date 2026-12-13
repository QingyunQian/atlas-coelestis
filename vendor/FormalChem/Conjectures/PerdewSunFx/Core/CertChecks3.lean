import Conjectures.PerdewSunFx.Core.CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace PerdewSunReflect
theorem checkedPrimitivesLLLLR : (primOK cfg polys (Map.right (Map.left (Map.left (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLLRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLRLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_256_128 : (axisOK cfg kmap ss prims 256 128 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1280_128 : (axisOK cfg kmap ss prims 1280 128 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2304_128 : (axisOK cfg kmap ss prims 2304 128 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_3584_256 : (axisOK cfg kmap ss prims 3584 256 (Axis.left (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by decide +kernel
theorem axis_9216_1024 : (axisOK cfg kmap ss prims 9216 1024 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_18432_1024 : (axisOK cfg kmap ss prims 18432 1024 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_32768_8192 : (axisOK cfg kmap ss prims 32768 8192 (Axis.left (Axis.left (Axis.right axisData)))) = true := by decide +kernel
theorem quad_512_0_512 : (quadOK cfg ss tailV 512 0 512 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_512_0_512) = true := by decide +kernel
theorem quad_1536_1024_512 : (quadOK cfg ss tailV 1536 1024 512 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_1536_1024_512) = true := by decide +kernel
theorem quad_2560_2048_512 : (quadOK cfg ss tailV 2560 2048 512 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_2560_2048_512) = true := by decide +kernel
theorem quad_4096_0_4096 : (quadOK cfg ss tailV 4096 0 4096 (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_4096_0_4096) = true := by decide +kernel
theorem quad_8192_0_4096 : (quadOK cfg ss tailV 8192 0 4096 (Axis.left (Axis.right (Axis.left (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_8192_0_4096) = true := by decide +kernel
theorem quad_12288_0_4096 : (quadOK cfg ss tailV 12288 0 4096 (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_12288_0_4096) = true := by decide +kernel
theorem quad_8192_8192_2048 : (quadOK cfg ss tailV 8192 8192 2048 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_8192_8192_2048) = true := by decide +kernel
theorem quad_15360_9216_1024 : (quadOK cfg ss tailV 15360 9216 1024 (Axis.right (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_15360_9216_1024) = true := by decide +kernel
theorem quad_22528_4096_2048 : (quadOK cfg ss tailV 22528 4096 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_22528_4096_2048) = true := by decide +kernel
theorem quad_18432_10240_2048 : (quadOK cfg ss tailV 18432 10240 2048 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_18432_10240_2048) = true := by decide +kernel
theorem quad_21504_10240_1024 : (quadOK cfg ss tailV 21504 10240 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_21504_10240_1024) = true := by decide +kernel
theorem quad_20480_14336_2048 : (quadOK cfg ss tailV 20480 14336 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_20480_14336_2048) = true := by decide +kernel
theorem quad_16384_16384_16384 : (quadOK cfg ss tailV 16384 16384 16384 (Axis.right (Axis.left axisData)) (Axis.right (Axis.left axisData)) dquad_16384_16384_16384) = true := by decide +kernel
theorem checkedPolynomials : (blocksOK polys) = true := by decide +kernel
theorem axis_1664_128 : (axisOK cfg kmap ss prims 1664 128 (Axis.right (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2688_128 : (axisOK cfg kmap ss prims 2688 128 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_4608_512 : (axisOK cfg kmap ss prims 4608 512 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by decide +kernel
theorem axis_11264_1024 : (axisOK cfg kmap ss prims 11264 1024 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_21504_512 : (axisOK cfg kmap ss prims 21504 512 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))))) = true := by decide +kernel
theorem quad_0_0_128 : (quadOK cfg ss tailV 0 0 128 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) dquad_0_0_128) = true := by decide +kernel
theorem quad_512_512_256 : (quadOK cfg ss tailV 512 512 256 (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_512_512_256) = true := by decide +kernel
theorem quad_1536_1536_256 : (quadOK cfg ss tailV 1536 1536 256 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1536_1536_256) = true := by decide +kernel
theorem quad_2560_2560_256 : (quadOK cfg ss tailV 2560 2560 256 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2560_2560_256) = true := by decide +kernel
theorem quad_4096_4096_1024 : (quadOK cfg ss tailV 4096 4096 1024 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_4096_4096_1024) = true := by decide +kernel
theorem quad_8192_4096_2048 : (quadOK cfg ss tailV 8192 4096 2048 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_8192_4096_2048) = true := by decide +kernel
theorem quad_12288_4096_2048 : (quadOK cfg ss tailV 12288 4096 2048 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_12288_4096_2048) = true := by decide +kernel
theorem quad_10240_8192_2048 : (quadOK cfg ss tailV 10240 8192 2048 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_10240_8192_2048) = true := by decide +kernel
theorem quad_14336_10240_2048 : (quadOK cfg ss tailV 14336 10240 2048 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_14336_10240_2048) = true := by decide +kernel
theorem quad_22528_6144_2048 : (quadOK cfg ss tailV 22528 6144 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_22528_6144_2048) = true := by decide +kernel
theorem quad_16384_12288_2048 : (quadOK cfg ss tailV 16384 12288 2048 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_16384_12288_2048) = true := by decide +kernel
theorem quad_21504_11264_1024 : (quadOK cfg ss tailV 21504 11264 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_21504_11264_1024) = true := by decide +kernel
theorem quad_22528_12288_2048 : (quadOK cfg ss tailV 22528 12288 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_22528_12288_2048) = true := by decide +kernel
theorem quad_32768_0_32768 : (quadOK cfg ss tailV 32768 0 32768 (Axis.right axisData) (Axis.left axisData) dquad_32768_0_32768) = true := by decide +kernel
end PerdewSunReflect
