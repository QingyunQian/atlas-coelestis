import Conjectures.PerdewSunFx.Core.CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace PerdewSunReflect
theorem checkedMeta : (metaOK cfg ks ws tailV (q (5922489) 5000000) (q (1880273) 2000000) (q (12729339) 10000000)) = true := by decide +kernel
theorem checkedPrimitivesLLLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLLRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLRRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRRLR : (primOK cfg polys (Map.right (Map.left (Map.right (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_512_128 : (axisOK cfg kmap ss prims 512 128 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1536_128 : (axisOK cfg kmap ss prims 1536 128 (Axis.left (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2560_128 : (axisOK cfg kmap ss prims 2560 128 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_4096_512 : (axisOK cfg kmap ss prims 4096 512 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))))) = true := by decide +kernel
theorem axis_10752_512 : (axisOK cfg kmap ss prims 10752 512 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))))) = true := by decide +kernel
theorem axis_20480_1024 : (axisOK cfg kmap ss prims 20480 1024 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_49152_16384 : (axisOK cfg kmap ss prims 49152 16384 (Axis.right (Axis.right axisData))) = true := by decide +kernel
theorem quad_1024_0_1024 : (quadOK cfg ss tailV 1024 0 1024 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_1024_0_1024) = true := by decide +kernel
theorem quad_2048_0_2048 : (quadOK cfg ss tailV 2048 0 2048 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))) dquad_2048_0_2048) = true := by decide +kernel
theorem quad_3072_2048_1024 : (quadOK cfg ss tailV 3072 2048 1024 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))) dquad_3072_2048_1024) = true := by decide +kernel
theorem quad_6144_4096_2048 : (quadOK cfg ss tailV 6144 4096 2048 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))) dquad_6144_4096_2048) = true := by decide +kernel
theorem quad_9216_6144_1024 : (quadOK cfg ss tailV 9216 6144 1024 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_9216_6144_1024) = true := by decide +kernel
theorem quad_13312_6144_1024 : (quadOK cfg ss tailV 13312 6144 1024 (Axis.right (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_13312_6144_1024) = true := by decide +kernel
theorem quad_12288_10240_2048 : (quadOK cfg ss tailV 12288 10240 2048 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_12288_10240_2048) = true := by decide +kernel
theorem quad_16384_4096_4096 : (quadOK cfg ss tailV 16384 4096 4096 (Axis.left (Axis.left (Axis.right (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_16384_4096_4096) = true := by decide +kernel
theorem quad_17408_8192_1024 : (quadOK cfg ss tailV 17408 8192 1024 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_17408_8192_1024) = true := by decide +kernel
theorem quad_18432_14336_2048 : (quadOK cfg ss tailV 18432 14336 2048 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_18432_14336_2048) = true := by decide +kernel
theorem quad_22528_11264_1024 : (quadOK cfg ss tailV 22528 11264 1024 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_22528_11264_1024) = true := by decide +kernel
theorem quad_24576_4096_4096 : (quadOK cfg ss tailV 24576 4096 4096 (Axis.left (Axis.right (Axis.right (Axis.left axisData)))) (Axis.right (Axis.left (Axis.left (Axis.left axisData)))) dquad_24576_4096_4096) = true := by decide +kernel
theorem checkedMoment : (q (momentNum ks*cfg.cutoff^2) (6*cfg.n^2*cfg.pDen) == (q (4207449771231) 214748364800000)) = true := by decide +kernel
theorem checkedPrimitivesLRLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_192_64 : (axisOK cfg kmap ss prims 192 64 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))))) = true := by decide +kernel
theorem axis_896_128 : (axisOK cfg kmap ss prims 896 128 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1920_128 : (axisOK cfg kmap ss prims 1920 128 (Axis.right (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2944_128 : (axisOK cfg kmap ss prims 2944 128 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_6144_1024 : (axisOK cfg kmap ss prims 6144 1024 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_13312_1024 : (axisOK cfg kmap ss prims 13312 1024 (Axis.right (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_22528_2048 : (axisOK cfg kmap ss prims 22528 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) = true := by decide +kernel
theorem quad_128_128_128 : (quadOK cfg ss tailV 128 128 128 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) dquad_128_128_128) = true := by decide +kernel
theorem quad_768_768_256 : (quadOK cfg ss tailV 768 768 256 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_768_768_256) = true := by decide +kernel
theorem quad_1792_1792_256 : (quadOK cfg ss tailV 1792 1792 256 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1792_1792_256) = true := by decide +kernel
theorem quad_2816_2816_256 : (quadOK cfg ss tailV 2816 2816 256 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2816_2816_256) = true := by decide +kernel
theorem quad_5120_5120_1024 : (quadOK cfg ss tailV 5120 5120 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_5120_5120_1024) = true := by decide +kernel
theorem quad_8192_7168_1024 : (quadOK cfg ss tailV 8192 7168 1024 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_8192_7168_1024) = true := by decide +kernel
theorem quad_12288_7168_1024 : (quadOK cfg ss tailV 12288 7168 1024 (Axis.left (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_12288_7168_1024) = true := by decide +kernel
theorem quad_12288_8192_2048 : (quadOK cfg ss tailV 12288 8192 2048 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_12288_8192_2048) = true := by decide +kernel
theorem quad_16384_0_4096 : (quadOK cfg ss tailV 16384 0 4096 (Axis.left (Axis.left (Axis.right (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_16384_0_4096) = true := by decide +kernel
theorem quad_16384_9216_1024 : (quadOK cfg ss tailV 16384 9216 1024 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_16384_9216_1024) = true := by decide +kernel
theorem quad_18432_12288_2048 : (quadOK cfg ss tailV 18432 12288 2048 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_18432_12288_2048) = true := by decide +kernel
theorem quad_22528_10240_1024 : (quadOK cfg ss tailV 22528 10240 1024 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_22528_10240_1024) = true := by decide +kernel
theorem quad_24576_0_4096 : (quadOK cfg ss tailV 24576 0 4096 (Axis.left (Axis.right (Axis.right (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_24576_0_4096) = true := by decide +kernel
theorem checkedLeafCount : (dquad_0_0_65536.leaves == 1858) = true := by decide +kernel
end PerdewSunReflect
