import Conjectures.PerdewSunFx.Core.CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace PerdewSunReflect
theorem checkedSectors : (sectorOK ws ss) = true := by decide +kernel
theorem checkedPrimitivesLLLRR : (primOK cfg polys (Map.right (Map.right (Map.left (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLLRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.left (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLRRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRRRR : (primOK cfg polys (Map.right (Map.right (Map.right (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_768_128 : (axisOK cfg kmap ss prims 768 128 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1792_128 : (axisOK cfg kmap ss prims 1792 128 (Axis.left (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2816_128 : (axisOK cfg kmap ss prims 2816 128 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_5120_1024 : (axisOK cfg kmap ss prims 5120 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_12288_1024 : (axisOK cfg kmap ss prims 12288 1024 (Axis.left (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_22016_512 : (axisOK cfg kmap ss prims 22016 512 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))))) = true := by decide +kernel
theorem quad_128_0_128 : (quadOK cfg ss tailV 128 0 128 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) dquad_128_0_128) = true := by decide +kernel
theorem quad_768_512_256 : (quadOK cfg ss tailV 768 512 256 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_768_512_256) = true := by decide +kernel
theorem quad_1792_1536_256 : (quadOK cfg ss tailV 1792 1536 256 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1792_1536_256) = true := by decide +kernel
theorem quad_2816_2560_256 : (quadOK cfg ss tailV 2816 2560 256 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2816_2560_256) = true := by decide +kernel
theorem quad_5120_4096_1024 : (quadOK cfg ss tailV 5120 4096 1024 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_5120_4096_1024) = true := by decide +kernel
theorem quad_8192_6144_1024 : (quadOK cfg ss tailV 8192 6144 1024 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_8192_6144_1024) = true := by decide +kernel
theorem quad_12288_6144_1024 : (quadOK cfg ss tailV 12288 6144 1024 (Axis.left (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_12288_6144_1024) = true := by decide +kernel
theorem quad_10240_10240_2048 : (quadOK cfg ss tailV 10240 10240 2048 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_10240_10240_2048) = true := by decide +kernel
theorem quad_12288_12288_4096 : (quadOK cfg ss tailV 12288 12288 4096 (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) (Axis.right (Axis.right (Axis.left (Axis.left axisData)))) dquad_12288_12288_4096) = true := by decide +kernel
theorem quad_16384_8192_1024 : (quadOK cfg ss tailV 16384 8192 1024 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_16384_8192_1024) = true := by decide +kernel
theorem quad_16384_14336_2048 : (quadOK cfg ss tailV 16384 14336 2048 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_16384_14336_2048) = true := by decide +kernel
theorem quad_22528_8192_2048 : (quadOK cfg ss tailV 22528 8192 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_22528_8192_2048) = true := by decide +kernel
theorem quad_22528_14336_2048 : (quadOK cfg ss tailV 22528 14336 2048 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData))))) dquad_22528_14336_2048) = true := by decide +kernel
theorem quad_32768_32768_32768 : (quadOK cfg ss tailV 32768 32768 32768 (Axis.right axisData) (Axis.right axisData) dquad_32768_32768_32768) = true := by decide +kernel
theorem checkedPrimitivesLRLLL : (primOK cfg polys (Map.left (Map.left (Map.left (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesLRRRL : (primOK cfg polys (Map.left (Map.right (Map.right (Map.right (Map.left prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRLRLL : (primOK cfg polys (Map.left (Map.left (Map.right (Map.left (Map.right prims)))))) = true := by decide +kernel
theorem checkedPrimitivesRRLRL : (primOK cfg polys (Map.left (Map.right (Map.left (Map.right (Map.right prims)))))) = true := by decide +kernel
theorem axis_0_128 : (axisOK cfg kmap ss prims 0 128 (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_640_128 : (axisOK cfg kmap ss prims 640 128 (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_1408_128 : (axisOK cfg kmap ss prims 1408 128 (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_2432_128 : (axisOK cfg kmap ss prims 2432 128 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))))) = true := by decide +kernel
theorem axis_3840_256 : (axisOK cfg kmap ss prims 3840 256 (Axis.right (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))))) = true := by decide +kernel
theorem axis_10240_512 : (axisOK cfg kmap ss prims 10240 512 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))))) = true := by decide +kernel
theorem axis_19456_1024 : (axisOK cfg kmap ss prims 19456 1024 (Axis.right (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left axisData))))))) = true := by decide +kernel
theorem axis_40960_8192 : (axisOK cfg kmap ss prims 40960 8192 (Axis.right (Axis.left (Axis.right axisData)))) = true := by decide +kernel
theorem quad_1024_1024_256 : (quadOK cfg ss tailV 1024 1024 256 (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_1024_1024_256) = true := by decide +kernel
theorem quad_2048_2048_256 : (quadOK cfg ss tailV 2048 2048 256 (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData)))))))) dquad_2048_2048_256) = true := by decide +kernel
theorem quad_3072_3072_512 : (quadOK cfg ss tailV 3072 3072 512 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left (Axis.left axisData))))))) dquad_3072_3072_512) = true := by decide +kernel
theorem quad_6144_6144_1024 : (quadOK cfg ss tailV 6144 6144 1024 (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_6144_6144_1024) = true := by decide +kernel
theorem quad_9216_7168_1024 : (quadOK cfg ss tailV 9216 7168 1024 (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_9216_7168_1024) = true := by decide +kernel
theorem quad_13312_7168_1024 : (quadOK cfg ss tailV 13312 7168 1024 (Axis.right (Axis.left (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left (Axis.left axisData)))))) dquad_13312_7168_1024) = true := by decide +kernel
theorem quad_14336_8192_1024 : (quadOK cfg ss tailV 14336 8192 1024 (Axis.left (Axis.right (Axis.right (Axis.right (Axis.left (Axis.left axisData)))))) (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_14336_8192_1024) = true := by decide +kernel
theorem quad_20480_0_4096 : (quadOK cfg ss tailV 20480 0 4096 (Axis.right (Axis.left (Axis.right (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_20480_0_4096) = true := by decide +kernel
theorem quad_17408_9216_1024 : (quadOK cfg ss tailV 17408 9216 1024 (Axis.right (Axis.left (Axis.left (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.right (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_17408_9216_1024) = true := by decide +kernel
theorem quad_20480_8192_2048 : (quadOK cfg ss tailV 20480 8192 2048 (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left axisData))))) (Axis.left (Axis.left (Axis.right (Axis.left (Axis.left axisData))))) dquad_20480_8192_2048) = true := by decide +kernel
theorem quad_23552_10240_1024 : (quadOK cfg ss tailV 23552 10240 1024 (Axis.right (Axis.right (Axis.right (Axis.left (Axis.right (Axis.left axisData)))))) (Axis.left (Axis.right (Axis.left (Axis.right (Axis.left (Axis.left axisData)))))) dquad_23552_10240_1024) = true := by decide +kernel
theorem quad_28672_0_4096 : (quadOK cfg ss tailV 28672 0 4096 (Axis.right (Axis.right (Axis.right (Axis.left axisData)))) (Axis.left (Axis.left (Axis.left (Axis.left axisData)))) dquad_28672_0_4096) = true := by decide +kernel
theorem checkedCube : (27*(q 3141592654 1000000000)*(q (momentNum ks*cfg.cutoff^2) (6*cfg.n^2*cfg.pDen)) == (q (178444259460539416850499) 107374182400000000000000)) = true := by decide +kernel
end PerdewSunReflect
