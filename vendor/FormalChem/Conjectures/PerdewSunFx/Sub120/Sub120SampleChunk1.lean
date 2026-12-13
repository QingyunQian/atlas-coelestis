import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLLLR_ok : samplesOK samplesLLLLLLLR = true := by decide +kernel
theorem samplesLLLRLLRR_ok : samplesOK samplesLLLRLLRR = true := by decide +kernel
theorem samplesLLRLLRLR_ok : samplesOK samplesLLRLLRLR = true := by decide +kernel
theorem samplesLLRRLRRR_ok : samplesOK samplesLLRRLRRR = true := by decide +kernel
theorem samplesLRLLRLLR_ok : samplesOK samplesLRLLRLLR = true := by decide +kernel
theorem samplesLRLRRLRR_ok : samplesOK samplesLRLRRLRR = true := by decide +kernel
theorem samplesLRRLRRLR_ok : samplesOK samplesLRRLRRLR = true := by decide +kernel
theorem samplesLRRRRRRR_ok : samplesOK samplesLRRRRRRR = true := by decide +kernel
theorem samplesRLLRLLLR_ok : samplesOK samplesRLLRLLLR = true := by decide +kernel
theorem samplesRLRLLLRR_ok : samplesOK samplesRLRLLLRR = true := by decide +kernel
theorem samplesRLRRLRLR_ok : samplesOK samplesRLRRLRLR = true := by decide +kernel
theorem samplesRRLLLRRR_ok : samplesOK samplesRRLLLRRR = true := by decide +kernel
theorem samplesRRLRRLLR_ok : samplesOK samplesRRLRRLLR = true := by decide +kernel
theorem samplesRRRLRLRR_ok : samplesOK samplesRRRLRLRR = true := by decide +kernel
theorem samplesRRRRRRLR_ok : samplesOK samplesRRRRRRLR = true := by decide +kernel
end PerdewSunFx.Sub120
