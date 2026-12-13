import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLLRR_ok : samplesOK samplesLLLLLLRR = true := by decide +kernel
theorem samplesLLLRLRLR_ok : samplesOK samplesLLLRLRLR = true := by decide +kernel
theorem samplesLLRLLRRR_ok : samplesOK samplesLLRLLRRR = true := by decide +kernel
theorem samplesLLRRRLLR_ok : samplesOK samplesLLRRRLLR = true := by decide +kernel
theorem samplesLRLLRLRR_ok : samplesOK samplesLRLLRLRR = true := by decide +kernel
theorem samplesLRLRRRLR_ok : samplesOK samplesLRLRRRLR = true := by decide +kernel
theorem samplesLRRLRRRR_ok : samplesOK samplesLRRLRRRR = true := by decide +kernel
theorem samplesRLLLLLLR_ok : samplesOK samplesRLLLLLLR = true := by decide +kernel
theorem samplesRLLRLLRR_ok : samplesOK samplesRLLRLLRR = true := by decide +kernel
theorem samplesRLRLLRLR_ok : samplesOK samplesRLRLLRLR = true := by decide +kernel
theorem samplesRLRRLRRR_ok : samplesOK samplesRLRRLRRR = true := by decide +kernel
theorem samplesRRLLRLLR_ok : samplesOK samplesRRLLRLLR = true := by decide +kernel
theorem samplesRRLRRLRR_ok : samplesOK samplesRRLRRLRR = true := by decide +kernel
theorem samplesRRRLRRLR_ok : samplesOK samplesRRRLRRLR = true := by decide +kernel
theorem samplesRRRRRRRR_ok : samplesOK samplesRRRRRRRR = true := by decide +kernel
end PerdewSunFx.Sub120
