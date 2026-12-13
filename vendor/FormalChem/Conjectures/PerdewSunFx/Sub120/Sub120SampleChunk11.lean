import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRLRR_ok : samplesOK samplesLLLLRLRR = true := by decide +kernel
theorem samplesLLLRRRLR_ok : samplesOK samplesLLLRRRLR = true := by decide +kernel
theorem samplesLLRLRRRR_ok : samplesOK samplesLLRLRRRR = true := by decide +kernel
theorem samplesLRLLLLLR_ok : samplesOK samplesLRLLLLLR = true := by decide +kernel
theorem samplesLRLRLLRR_ok : samplesOK samplesLRLRLLRR = true := by decide +kernel
theorem samplesLRRLLRLR_ok : samplesOK samplesLRRLLRLR = true := by decide +kernel
theorem samplesLRRRLRRR_ok : samplesOK samplesLRRRLRRR = true := by decide +kernel
theorem samplesRLLLRLLR_ok : samplesOK samplesRLLLRLLR = true := by decide +kernel
theorem samplesRLLRRLRR_ok : samplesOK samplesRLLRRLRR = true := by decide +kernel
theorem samplesRLRLRRLR_ok : samplesOK samplesRLRLRRLR = true := by decide +kernel
theorem samplesRLRRRRRR_ok : samplesOK samplesRLRRRRRR = true := by decide +kernel
theorem samplesRRLRLLLR_ok : samplesOK samplesRRLRLLLR = true := by decide +kernel
theorem samplesRRRLLLRR_ok : samplesOK samplesRRRLLLRR = true := by decide +kernel
theorem samplesRRRRLRLR_ok : samplesOK samplesRRRRLRLR = true := by decide +kernel
end PerdewSunFx.Sub120
