import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLRLR_ok : samplesOK samplesLLLLLRLR = true := by decide +kernel
theorem samplesLLLRLRRR_ok : samplesOK samplesLLLRLRRR = true := by decide +kernel
theorem samplesLLRLRLLR_ok : samplesOK samplesLLRLRLLR = true := by decide +kernel
theorem samplesLLRRRLRR_ok : samplesOK samplesLLRRRLRR = true := by decide +kernel
theorem samplesLRLLRRLR_ok : samplesOK samplesLRLLRRLR = true := by decide +kernel
theorem samplesLRLRRRRR_ok : samplesOK samplesLRLRRRRR = true := by decide +kernel
theorem samplesLRRRLLLR_ok : samplesOK samplesLRRRLLLR = true := by decide +kernel
theorem samplesRLLLLLRR_ok : samplesOK samplesRLLLLLRR = true := by decide +kernel
theorem samplesRLLRLRLR_ok : samplesOK samplesRLLRLRLR = true := by decide +kernel
theorem samplesRLRLLRRR_ok : samplesOK samplesRLRLLRRR = true := by decide +kernel
theorem samplesRLRRRLLR_ok : samplesOK samplesRLRRRLLR = true := by decide +kernel
theorem samplesRRLLRLRR_ok : samplesOK samplesRRLLRLRR = true := by decide +kernel
theorem samplesRRLRRRLR_ok : samplesOK samplesRRLRRRLR = true := by decide +kernel
theorem samplesRRRLRRRR_ok : samplesOK samplesRRRLRRRR = true := by decide +kernel
end PerdewSunFx.Sub120
