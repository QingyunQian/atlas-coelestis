import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLRLLLR_ok : samplesOK samplesLLLRLLLR = true := by decide +kernel
theorem samplesLLRLLLRR_ok : samplesOK samplesLLRLLLRR = true := by decide +kernel
theorem samplesLLRRLRLR_ok : samplesOK samplesLLRRLRLR = true := by decide +kernel
theorem samplesLRLLLRRR_ok : samplesOK samplesLRLLLRRR = true := by decide +kernel
theorem samplesLRLRRLLR_ok : samplesOK samplesLRLRRLLR = true := by decide +kernel
theorem samplesLRRLRLRR_ok : samplesOK samplesLRRLRLRR = true := by decide +kernel
theorem samplesLRRRRRLR_ok : samplesOK samplesLRRRRRLR = true := by decide +kernel
theorem samplesRLLLRRRR_ok : samplesOK samplesRLLLRRRR = true := by decide +kernel
theorem samplesRLRLLLLR_ok : samplesOK samplesRLRLLLLR = true := by decide +kernel
theorem samplesRLRRLLRR_ok : samplesOK samplesRLRRLLRR = true := by decide +kernel
theorem samplesRRLLLRLR_ok : samplesOK samplesRRLLLRLR = true := by decide +kernel
theorem samplesRRLRLRRR_ok : samplesOK samplesRRLRLRRR = true := by decide +kernel
theorem samplesRRRLRLLR_ok : samplesOK samplesRRRLRLLR = true := by decide +kernel
theorem samplesRRRRRLRR_ok : samplesOK samplesRRRRRLRR = true := by decide +kernel
end PerdewSunFx.Sub120
