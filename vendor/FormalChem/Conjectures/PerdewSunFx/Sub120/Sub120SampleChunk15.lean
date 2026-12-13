import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRRRR_ok : samplesOK samplesLLLLRRRR = true := by decide +kernel
theorem samplesLLRLLLLR_ok : samplesOK samplesLLRLLLLR = true := by decide +kernel
theorem samplesLLRRLLRR_ok : samplesOK samplesLLRRLLRR = true := by decide +kernel
theorem samplesLRLLLRLR_ok : samplesOK samplesLRLLLRLR = true := by decide +kernel
theorem samplesLRLRLRRR_ok : samplesOK samplesLRLRLRRR = true := by decide +kernel
theorem samplesLRRLRLLR_ok : samplesOK samplesLRRLRLLR = true := by decide +kernel
theorem samplesLRRRRLRR_ok : samplesOK samplesLRRRRLRR = true := by decide +kernel
theorem samplesRLLLRRLR_ok : samplesOK samplesRLLLRRLR = true := by decide +kernel
theorem samplesRLLRRRRR_ok : samplesOK samplesRLLRRRRR = true := by decide +kernel
theorem samplesRLRRLLLR_ok : samplesOK samplesRLRRLLLR = true := by decide +kernel
theorem samplesRRLLLLRR_ok : samplesOK samplesRRLLLLRR = true := by decide +kernel
theorem samplesRRLRLRLR_ok : samplesOK samplesRRLRLRLR = true := by decide +kernel
theorem samplesRRRLLRRR_ok : samplesOK samplesRRRLLRRR = true := by decide +kernel
theorem samplesRRRRRLLR_ok : samplesOK samplesRRRRRLLR = true := by decide +kernel
end PerdewSunFx.Sub120
