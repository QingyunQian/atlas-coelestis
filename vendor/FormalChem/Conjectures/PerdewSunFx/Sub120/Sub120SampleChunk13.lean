import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRRLR_ok : samplesOK samplesLLLLRRLR = true := by decide +kernel
theorem samplesLLLRRRRR_ok : samplesOK samplesLLLRRRRR = true := by decide +kernel
theorem samplesLLRRLLLR_ok : samplesOK samplesLLRRLLLR = true := by decide +kernel
theorem samplesLRLLLLRR_ok : samplesOK samplesLRLLLLRR = true := by decide +kernel
theorem samplesLRLRLRLR_ok : samplesOK samplesLRLRLRLR = true := by decide +kernel
theorem samplesLRRLLRRR_ok : samplesOK samplesLRRLLRRR = true := by decide +kernel
theorem samplesLRRRRLLR_ok : samplesOK samplesLRRRRLLR = true := by decide +kernel
theorem samplesRLLLRLRR_ok : samplesOK samplesRLLLRLRR = true := by decide +kernel
theorem samplesRLLRRRLR_ok : samplesOK samplesRLLRRRLR = true := by decide +kernel
theorem samplesRLRLRRRR_ok : samplesOK samplesRLRLRRRR = true := by decide +kernel
theorem samplesRRLLLLLR_ok : samplesOK samplesRRLLLLLR = true := by decide +kernel
theorem samplesRRLRLLRR_ok : samplesOK samplesRRLRLLRR = true := by decide +kernel
theorem samplesRRRLLRLR_ok : samplesOK samplesRRRLLRLR = true := by decide +kernel
theorem samplesRRRRLRRR_ok : samplesOK samplesRRRRLRRR = true := by decide +kernel
end PerdewSunFx.Sub120
