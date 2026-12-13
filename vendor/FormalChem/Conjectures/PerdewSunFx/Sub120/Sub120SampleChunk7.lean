import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLRRR_ok : samplesOK samplesLLLLLRRR = true := by decide +kernel
theorem samplesLLLRRLLR_ok : samplesOK samplesLLLRRLLR = true := by decide +kernel
theorem samplesLLRLRLRR_ok : samplesOK samplesLLRLRLRR = true := by decide +kernel
theorem samplesLLRRRRLR_ok : samplesOK samplesLLRRRRLR = true := by decide +kernel
theorem samplesLRLLRRRR_ok : samplesOK samplesLRLLRRRR = true := by decide +kernel
theorem samplesLRRLLLLR_ok : samplesOK samplesLRRLLLLR = true := by decide +kernel
theorem samplesLRRRLLRR_ok : samplesOK samplesLRRRLLRR = true := by decide +kernel
theorem samplesRLLLLRLR_ok : samplesOK samplesRLLLLRLR = true := by decide +kernel
theorem samplesRLLRLRRR_ok : samplesOK samplesRLLRLRRR = true := by decide +kernel
theorem samplesRLRLRLLR_ok : samplesOK samplesRLRLRLLR = true := by decide +kernel
theorem samplesRLRRRLRR_ok : samplesOK samplesRLRRRLRR = true := by decide +kernel
theorem samplesRRLLRRLR_ok : samplesOK samplesRRLLRRLR = true := by decide +kernel
theorem samplesRRLRRRRR_ok : samplesOK samplesRRLRRRRR = true := by decide +kernel
theorem samplesRRRRLLLR_ok : samplesOK samplesRRRRLLLR = true := by decide +kernel
end PerdewSunFx.Sub120
