import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRLLR_ok : samplesOK samplesLLLLRLLR = true := by decide +kernel
theorem samplesLLLRRLRR_ok : samplesOK samplesLLLRRLRR = true := by decide +kernel
theorem samplesLLRLRRLR_ok : samplesOK samplesLLRLRRLR = true := by decide +kernel
theorem samplesLLRRRRRR_ok : samplesOK samplesLLRRRRRR = true := by decide +kernel
theorem samplesLRLRLLLR_ok : samplesOK samplesLRLRLLLR = true := by decide +kernel
theorem samplesLRRLLLRR_ok : samplesOK samplesLRRLLLRR = true := by decide +kernel
theorem samplesLRRRLRLR_ok : samplesOK samplesLRRRLRLR = true := by decide +kernel
theorem samplesRLLLLRRR_ok : samplesOK samplesRLLLLRRR = true := by decide +kernel
theorem samplesRLLRRLLR_ok : samplesOK samplesRLLRRLLR = true := by decide +kernel
theorem samplesRLRLRLRR_ok : samplesOK samplesRLRLRLRR = true := by decide +kernel
theorem samplesRLRRRRLR_ok : samplesOK samplesRLRRRRLR = true := by decide +kernel
theorem samplesRRLLRRRR_ok : samplesOK samplesRRLLRRRR = true := by decide +kernel
theorem samplesRRRLLLLR_ok : samplesOK samplesRRRLLLLR = true := by decide +kernel
theorem samplesRRRRLLRR_ok : samplesOK samplesRRRRLLRR = true := by decide +kernel
end PerdewSunFx.Sub120
