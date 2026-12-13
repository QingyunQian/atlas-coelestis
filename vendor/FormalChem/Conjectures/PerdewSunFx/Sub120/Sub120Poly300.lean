import Conjectures.PerdewSunFx.Sub120.Sub120Packing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
open PerdewSunReflect
noncomputable def poly300 : Taylor := sub120Taylor% 300
theorem valid300 : poly300.Valid := by constructor <;> decide +kernel
noncomputable def pack300 : Packing := sub120Packing% 300 25165824
theorem pack300_ok : pack300.Valid poly300 := by constructor <;> decide +kernel

end PerdewSunFx.Sub120
