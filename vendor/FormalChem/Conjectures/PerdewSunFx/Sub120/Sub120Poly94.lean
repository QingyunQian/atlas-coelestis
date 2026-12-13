import Conjectures.PerdewSunFx.Sub120.Sub120Packing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
open PerdewSunReflect
noncomputable def poly94 : Taylor := sub120Taylor% 94
theorem valid94 : poly94.Valid := by constructor <;> decide +kernel
noncomputable def pack94 : Packing := sub120Packing% 94 7864320
theorem pack94_ok : pack94.Valid poly94 := by constructor <;> decide +kernel

end PerdewSunFx.Sub120
