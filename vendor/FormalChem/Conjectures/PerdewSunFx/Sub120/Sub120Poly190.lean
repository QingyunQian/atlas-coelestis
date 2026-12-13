import Conjectures.PerdewSunFx.Sub120.Sub120Packing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
open PerdewSunReflect
noncomputable def poly190 : Taylor := sub120Taylor% 190
theorem valid190 : poly190.Valid := by constructor <;> decide +kernel
noncomputable def pack190 : Packing := sub120Packing% 190 16252928
theorem pack190_ok : pack190.Valid poly190 := by constructor <;> decide +kernel

end PerdewSunFx.Sub120
