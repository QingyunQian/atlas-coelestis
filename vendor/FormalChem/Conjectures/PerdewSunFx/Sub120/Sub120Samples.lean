import Conjectures.PerdewSunFx.Sub120.Sub120Poly94
import Conjectures.PerdewSunFx.Sub120.Sub120Poly190
import Conjectures.PerdewSunFx.Sub120.Sub120Poly300

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
open PerdewSunReflect
noncomputable def siCheck (k : Nat) (v : IV) : Bool :=
  if k ≤ 3145728 then Certificate.fastOK k v else if k ≤ 7864320 then pack94.ok poly94 k v else if k ≤ 16252928 then pack190.ok poly190 k v else pack300.ok poly300 k v
theorem siCheck_sound {k : Nat} {v : IV} (h : siCheck k v = true) :
    (v.1 : ℝ)/1000000000 ≤ sincPrim 1 (k/131072) ∧ sincPrim 1 (k/131072) ≤ (v.2 : ℝ)/1000000000 := by
  unfold siCheck at h
  split_ifs at h
  · exact Certificate.fast_sound h
  · exact Packing.sound pack94_ok valid94 h
  · exact Packing.sound pack190_ok valid190 h
  · exact Packing.sound pack300_ok valid300 h
noncomputable def samplesOK : Map IV → Bool
  | .nil => true
  | .node k v l r => siCheck k v && samplesOK l && samplesOK r

theorem sample_lookup {m : Map IV} (ok : samplesOK m = true) {k : Nat} {v : IV}
    (e : m.findPair k = some v) :
    (v.1 : ℝ)/1000000000 ≤ sincPrim 1 (k/131072) ∧ sincPrim 1 (k/131072) ≤ (v.2 : ℝ)/1000000000 := by
  induction m with
  | nil => simp [Map.findPair] at e
  | node j w l r il ir =>
    simp only [samplesOK,Bool.and_eq_true] at ok
    rw [Map.findPair] at e
    split at e
    · exact il ok.1.2 e
    · split at e
      · exact ir ok.2 e
      · have eq : k=j := by omega
        subst k
        cases e
        exact siCheck_sound ok.1.1

end PerdewSunFx.Sub120
