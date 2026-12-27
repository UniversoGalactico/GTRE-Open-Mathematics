import Theorem
import OneFront
set_option autoImplicit false
namespace Tripod
/-- No loss in translation: a single physical component at every threshold forces
decreasing edge lengths away from the vertex whose label is zero. -/
theorem no_single_component_48 :
 ¬∃a b c : List Nat,a.length=1 ∧ b.length=2 ∧ c.length=44 ∧ graceful 47 0 a b c ∧
   ∀d,indexed_components d a b c≤1:=by
  rintro ⟨a,b,c,ha,hb,hc,g,one⟩
  exact KDVCounterexample ⟨a,b,c,ha,hb,hc,g,one_implies_decreasing (by decide) g one⟩
def UniformCap (cap:Nat):Prop := ∀m:Nat,4≤m→∃a b c:List Nat,
 a.length=1 ∧ b.length=2 ∧ c.length=m-3 ∧ graceful m 0 a b c ∧
 ∀d,indexed_components d a b c≤cap
theorem sharp_universal_cap : UniformCap 2 ∧ ¬UniformCap 1:=by
  refine ⟨all_two_components,?_⟩
  intro h;exact no_single_component_48 (h 47 (by decide))
#print axioms no_single_component_48
#print axioms sharp_universal_cap
end Tripod
