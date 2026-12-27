import Frontier
import TwoFronts
import GraphModel
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Tripod
/-- A 48-vertex tree with one hub and three paths, of lengths 1, 2, 44.
The hub is the unique vertex of maximum degree; ordering decreasing from it fails. -/
theorem KDVCounterexample :
 ¬∃ a b c : List Nat, a.length=1 ∧ b.length=2 ∧ c.length=44 ∧
   graceful 47 0 a b c ∧ decreasing 0 a b c:=by
  rintro ⟨a,b,c,la,lb,lc,g,o⟩
  have outcome:=scan_complete (rooted_valid g o)
  rw [la,lb,lc,exhaustive48] at outcome
  contradiction

def a0 : List Nat := [47]
def b0 : List Nat := [46,1]
def c0 : List Nat :=
 [44,2,45,4,43,3,41,5,42,7,40,6,38,8,39,10,37,9,35,11,36,13,34,12,32,14,33,16,31,15,29,17,30,19,28,18,26,20,27,22,25,21,23,24]
def a1 : List Nat := [1]
def b1 : List Nat := [0,47]
def c1 : List Nat :=
 [2,45,3,44,4,43,5,42,6,41,7,40,8,39,9,38,10,37,11,36,12,35,13,34,14,33,15,32,16,31,17,30,18,29,19,28,20,27,21,26,22,25,23,24]

instance (m h:Nat) (a b c:List Nat) : Decidable (graceful m h a b c):= by unfold graceful;infer_instance
instance (h:Nat) (a b c:List Nat) : Decidable (decreasing h a b c):= by unfold decreasing;infer_instance
theorem hub_zero_graceful : graceful 47 0 a0 b0 c0 := by decide
-- The unpinned Horton property means the nonisolated edges ≥d are connected for each d.
-- On a forest the component count of those edges equals |incident vertices| - |edges|.
def armEdges (h:Nat) : List Nat→List (Nat×Nat)
 | []=>[]
 | v::t=>(h,v)::armEdges v t
def components (h:Nat) (a b c:List Nat) (d:Nat):Nat:=
 let es:=(armEdges h a ++ armEdges h b ++ armEdges h c).filter (fun e=>d≤delta e.1 e.2)
 let vs : List Nat := es.foldl (fun acc e=>e.1::e.2::acc) []
 vs.eraseDups.length-es.length
def peak (m h:Nat) (a b c:List Nat):Nat:=
 ((List.range' 1 m).map (components h a b c)).foldl max 0
theorem hub_zero_width_two : peak 47 0 a0 b0 c0=2 := by decide
theorem other_hub_graceful : graceful 47 46 a1 b1 c1 := by decide
theorem other_hub_width_one : peak 47 46 a1 b1 c1=1 := by decide
theorem verified_sizes :
 a0.length=1 ∧ b0.length=2 ∧ c0.length=44 ∧ a1.length=1 ∧ b1.length=2 ∧ c1.length=44:= by decide
theorem graph_counterexample : ¬∃f:Nat→Nat,f 0=0 ∧ graphGraceful f ∧ graphDecreases f := no_graph_of_no_lists KDVCounterexample
#print axioms graph_counterexample
#print axioms degreeCheck
#print axioms KDVCounterexample
#print axioms hub_zero_graceful
#print axioms hub_zero_width_two
#print axioms other_hub_graceful
#print axioms other_hub_width_one
end Tripod
