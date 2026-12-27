import Audit
set_option autoImplicit false
namespace Tripod
def one : List Nat := [1]
def two : List Nat := [2,3]
def longArm : List Nat := List.range' 4 44
def pairs (h:Nat) : List Nat → List (Nat×Nat)
 | []=>[]
 | v::t=>(h,v)::pairs v t
def physicalEdges:=pairs 0 one++pairs 0 two++pairs 0 longArm
def value (f:Nat→Nat) (edge:Nat×Nat):=delta (f edge.1) (f edge.2)
def degree48 (v:Nat):Nat := (physicalEdges.filter (fun (u,w)=>u==v||w==v)).length
theorem degreeCheck : degree48 0=3 ∧ ∀v:Fin 48,v.val≠0→degree48 v.val≤2:=by decide
theorem cast_diffs (l:List Nat) (h:Nat) (f:Nat→Nat):
 diffs (f h) (l.map f)=(pairs h l).map (value f):=by
 induction l generalizing h with
 | nil=>rfl
 | cons v t ih=>simp only [diffs,pairs,List.map_cons,ih,value]
def graphGraceful (f:Nat→Nat) :=
 ((List.range 48).map f).Perm (List.range 48) ∧ (physicalEdges.map (value f)).Perm (List.range' 1 47)
def graphDecreases (f:Nat→Nat):=
 (((pairs 0 one).map (value f)).Pairwise (·>·)) ∧ (((pairs 0 two).map (value f)).Pairwise (·>·)) ∧
 (((pairs 0 longArm).map (value f)).Pairwise (·>·))
theorem no_graph_of_no_lists
 (neg:¬∃a b c:List Nat,a.length=1 ∧ b.length=2 ∧ c.length=44 ∧ graceful 47 0 a b c ∧ decreasing 0 a b c)
 : ¬∃f:Nat→Nat,f 0=0 ∧ graphGraceful f ∧ graphDecreases f:=by
 rintro ⟨f,hf,p,o⟩
 have verts:0::(one++(two++longArm))=List.range 48:=by decide
 have lengths:one.length=1 ∧ two.length=2 ∧ longArm.length=44:=by decide
 apply neg;refine ⟨one.map f,two.map f,longArm.map f,?_,?_,?_,⟨?_,?_⟩,?_⟩
 · simpa using lengths.1
 · simpa using lengths.2.1
 · simpa using lengths.2.2
 · have h:((0::(one++(two++longArm))).map f).Perm (List.range 48):=by rw [verts];exact p.1
   simpa only [List.map_cons,List.map_append,hf] using h
 · have h:=p.2
   simp only [physicalEdges,List.map_append] at h
   rw [←hf];simp only [cast_diffs,List.append_assoc] at *;exact h
 · unfold decreasing;rw [←hf];simp only [cast_diffs];exact o
end Tripod
