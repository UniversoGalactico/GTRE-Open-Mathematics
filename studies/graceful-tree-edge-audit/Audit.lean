import Proof
set_option autoImplicit false
namespace Tripod
-- Ordinary definition (with all differences, not restricted to alpha labelings).
def graceful (m hub : Nat) (a b c : List Nat) : Prop :=
  (hub::(a++(b++c))).Perm (List.range (m+1)) ∧
  (diffs hub a ++ (diffs hub b ++ diffs hub c)).Perm (List.range' 1 m)
def decreasing (hub : Nat) (a b c : List Nat) : Prop :=
  (diffs hub a).Pairwise (· > ·) ∧ (diffs hub b).Pairwise (· > ·) ∧ (diffs hub c).Pairwise (· > ·)
theorem toOrdered {m bound x:Nat} {a:List Nat}
 (dom:∀i∈a,i≤m) (db:∀i∈diffs x a,0<i ∧ i≤bound) (desc:(diffs x a).Pairwise (· > ·)):
 ordered m bound x a := by
 induction a generalizing x bound with
 | nil => trivial
 | cons v a ih =>
   have hd:=db (delta x v) (List.mem_cons.mpr (Or.inl rfl))
   have p:=List.pairwise_cons.mp desc
   refine ⟨dom v (by simp),hd.1,hd.2,ih (fun i hi=>dom i (by simp [hi])) ?_ p.2⟩
   intro i hi;have q:=db i (List.mem_cons.mpr (Or.inr hi));have j:=p.1 i hi; exact ⟨q.1,by omega⟩
theorem rooted_valid {m:Nat} {a b c:List Nat} (g:graceful m 0 a b c) (o:decreasing 0 a b c) :
 Valid m m 0 0 0 [0] a b c:=by
  obtain ⟨pv,pd⟩:=g
  have dom:∀i∈(a++(b++c)), i≤m:=by
    intro i hi;have e:=List.mem_range.mp (pv.mem_iff.mp (List.mem_cons.mpr (Or.inr hi)));omega
  have length_bounds:∀i∈(diffs 0 a++(diffs 0 b++diffs 0 c)),0<i ∧ i≤m:=by
    intro i hi; obtain ⟨j,hj,e⟩:=List.mem_range'.mp (pd.mem_iff.mp hi);simp at e;omega
  refine ⟨pv.symm.nodup (List.nodup_range _),pd.symm.nodup (List.nodup_range' 1 m),?_,?_,?_,?_,?_⟩
  · exact toOrdered (fun i hi=>dom i (by simp [hi])) (fun i hi=>length_bounds i (by simp [hi])) o.1
  · exact toOrdered (fun i hi=>dom i (by simp [hi])) (fun i hi=>length_bounds i (by simp [hi])) o.2.1
  · exact toOrdered (fun i hi=>dom i (by simp [hi])) (fun i hi=>length_bounds i (by simp [hi])) o.2.2
  · intro i hi h; have mem : i ∈ List.range' 1 m := List.mem_range'.mpr ⟨i-1, by omega, by omega⟩
    simpa only [List.mem_append] using pd.mem_iff.mpr mem
  · have len:=pv.length_eq;simp at len;omega
def off (m d cap h:Nat) (s:List Nat) (v:Nat) := cap=0 ∨ m<v ∨ delta h v≠d ∨ v∈s
instance (m d cap h:Nat) (s:List Nat) (v:Nat) : Decidable (off m d cap h s v):= by unfold off;infer_instance
theorem next_false {m d p h:Nat} {s:List Nat} {k:Nat→Bool}
  (p1:off m d p h s (h+d) ∨ k (h+d)=false) (p2:off m d p h s (h-d) ∨ k (h-d)=false):
  next m d p h s k=false:=by
  by_cases hc:p=0
  · simp [next,hc]
  have no (v:Nat) (hv:off m d p h s v ∨ k v=false) : cand m d h s k v=false:=by
    rcases hv with bad|bad
    · rcases bad with e|e|e|e
      · contradiction
      · have ne:¬v≤m:=by omega
        simp [cand,ne]
      · simp [cand,e]
      · simp [cand,e]
    · simp [cand,bad]
  simp [next,no _ p1,no _ p2]
theorem node_false {m d a b c x y z:Nat} {s:List Nat}
 (p:next m (d+1) a x s (fun v=>scan m d (a-1) b c v y z (v::s))=false)
 (q:next m (d+1) b y s (fun v=>scan m d a (b-1) c x v z (v::s))=false)
 (r:next m (d+1) c z s (fun v=>scan m d a b (c-1) x y v (v::s))=false):
 scan m (d+1) a b c x y z s=false:=by simp only [scan,p,q,r,Bool.false_or]
end Tripod
