import Family
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Tripod
-- Number of *detached* runs of strong edges on a rooted path; 'prev' denotes
-- whether the preceding edge was present (true initially for the root).
def breaks (d:Nat) (prev:Bool) : List Nat→Nat
 | [] => 0
 | u::r => (if !prev && decide (d≤u) then 1 else 0)+breaks d (decide (d≤u)) r
theorem breaks_below {d:Nat} {l:List Nat} (h:∀x∈l,x<d) (p:Bool) : breaks d p l=0:=by
 induction l generalizing p with
 | nil=>rfl
 | cons x t ih=>
   have hn:¬d≤x:=by have := h x (by simp);omega
   simp [breaks,hn,ih (fun u hu=>h u (by simp [hu]))]
theorem ordered_break {m d x cutoff:Nat} {a:List Nat} (h:ordered m d x a):
 breaks cutoff true (diffs x a)=0:=by
 induction a generalizing x d with
 | nil=>rfl
 | cons v t ih=>
   by_cases hi:cutoff≤delta x v
   · simp [diffs,breaks,hi,ih h.2.2.2]
   · have none:∀i∈diffs v t,i<cutoff:=by intro i mem;have :=diffBound h.2.2.2 mem;omega
     simp [diffs,breaks,hi,breaks_below none]

def qsize (k:Nat):Nat:=3*k+2
def vpath : Nat→List Nat
 | 0=>[0,1]
 | k+1=>(qsize k+1)::0::(qsize k+2)::(vpath k).map (fun x=>qsize k-x)
def qedges : Nat→List Nat
 | 0=>[1]
 | k+1=>(qsize k+1)::(qsize k+2)::qsize k::qedges k
def internal : List Nat→List Nat | []=>[] | h::t=>diffs h t
theorem qs (k:Nat):qsize (k+1)=qsize k+3:=by simp [qsize,Nat.mul_add]
theorem qlen (k:Nat):(vpath k).length=qsize k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp [vpath,qs,ih]
theorem vperm (k:Nat): (vpath k).Perm (List.range (qsize k)):=by
 induction k with
 | zero=>decide
 | succ k ih=>
   apply perm_onto (List.nodup_range _)
   · simp [qlen]
   intro v hv;have lim:=List.mem_range.mp hv
   rw [qs] at lim
   by_cases e:v=qsize k+1 ∨ v=0 ∨ v=qsize k+2
   · rcases e with e|e|e <;> simp [vpath,e]
   have w:qsize k-v∈List.range (qsize k):=List.mem_range.mpr (by omega)
   have inc:=ih.mem_iff.mpr w
   have mem:v∈(vpath k).map (fun x=>qsize k-x):=List.mem_map.mpr ⟨_,inc,by omega⟩
   simp [vpath,mem]
theorem qbounds {k i:Nat} (h:i∈vpath k): i<qsize k:=List.mem_range.mp ((vperm k).mem_iff.mp h)
theorem firstq (k:Nat):∃t,vpath k=(qsize k-2)::t:=by
 cases k with
 | zero=>exact ⟨[1],rfl⟩
 | succ k=>rw [vpath,qs]; exact ⟨0::(qsize k+2)::(vpath k).map (fun x=>qsize k-x),by simp⟩
theorem trans_diffs (t:List Nat) (x K:Nat): diffs (K+x) (t.map (K+·))=diffs x t:=by
 induction t generalizing x with
 | nil=>rfl
 | cons v t ih=>
   have val:delta (K+x) (K+v)=delta x v:=by unfold delta;omega
   simp only [List.map_cons,diffs,ih,val]
theorem reverse_diffs (t:List Nat) (x K:Nat) (xx:x≤K) (bounds:∀u∈t,u≤K):
 diffs (K-x) (t.map (fun u=>K-u))=diffs x t:=by
 induction t generalizing x with
 | nil=>rfl
 | cons v t ih=>
   have vx:=bounds v (by simp)
   have a:delta (K-x) (K-v)=delta x v:=by unfold delta;omega
   simp only [List.map_cons,diffs,a,ih v vx (fun u h=>bounds u (by simp [h]))]
theorem calc_edges (k:Nat): internal (vpath k)=qedges k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   obtain ⟨t,eq⟩:=firstq k
   have gt:2≤qsize k:=by simp [qsize]
   have hv:∀v∈t,v≤qsize k:=by
     intro v h
     have m:v∈vpath k:=by rw [eq];simp [h]
     exact Nat.le_of_lt (qbounds m)
   have e:qsize k-(qsize k-2)=2:=by omega
   have e1:delta (qsize k+1) 0=qsize k+1:=by simp [delta]
   have e2:delta 0 (qsize k+2)=qsize k+2:=by simp [delta]
   have e3:delta (qsize k+2) (qsize k-(qsize k-2))=qsize k:=by unfold delta;omega
   rw [eq] at ih;change diffs (qsize k-2) t=qedges k at ih
   simp only [vpath,eq,List.map_cons,internal,diffs,e1,e2,e3,qedges]
   rw [reverse_diffs _ _ _ (by omega) hv,ih]
theorem edges_perm (k:Nat):(qedges k).Perm (List.range' 1 (qsize k-1)):=by
 induction k with
 | zero=>decide
 | succ k ih=>
   apply perm_onto (List.nodup_range' 1 _)
   · have len:=ih.length_eq
     simp [qedges,qs,List.length_range'] at *
     have ge:2≤qsize k:=by simp [qsize]
     omega
   intro v hv; have bound:=(range1 _ _ _).mp hv;rw [qs] at bound
   by_cases e:v=qsize k+1 ∨ v=qsize k+2 ∨ v=qsize k
   · rcases e with e|e|e <;> simp [qedges,e]
   have inc:v∈List.range' 1 (qsize k-1):=(range1 _ _ _).mpr ⟨by omega,by omega⟩
   have p:=ih.mem_iff.mpr inc;simp [qedges,p]
theorem qpeak (k d:Nat):breaks d true (qedges k)≤1:=by
 induction k with
 | zero=>simp [qedges,breaks]
 | succ k ih=>
   by_cases lo:d≤qsize k
   · have p:d≤qsize k+1:=by omega
     have q:d≤qsize k+2:=by omega
     simpa [qedges,breaks,p,q,lo] using ih
   · have below:∀u∈qedges k,u<d:=by
       intro u mem;have b:=(range1 _ _ _).mp ((edges_perm k).mem_iff.mp mem);omega
     by_cases p:d≤qsize k+1 <;> by_cases q:d≤qsize k+2 <;> simp [qedges,breaks,lo,p,q,breaks_below below]
def twoFronts (a b c:List Nat):Prop:=∀d,breaks d true (diffs 0 a)+breaks d true (diffs 0 b)+breaks d true (diffs 0 c)≤1
theorem third_case (k:Nat):
 let r:=qsize k
 let a:=[r+3]; let b:=[r+2,1]; let c:=(vpath k).map (2+·)
 graceful (r+3) 0 a b c ∧ twoFronts a b c:=by
 dsimp only
 let r:=qsize k
 have ge:2≤r:=by simp [r,qsize]
 have A:diffs 0 [r+3]=[r+3]:=by simp [diffs,delta]
 have B:diffs 0 [r+2,1]=[r+2,r+1]:=by
   have x:delta (r+2) 1=r+1:=by unfold delta;omega
   have y:delta 0 (r+2)=r+2:=by simp [delta]
   simp only [diffs,x,y]
 have C:diffs 0 ((vpath k).map (2+·))=r::qedges k:=by
   obtain ⟨t,eq⟩:=firstq k
   have h:=calc_edges k;rw [eq] at h;change diffs (r-2) t=qedges k at h
   have val:delta 0 (2+(r-2))=r:=by unfold delta;omega
   rw [eq];simp only [List.map_cons,diffs,val,trans_diffs,h]
 change graceful (r+3) 0 [r+3] [r+2,1] ((vpath k).map (2+·)) ∧ _
 refine ⟨⟨?_,?_⟩,?_⟩
 · apply perm_onto (List.nodup_range _)
   · simp [qlen,r] <;> omega
   intro v hv;have bound:=List.mem_range.mp hv
   by_cases e:v=0 ∨ v=1 ∨ v=r+2 ∨ v=r+3
   · rcases e with e|e|e|e <;> simp [e]
   have i:v-2∈List.range r:=List.mem_range.mpr (by omega)
   have h: v∈(vpath k).map (2+·):=List.mem_map.mpr ⟨_,(vperm k).mem_iff.mpr i,by omega⟩
   simp [h]
 · rw [A,B,C];apply perm_onto (List.nodup_range' 1 _)
   · have len:=(edges_perm k).length_eq
     simp at len ⊢
     change (qedges k).length=r-1 at len
     omega
   intro v hv;have bound:=(range1 _ _ _).mp hv
   by_cases e:v=r+3 ∨ v=r+2 ∨ v=r+1 ∨ v=r
   · rcases e with e|e|e|e <;> simp [e]
   have i:v∈List.range' 1 (r-1):=(range1 _ _ _).mpr ⟨by omega,by omega⟩
   have h: v∈qedges k:=(edges_perm k).mem_iff.mpr i;simp [h]
 · intro d;rw [A,B,C]
   have dq:=qpeak k d
   by_cases p:d≤r
   · have p1:d≤r+1:=by omega
     have p2:d≤r+2:=by omega
     simpa [breaks,p,p1,p2] using dq
   · have below:∀u∈qedges k,u<d:=by
       intro u mem;have v:=(range1 _ _ _).mp ((edges_perm k).mem_iff.mp mem);change u<d;dsimp [r] at p;omega
     by_cases p1:d≤r+1 <;> by_cases p2:d≤r+2 <;> simp [breaks,p,p1,p2,breaks_below below] <;> omega

theorem all_two_fronts (m:Nat) (hm:4≤m):
 ∃ a b c:List Nat,a.length=1 ∧ b.length=2 ∧ c.length=m-3 ∧ graceful m 0 a b c ∧ twoFronts a b c:=by
 by_cases hh:m%3=2
 · let k:=(m-5)/3
   have eq:qsize k+3=m:=by dsimp [qsize,k];omega
   have t:=third_case k;dsimp only at t
   exact ⟨[qsize k+3],[qsize k+2,1],(vpath k).map (2+·),rfl,rfl,by simp [qlen];omega,by rw [←eq];exact t⟩
 · obtain ⟨a,b,c,la,lb,lc,g,o⟩:=two_thirds m hm hh
   have h:=rooted_valid g o
   exact ⟨a,b,c,la,lb,lc,g,fun d=>by simp [ordered_break (cutoff:=d) h.oa,ordered_break (cutoff:=d) h.ob,ordered_break (cutoff:=d) h.oc]⟩
-- Literal component count on the indexed tripod: at a nonroot arm vertex
-- either its incoming or its outgoing edge must be selected to count that vertex.
def unit (p:Bool):Nat:=if p then 1 else 0
def first (d:Nat) : List Nat→Bool | []=>false | x::_=>decide (d≤x)
def touched (d:Nat) : List Nat→Nat
 | []=>0
 | x::t=>unit (decide (d≤x) || first d t)+touched d t
def selected (d:Nat) : List Nat→Nat
 | []=>0
 | x::t=>unit (decide (d≤x))+selected d t
theorem off_cost (d:Nat) (t:List Nat):
 breaks d false t=unit (first d t)+breaks d true t:=by
 cases t with
 | nil=>rfl
 | cons x t=>by_cases h:d≤x <;> simp [first,breaks,unit,h]
theorem count_arm (d:Nat) (t:List Nat):
 touched d t=selected d t+breaks d true t:=by
 induction t with
 | nil=>rfl
 | cons x t ih=>
   by_cases on:d≤x
   · simp [touched,selected,breaks,unit,on,ih];omega
   · have eq:=off_cost d t
     simp [touched,selected,breaks,on,ih,unit] at *;omega
def indexed_components (d:Nat) (a b c:List Nat):Nat:=
 let x:=diffs 0 a; let y:=diffs 0 b; let z:=diffs 0 c
 let root:=unit (first d x || first d y || first d z)
 (root+touched d x+touched d y+touched d z)-(selected d x+selected d y+selected d z)
theorem physical_bound {a b c:List Nat} (h:twoFronts a b c) (d:Nat):
 indexed_components d a b c≤2:=by
 unfold indexed_components; simp only [count_arm]
 have cap:=h d
 have un (p:Bool):unit p≤1:=by cases p<;>decide
 have:=un (first d (diffs 0 a)||first d (diffs 0 b)||first d (diffs 0 c));omega
theorem all_two_components (m:Nat) (hm:4≤m):
 ∃a b c:List Nat,a.length=1 ∧ b.length=2 ∧ c.length=m-3 ∧ graceful m 0 a b c ∧ ∀d,indexed_components d a b c≤2:=by
 obtain ⟨a,b,c,la,lb,lc,g,bound⟩:=all_two_fronts m hm
 exact ⟨a,b,c,la,lb,lc,g,fun d=>physical_bound bound d⟩
#print axioms all_two_fronts
#print axioms all_two_components
end Tripod



