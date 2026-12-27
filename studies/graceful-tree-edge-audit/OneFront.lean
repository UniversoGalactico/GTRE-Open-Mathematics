import TwoFronts
set_option autoImplicit false
namespace Tripod
theorem no_off {d:Nat} {l:List Nat} (h:breaks d false l=0) : ∀v∈l,v<d:=by
 induction l with
 | nil=>simp
 | cons x t ih=>
   by_cases on:d≤x
   · simp [breaks,on] at h;omega
   · have tail:breaks d false t=0:=by simpa [breaks,on] using h
     intro v mem
     rcases List.mem_cons.mp mem with e|e
     · omega
     · exact ih tail _ e
theorem true_min (d:Nat) (p:Bool) (l:List Nat):breaks d true l≤breaks d p l:=by
 cases p
 · rw [off_cost];omega
 · exact Nat.le_refl _
theorem descend_if_unbroken {l:List Nat} (nd:l.Nodup) (h:∀d,breaks d true l=0):
 l.Pairwise (·>·):=by
 induction l with
 | nil=>exact .nil
 | cons x t ih=>
   have unbroken:∀d,breaks d true t=0:=by
     intro d;have e:=h d;have u:=true_min d (decide (d≤x)) t;simp [breaks] at e;omega
   have cut:breaks (x+1) false t=0:=by
     have e:=h (x+1);have neg:¬x+1≤x:=by omega
     simpa [breaks,neg] using e
   refine List.pairwise_cons.mpr ⟨?_,ih (List.nodup_cons.mp nd).2 unbroken⟩
   intro y hy;have lt:=no_off cut y hy;have neq:y≠x:=by intro e;subst y;exact (List.nodup_cons.mp nd).1 hy
   omega
theorem interior_small {m x:Nat} {l:List Nat} (hx:0<x ∧ x≤m) (dom:∀v∈l,0<v ∧ v≤m):
 m∉diffs x l:=by
 induction l generalizing x with
 | nil=>simp [diffs]
 | cons v t ih=>
   have h:=dom v (by simp)
   have ne:m≠delta x v:=by unfold delta;omega
   have tail:=ih h (fun u hu=>dom u (by simp [hu]))
   simp [diffs,ne,tail]
theorem head_on {d m:Nat} {l:List Nat} (le:d≤m) (dom:∀v∈l,0<v ∧ v≤m) (h:m∈diffs 0 l):
 first d (diffs 0 l)=true:=by
 cases l with
 | nil=>simp [diffs] at h
 | cons x t=>
   have tail:=interior_small (l:=t) (dom x (by simp)) (fun v hv=>dom v (by simp [hv]))
   rcases List.mem_cons.mp h with e|e
   · have h':d≤delta 0 x:=by omega
     simp [first,diffs,h']
   · exact (tail e).elim
theorem component_identity (d:Nat) (a b c:List Nat):
 indexed_components d a b c =
 unit (first d (diffs 0 a)||first d (diffs 0 b)||first d (diffs 0 c))+
 breaks d true (diffs 0 a)+breaks d true (diffs 0 b)+breaks d true (diffs 0 c):=by
 unfold indexed_components;simp only [count_arm];omega

theorem one_implies_decreasing {m:Nat} {a b c:List Nat} (hm:0<m) (g:graceful m 0 a b c)
 (one:∀d,indexed_components d a b c≤1):decreasing 0 a b c:=by
 obtain ⟨pv,pe⟩:=g
 have nd:=pv.symm.nodup (List.nodup_range _)
 have nz:0∉a++(b++c):=(List.nodup_cons.mp nd).1
 have domain (v:Nat) (h:v∈a++(b++c)):0<v ∧ v≤m:=by
   have ub:=List.mem_range.mp (pv.mem_iff.mp (List.mem_cons.mpr (Or.inr h)))
   by_cases eq:v=0
   · rw [eq] at h;contradiction
   · omega
 have maxmem:m∈diffs 0 a ∨ m∈diffs 0 b ∨ m∈diffs 0 c:=by
   have p:m∈List.range' 1 m:=(range1 _ _ _).mpr ⟨by omega,by omega⟩
   simpa [List.mem_append] using pe.mem_iff.mpr p
 have bounded (v:Nat) (h:v∈diffs 0 a++(diffs 0 b++diffs 0 c)):v≤m:=by
   have p:=(range1 _ _ _).mp (pe.mem_iff.mp h);omega
 have ed:=pe.symm.nodup (List.nodup_range' 1 m)
 have na:=(ed.sublist (List.sublist_append_left _ _))
 have nbc:=ed.sublist (List.sublist_append_right _ _)
 have nb:=nbc.sublist (List.sublist_append_left _ _)
 have nc:=nbc.sublist (List.sublist_append_right _ _)
 have zeros (d:Nat):breaks d true (diffs 0 a)+breaks d true (diffs 0 b)+breaks d true (diffs 0 c)=0:=by
   by_cases le:d≤m
   · have rootOn:(first d (diffs 0 a)||first d (diffs 0 b)||first d (diffs 0 c))=true:=by
       rcases maxmem with h|h|h
       · have q:=head_on le (fun v hv=>domain v (by simp [hv])) h;simp [q]
       · have q:=head_on le (fun v hv=>domain v (by simp [hv])) h;simp [q]
       · have q:=head_on le (fun v hv=>domain v (by simp [hv])) h;simp [q]
     have lim:=one d;rw [component_identity,rootOn] at lim;change 1+_+_+_≤1 at lim;omega
   · have ba (v) (h:v∈diffs 0 a):v<d:=by have:=bounded v (by simp [h]);omega
     have bb (v) (h:v∈diffs 0 b):v<d:=by have:=bounded v (by simp [h]);omega
     have bc (v) (h:v∈diffs 0 c):v<d:=by have:=bounded v (by simp [h]);omega
     simp [breaks_below ba,breaks_below bb,breaks_below bc]
 exact ⟨descend_if_unbroken na (fun d=>by have:=zeros d;omega),
        descend_if_unbroken nb (fun d=>by have:=zeros d;omega),
        descend_if_unbroken nc (fun d=>by have:=zeros d;omega)⟩
end Tripod

