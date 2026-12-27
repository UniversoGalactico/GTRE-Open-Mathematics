import Audit
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Tripod
/-- Alternating extremes inside [0,N] with the single skipped high value N-s. -/
def zig (N s i:Nat) := if i%2=0 then i/2 else N-i/2-(if i/2<s then 0 else 1)
def weight (N s i:Nat) := if i≤2*s then N+1-i else N-i
theorem zig_zero (N s:Nat) : zig N s 0=0:=by simp [zig]
theorem zig_edge {N s i:Nat} (h:0<i) (le:i<N) (gap:2*s<N):
 delta (zig N s (i-1)) (zig N s i)=weight N s i:=by
  simp only [zig,weight,delta];split <;> split <;> split <;> (repeat' split) <;> omega
theorem zig_hit {N s v:Nat} (h:N>0) (gap:2*s<N) (le:v≤N) (ne:v≠N-s):
 ∃i,i<N ∧ zig N s i=v:=by
  by_cases low:2*v<N
  · exact ⟨2*v,low,by simp [zig]⟩
  by_cases above:N-s<v
  · refine ⟨2*(N-v)+1,by omega,?_⟩;simp only [zig];split <;> (repeat' split) <;> omega
  · refine ⟨2*(N-1-v)+1,by omega,?_⟩;simp only [zig];split <;> (repeat' split) <;> omega
theorem wt_hit {N s w:Nat} (gap:2*s<N) (pos:0<w) (le:w≤N) (ne:w≠N-2*s):
 ∃i,0<i ∧ i<N ∧ weight N s i=w:=by
  by_cases above:N-2*s<w
  · exact ⟨N+1-w,by omega,by omega,by simp only [weight];split <;> omega⟩
  · exact ⟨N-w,by omega,by omega,by simp only [weight];split <;> omega⟩
theorem mapped_diffs (f:Nat→Nat) (start k:Nat):
 diffs (f start) ((List.range' (start+1) k).map f) =
 (List.range' (start+1) k).map (fun i=>delta (f (i-1)) (f i)):=by
 induction k generalizing start with
 | zero => rfl
 | succ k ih =>
   simp only [List.range'_succ,List.map_cons,diffs,ih,Nat.add_sub_cancel]
theorem range1 (lo length i:Nat): i∈List.range' lo length ↔ lo≤i ∧ i<lo+length:=by
  rw [List.mem_range'];constructor
  · rintro ⟨j,h,e⟩;omega
  · rintro ⟨h,e⟩;exact ⟨i-lo,by omega,by omega⟩
theorem range_lt (lo k:Nat):(List.range' lo k).Pairwise (· < ·):=by
 induction k generalizing lo with
 | zero => exact .nil
 | succ k ih =>
   rw [List.range'_succ,List.pairwise_cons]
   exact ⟨fun a h=>by have w:=(range1 _ _ _).mp h;omega,ih _⟩
def arm (N s:Nat):= (List.range' 1 (N-1)).map (zig N s)
theorem arm_length (N s:Nat):(arm N s).length=N-1:=by simp [arm]
theorem arm_diffs {N s:Nat} (gap:2*s<N): diffs 0 (arm N s) =
 (List.range' 1 (N-1)).map (weight N s):=by
 unfold arm
 have e:=mapped_diffs (zig N s) 0 (N-1)
 rw [zig_zero] at e
 rw [e]
 apply List.map_congr_left
 intro i h;have hi:=(range1 _ _ _).mp h;exact zig_edge (by omega) (by omega) gap
theorem arm_descend {N s:Nat} (gap:2*s<N):
  (diffs 0 (arm N s)).Pairwise (·>·):=by
  rw [arm_diffs gap,List.pairwise_map]
  have monotone (i j:Nat) (hi:i∈List.range' 1 (N-1)) (hj:j∈List.range' 1 (N-1)) (ij:i<j):weight N s j<weight N s i:=by
    have x:=(range1 _ _ _).mp hi;have y:=(range1 _ _ _).mp hj
    simp only [weight];split <;> split <;> omega
  exact List.Pairwise.imp_of_mem (fun hi hj ij=>monotone _ _ hi hj ij) (range_lt _ _)
-- Equal-length surjection to a list without repeats is a permutation.
theorem perm_onto {xs ys:List Nat} (nd:ys.Nodup) (len:xs.length=ys.length) (onto:∀v∈ys,v∈xs):
 xs.Perm ys:=by
 induction ys generalizing xs with
 | nil => have z:xs=[]:=List.eq_nil_of_length_eq_zero len;rw [z]
 | cons y ys ih =>
   have hy:=onto y (by simp);obtain ⟨a,b,rfl⟩:=List.append_of_mem hy
   have hnd:=List.nodup_cons.mp nd
   have small:(a++b).Perm ys:=by
     apply ih hnd.2
     · simp at len ⊢;omega
     · intro v hv
       have inc:=onto v (by simp [hv])
       have neq:v≠y:=by intro e;subst v;exact hnd.1 hv
       simpa [neq,List.mem_append,List.mem_cons] using inc
   exact (List.perm_middle (a:=y) (l₁:=a) (l₂:=b)).trans (small.cons y)
/-- Positive construction: two whole congruence classes satisfy BOTH restrictions.
    The two short arms take differences a,b,c; the long arm takes [1,N] except c. -/
theorem zig_tripod {N s a b c:Nat} (gap:2*s<N) (cn:c=N-2*s)
    (short:(a=N+1 ∧ b=N+2) ∨ (a=N+2 ∧ b=N+1)) (tip:b-c=N-s):
    graceful (N+2) 0 [a] [b,b-c] (arm N s) ∧ decreasing 0 [a] [b,b-c] (arm N s):=by
  have bpos:0<b:=by rcases short with h|h <;> omega
  have cpos:0<c:=by omega
  have cb:c<b:=by rcases short with h|h <;> omega
  have E:diffs 0 [b,b-c]=[b,c]:=by
    have u:delta b (b-c)=c:=by unfold delta;omega
    have w:delta 0 b=b:=by simp [delta]
    simp only [diffs,u,w]
  have A:diffs 0 [a]=[a]:=by simp [diffs,delta]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply perm_onto (List.nodup_range _)
    · simp [arm];omega
    intro v hv;have rv:=List.mem_range.mp hv
    by_cases p:v=0 ∨ v=a ∨ v=b ∨ v=b-c
    · rcases p with h|h|h|h <;> simp [h]
    have small:v≤N:=by rcases short with h|h <;> omega
    have ⟨i,h,eq⟩:=zig_hit (by omega) gap small (by omega)
    have ip:0<i:=by
      by_cases ii:i=0
      · rw [ii,zig_zero] at eq;omega
      · omega
    have im:i∈List.range' 1 (N-1):=(range1 _ _ _).mpr ⟨by omega,by omega⟩
    have hit:v∈arm N s:=List.mem_map.mpr ⟨i,im,eq⟩
    simp [hit]
  · rw [E,A,arm_diffs gap]
    apply perm_onto (List.nodup_range' 1 (N+2))
    · simp;omega
    intro v hv;have rr:=(range1 _ _ _).mp hv
    by_cases p:v=a ∨ v=b ∨ v=c
    · rcases p with h|h|h <;> simp [h]
    have vv:v≤N:=by rcases short with h|h <;> omega
    obtain ⟨i,ip,il,eq⟩:=wt_hit gap (by omega) vv (by omega)
    have im:i∈List.range' 1 (N-1):=(range1 _ _ _).mpr ⟨by omega,by omega⟩
    have hit:v∈(List.range' 1 (N-1)).map (weight N s):= List.mem_map.mpr ⟨i,im,eq⟩
    simp [hit]
  · unfold decreasing;rw [E,A];exact ⟨by simp,by simp [cb],arm_descend gap⟩

theorem two_thirds (m:Nat) (hm:4≤m) (modulus:m%3≠2) :
 ∃ A B C:List Nat,A.length=1 ∧ B.length=2 ∧ C.length=m-3 ∧ graceful m 0 A B C ∧ decreasing 0 A B C:=by
  let q:=m/3
  by_cases r:m%3=0
  · have : m=3*q:=by dsimp [q];omega
    have el:=zig_tripod (N:=m-2) (s:=q-1) (a:=m) (b:=m-1) (c:=q) (by omega) (by omega)
      (Or.inr ⟨by omega,by omega⟩) (by omega)
    have h:(m-2)+2=m:=by omega
    rw [h] at el
    exact ⟨[m],[m-1,m-1-q],arm (m-2) (q-1),rfl,rfl,by rw [arm_length];omega,el⟩
  · have relation:m=3*q+1:=by dsimp [q];omega
    have el:=zig_tripod (N:=m-2) (s:=q-1) (a:=m-1) (b:=m) (c:=q+1) (by omega) (by omega)
      (Or.inl ⟨by omega,by omega⟩) (by omega)
    have h:(m-2)+2=m:=by omega
    rw [h] at el
    exact ⟨[m-1],[m,m-(q+1)],arm (m-2) (q-1),rfl,rfl,by rw [arm_length];omega,el⟩
#print axioms two_thirds
end Tripod


