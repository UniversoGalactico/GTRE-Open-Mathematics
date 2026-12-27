import Std
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace Tripod
def delta (x y : Nat) : Nat := (x-y)+(y-x)
def cand (m d h : Nat) (seen : List Nat) (cont : Nat → Bool) (v : Nat) : Bool :=
  decide (v ≤ m ∧ delta h v = d ∧ v ∉ seen) && cont v
def next (m d cap h : Nat) (seen : List Nat) (cont : Nat → Bool) : Bool :=
  cap != 0 && (cand m d h seen cont (h+d) || cand m d h seen cont (h-d))
def scan (m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, a,b,c,_,_,_,_ => a+b+c == 0
  | d+1,a,b,c,x,y,z,s =>
      next m (d+1) a x s (fun v => scan m d (a-1) b c v y z (v::s)) ||
      next m (d+1) b y s (fun v => scan m d a (b-1) c x v z (v::s)) ||
      next m (d+1) c z s (fun v => scan m d a b (c-1) x y v (v::s))

-- Lists are successive vertex labels on each arm, starting immediately after its tip x.
def diffs (x : Nat) : List Nat → List Nat
  | [] => []
  | v::t => delta x v :: diffs v t
def ordered (m bound x : Nat) : List Nat → Prop
  | [] => True
  | v::t => v≤m ∧ 0<delta x v ∧ delta x v≤bound ∧ ordered m (delta x v-1) v t
def cover (d x y z : Nat) (a b c : List Nat) := ∀i, 0<i → i≤d →
  i∈diffs x a ∨ i∈diffs y b ∨ i∈diffs z c
def clean (s a b c : List Nat) := (s ++ (a ++ (b ++ c))).Nodup
theorem diffBound {m d x i:Nat} {l:List Nat} (h:ordered m d x l) (hi:i∈diffs x l) : i≤d := by
  induction l generalizing d x with
  | nil => simp [diffs] at hi
  | cons v t ih =>
    obtain ⟨_,_,hv,ht⟩:=h
    rcases List.mem_cons.mp hi with e|e
    · omega
    · have := ih ht e; omega

theorem loosen {m d e x:Nat} {l:List Nat} (h:ordered m d x l) (le:d≤e) : ordered m e x l := by
  cases l with
  | nil=>trivial
  | cons v t=>exact ⟨h.1,h.2.1,Nat.le_trans h.2.2.1 le,h.2.2.2⟩
theorem shrink {m d x:Nat} {l:List Nat} (h:ordered m (d+1) x l) (miss:d+1∉diffs x l) : ordered m d x l := by
  cases l with
  | nil=>trivial
  | cons v t=>
    have ne:delta x v≠d+1:=by intro e;apply miss;exact List.mem_cons.mpr (Or.inl e.symm)
    exact ⟨h.1,h.2.1,by have:=h.2.2.1;omega,h.2.2.2⟩
theorem top {m d x:Nat} {l:List Nat} (h:ordered m (d+1) x l) (mem:d+1∈diffs x l) :
    ∃v t,l=v::t ∧ delta x v=d+1:=by
  cases l with
  | nil=>simp [diffs] at mem
  | cons v t=>
    refine ⟨v,t,rfl,?_⟩
    rcases List.mem_cons.mp mem with e|e
    · exact e.symm
    · have:=diffBound h.2.2.2 e;have:=h.2.2.1;omega
theorem next_true {m d h cap v:Nat} {s:List Nat} {k:Nat→Bool} (hn:cap≠0) (hv:v≤m)
    (hd:delta h v=d) (hf:v∉s) (hk:k v=true) : next m d cap h s k=true:=by
  have eq:v=h+d ∨ v=h-d:=by unfold delta at hd;omega
  have cv:cand m d h s k v=true:=by simp [cand,hv,hd,hf,hk]
  rcases eq with e|e <;> rw [e] at cv <;> simp [next,hn,cv]
-- A tree cannot re-use the top length. It suffices to posit unique edge lengths (Nodup).
def uniqueDiffs (x y z:Nat) (a b c:List Nat) := (diffs x a ++ (diffs y b ++ diffs z c)).Nodup
end Tripod
