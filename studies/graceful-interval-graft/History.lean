import Graft

namespace IntervalGraft.Fixed12
open List

/-- Tripod S(5,3,3), central vertex 0. The endpoint lists use immutable names. -/
def tripod : List Edge :=
 [(0,1),(1,2),(2,3),(3,4),(4,5),(0,6),(6,7),(7,8),(0,9),(9,10),(10,11)]
/-- The other three free trees at the first obstruction order. -/
def fork0 : List Edge := [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(8,9),(9,10),(9,11)]
def fork2 : List Edge := [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9),(6,10),(9,11)]
def fork3 : List Edge := [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(7,9),(8,10),(9,11)]

def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,c => c%16 :: unpack n (c/16)
def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+16*pack xs

theorem unpack_pack {xs : List Nat} (h : ∀ x ∈ xs, x<16) :
    unpack xs.length (pack xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs,y<16 := fun y hy => h y (by simp [hy])
    simp only [List.length_cons,unpack,pack]
    have hm : (x+16*pack xs)%16=x := by omega
    have hd : (x+16*pack xs)/16=pack xs := by omega
    rw [hm,hd,ih ht]

def active (T : List Edge) (xs : List Nat) : List Edge := T.filterMap fun e =>
  let a := xs.indexOf e.1
  let b := xs.indexOf e.2
  if a<xs.length ∧ b<xs.length then some (a,b) else none

/-- Ranks of the active neighbours of vertex v. Only a singleton list represents a new leaf. -/
def attached (T : List Edge) (xs : List Nat) (v : Nat) : List Nat := T.filterMap fun e =>
  let other := if e.1=v then e.2 else if e.2=v then e.1 else 12
  let u := xs.indexOf other
  if u<xs.length then some u else none

def ins : Nat → Nat → List Nat → List Nat
  | 0,v,xs => v::xs
  | _+1,v,[] => [v]
  | g+1,v,x::xs => x::ins g v xs

/-- Actual rank-preserving histories, using the full old/new difference permutations.
    The new vertex is named v and must have precisely one existing neighbour.
    g is its zero-based rank; the old relative order is not changed.
    n records the current order and c packs the vertex IDs in increasing numerical rank. -/
inductive History (T : List Edge) : Nat → Nat → Prop where
  | one (v : Nat) (hv : v<12) : History T 1 v
  | grow {n c g v u : Nat} (prev : History T n c) (vg : v<12) (gapOK : g≤n)
      (fresh : v ∉ unpack n c) (parent : attached T (unpack n c) v=[u])
      (old : (wts (active T (unpack n c))).Perm (ones (n-1)))
      (newW : (wts (graft g 1 u 0 (active T (unpack n c)) [])).Perm (ones n)) :
      History T (n+1) (pack (ins g v (unpack n c)))

def fit (g h u : Nat) : Bool := elen (gap g 1 u,g)==h
def kids (T : List Edge) (n c : Nat) : List Nat :=
  let xs := unpack n c
  let es := active T xs
  (List.range (n+1)).bind fun g =>
    let s := inside g es
    if s.Perm (steps 1 1 s.length) then
      ((List.range 12).filter fun v =>
        !xs.contains v && match attached T xs v with
        | [u] => fit g (1+s.length) u
        | _ => false).map (fun v => pack (ins g v xs))
    else []

theorem child_mem (T : List Edge) {n c g v u : Nat} (hn : 0<n) (vg : v<12) (hg : g≤n)
    (fresh : v ∉ unpack n c) (parent : attached T (unpack n c) v=[u])
    (old : (wts (active T (unpack n c))).Perm (ones (n-1)))
    (newW : (wts (graft g 1 u 0 (active T (unpack n c)) [])).Perm (ones n)) :
    pack (ins g v (unpack n c)) ∈ kids T n c := by
  have nn : n-1+1=n := by omega
  have nw : (wts (graft g 1 u 0 (active T (unpack n c)) [])).Perm (ones (n-1+1)) := nn.symm ▸ newW
  have need := (graft_iff (by decide : 0<1) g u 0 _ [] old (by decide)).mp nw
  have a := need.1
  simp only [Nat.add_zero,Nat.mul_one] at a
  apply List.mem_bind.mpr
  refine ⟨g,List.mem_range.mpr (by omega),?_⟩
  simp only [if_pos need.2]
  apply List.mem_map.mpr
  refine ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr vg,?_⟩,rfl⟩
  simp [fresh,parent,fit,a]

/-- Any over-approximation closed under all transitions proves the obstruction.
    The supplied certificates establish each finite closure from source by reduction. -/
theorem covered (T : List Edge) (tab : Nat→List Nat) (start : ∀ v, v<12 → v∈tab 1)
    (closed : ∀ n, 1≤n → n<12 → ∀ c ∈ tab n, ∀ d ∈ kids T n c, d∈tab (n+1))
    {n c : Nat} (hist : History T n c) (lim : n≤12) : 1≤n ∧ c∈tab n := by
  induction hist with
  | one v hv => exact ⟨by decide,start v hv⟩
  | @grow n c g v u _prev vg hg fresh par old nw ih =>
    obtain ⟨positive,m⟩ := ih (by omega)
    have kid := child_mem T positive vg hg fresh par old nw
    exact ⟨by omega,closed n positive (by omega) c m _ kid⟩

def admissible (T : List Edge) (tab : Nat→List Nat) (n c : Nat) : Bool :=
  (kids T n c).all (fun d => (tab (n+1)).contains d)

theorem closed_of_all (T : List Edge) (tab : Nat→List Nat) (n : Nat)
    (h : (tab n).all (admissible T tab n)=true) :
    ∀ c ∈ tab n, ∀ d ∈ kids T n c, d∈tab (n+1) := by
  intro c hc d hd
  have a := List.all_eq_true.mp h c hc
  have b := List.all_eq_true.mp a d hd
  simpa using b

#print axioms covered
end IntervalGraft.Fixed12
