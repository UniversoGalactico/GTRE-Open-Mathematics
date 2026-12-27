import Graft

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
namespace IntervalGraft.Obstruction
open List
/-! Parent-before-child encoding of a rooted shape; a prefix is a list of numeric
    vertex ranks.  Here none is used only once, for the initial vertex; every
    other parent points to an earlier vertex. -/

def rank (s : List Nat) (i : Nat) : Nat := s[i]?.getD 0
def row : Option Nat → List Nat → Nat → List Edge
  | none,_,_ => []
  | some i,pre,x => [(rank pre i,x)]

def treeEdges : List (Option Nat) → List Nat → List Nat → List Edge
  | p::ps,pre,x::xs => row p pre x ++ treeEdges ps (pre++[x]) xs
  | _,_,_ => []

/-- Use the same decidable-equality instance as the permutation cancellation theorem. -/
def dropChosen (s : List Nat) (x : Nat) := @List.erase Nat instBEqOfDecidableEq s x

def search (yes : List Nat→Bool) :
    List (Option Nat) → List Nat → List Nat → List Nat → Bool
  | [],pre,_,_ => yes pre
  | p::ps,pre,avail,seen => avail.any fun x =>
    let next := seen ++ wts (row p pre x)
    if next.Nodup then search yes ps (pre++[x]) (dropChosen avail x) next else false

/-- If a genuine completion was proposed, search cannot miss it.
    No solver's self-reported absence is trusted. -/
theorem search_complete (yes : List Nat→Bool) (ps : List (Option Nat))
    (pre avail seen xs : List Nat) (hl : xs.length=ps.length) (hp : xs.Perm avail)
    (ok : (seen++wts (treeEdges ps pre xs)).Nodup) (hy : yes (pre++xs)=true) :
    search yes ps pre avail seen=true := by
  induction ps generalizing pre avail seen xs with
  | nil =>
    have e : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst xs; simpa [search] using hy
  | cons p ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨hm,ht⟩ := List.cons_perm_iff_perm_erase.mp hp
      have ok' : ((seen++wts (row p pre x))++wts (treeEdges ps (pre++[x]) xs)).Nodup := by
        simpa only [treeEdges,wts,List.map_append,List.append_assoc] using ok
      have head : (seen++wts (row p pre x)).Nodup := (List.pairwise_append.mp ok').1
      simp only [search,List.any_eq_true]
      refine ⟨x,hm,?_⟩
      rw [if_pos head]
      apply ih _ _ _ xs (by simpa using hl) ht ok'
      simpa using hy

/-- Named order in this file: 0,5,1,3,2,4,6,7,8 of the human-facing example.
    Vertex 4 here (named 2 there) is the designated attachment point. -/
def parents : List (Option Nat) :=
  [none,some 0,some 1,some 1,some 3,some 2,some 0,some 0,some 0]

def base (f : List Nat) := treeEdges parents [] f

/-- A necessary certificate for any r>=2: an alpha cut, OR one of the
    feasible smaller widths, with the required bridge landing inside the gap. -/
def possible (u g : Nat) (same : List Nat) (r : Nat) : Bool :=
  let n := gap g r u
  let h := r+same.length*r
  decide (same.Perm (steps r r same.length)) &&
   decide ((g≤n+h ∧ n+h<g+r) ∨ (g+h≤n ∧ n<g+h+r))

def candidate (f : List Nat) : Bool :=
  let es := base f
  es.any fun e =>
    let g := max e.1 e.2
    let same := inside g es
    (elen e==1) && (same.isEmpty || (List.range 7).any fun j => possible (rank f 4) g same (j+2))

theorem candidate_of_graft {r g v : Nat} (hr : 2≤r) (hv : v<r)
    (f : List Nat) (old : (wts (base f)).Perm (ones 8))
    (bs : List Edge) (block : (wts bs).Perm (ones (r-1)))
    (ok : (wts (graft g r (rank f 4) v (base f) bs)).Perm (ones (8+r))) :
    candidate f = true := by
  have need := (graft_iff (by omega : 0<r) g (rank f 4) v _ bs old block).mp ok
  have hone : 1 ∈ wts (base f) := old.mem_iff.mpr (by decide)
  obtain ⟨e,he,eu⟩ := List.mem_map.mp hone
  have pin := unit_pins_gap hr he eu need.2
  have hg : (inside g (base f)).isEmpty ||
       ((List.range 7).any fun j => possible (rank f 4) g (inside g (base f)) (j+2)) := by
    by_cases h : inside g (base f)=[]
    · simp [h]
    · have atR := steps_start h need.2
      have mem := ((grouped g (base f)).trans old).subset (List.mem_append_left _ atR)
      have bound := (mem_segment r 1 8).mp mem
      apply (Bool.or_eq_true_iff _ _).mpr; right
      apply List.any_eq_true.mpr; refine ⟨r-2,List.mem_range.mpr (by omega),?_⟩
      rw [show r-2+2=r by omega]
      unfold possible
      apply (Bool.and_eq_true_iff _ _).mpr; refine ⟨decide_eq_true need.2,decide_eq_true ?_⟩
      have diff := need.1
      simp only [elen] at diff; split at diff <;> omega
  apply List.any_eq_true.mpr
  refine ⟨e,he,?_⟩
  simp only [eu,beq_self_eq_true,Bool.true_and]; exact pin ▸ hg

/-- Split a full kernel computation by the first two chosen ranks. -/
def tailParents : List (Option Nat) :=
  [some 1,some 1,some 3,some 2,some 0,some 0,some 0]
def entry (x y : Nat) : Bool :=
  search candidate tailParents [x,y] (dropChosen (dropChosen (segment 0 9) x) y) [elen (x,y)]

def entry3 (x y z : Nat) : Bool :=
  let avail := dropChosen (dropChosen (segment 0 9) x) y
  let seen := [elen (x,y)] ++ wts (row (some 1) [x,y] z)
  if seen.Nodup then search candidate [some 1,some 3,some 2,some 0,some 0,some 0]
    ([x,y]++[z]) (dropChosen avail z) seen else false

theorem entry_eq (x y : Nat) :
    entry x y = (dropChosen (dropChosen (segment 0 9) x) y).any (entry3 x y) := rfl

theorem impossible_of_entries
    (closed : ∀ x y, x<9 → y<9 → x≠y → entry x y=false)
    (f : List Nat) (hf : f.Perm (segment 0 9)) (old : (wts (base f)).Perm (ones 8))
    {r g v : Nat} (hr : 2≤r) (hv : v<r) (bs : List Edge)
    (block : (wts bs).Perm (ones (r-1))) :
    ¬ (wts (graft g r (rank f 4) v (base f) bs)).Perm (ones (8+r)) := by
  intro ok
  have hy := candidate_of_graft hr hv f old bs block ok
  have len : f.length=9 := hf.length_eq
  cases f with
  | nil => contradiction
  | cons x fs =>
    cases fs with
    | nil => contradiction
    | cons y xs =>
      have hnum : ∀ t, t∈x::y::xs → t<9 := by
        intro t ht; exact ((mem_segment t 0 9).mp (hf.subset ht)).2
      have hxy : x≠y := by
        have nd : (segment 0 9).Nodup := by decide
        have n' := hf.symm.nodup nd
        have hx := (List.nodup_cons.mp n').1
        intro v; exact hx (by simp [v])
      have hx := hnum x (by simp)
      have yy := hnum y (by simp)
      have h₁ := (List.cons_perm_iff_perm_erase.mp hf).2
      have h₂ := (List.cons_perm_iff_perm_erase.mp h₁).2
      have hn : xs.length=tailParents.length := by
        simp only [List.length_cons] at len; change xs.length=7; omega
      have ndw : (ones 8).Nodup := by decide
      have b := old.symm.nodup ndw
      have seen : ([elen (x,y)]++wts (treeEdges tailParents [x,y] xs)).Nodup := by
        change (wts ([(x,y)]++treeEdges tailParents [x,y] xs)).Nodup at b
        simpa only [wts,List.map_append,List.map_cons,List.map_nil] using b
      have got := search_complete candidate tailParents [x,y] _ _ xs hn h₂ seen hy
      exact Bool.noConfusion ((closed x y hx yy hxy).symm.trans got)



#print axioms impossible_of_entries
end IntervalGraft.Obstruction
