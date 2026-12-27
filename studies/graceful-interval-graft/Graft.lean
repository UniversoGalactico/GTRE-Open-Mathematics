import Std

/-! A proof about *ordinary* graceful labelings; no bipartition hypothesis.
    Vertex ranks are 0..m, edge lengths 1..m.  Core Lean 4.12 only. -/
namespace IntervalGraft
open List

/-- Arithmetic progression of length n beginning at a. -/
def steps (r : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | a, n+1 => a :: steps r (a+r) n

def shift (r : Nat) (xs : List Nat) := xs.map (·+r)

def wt : List Nat → Nat
  | [] => 0
  | x::xs => x+wt xs

theorem perm_wt {x y : List Nat} (p : x.Perm y) : wt x = wt y := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [wt, ih]
  | swap a b l => simp only [wt]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem wt_shift (r : Nat) (xs : List Nat) :
    wt (shift r xs) = wt xs + xs.length*r := by
  induction xs with
  | nil => simp [wt,shift]
  | cons x xs ih =>
    change x+r+wt (shift r xs) = x+wt xs+(xs.length+1)*r
    rw [ih,Nat.add_mul,Nat.one_mul]; omega

theorem flow_head {a h r : Nat} {s : List Nat}
    (p : (h::s).Perm (a::shift r s)) : h = a + s.length*r := by
  have h₁ := perm_wt p
  simp only [wt,wt_shift] at h₁
  omega

theorem flow_steps {r : Nat} (hr : 0<r) (n : Nat) (a h : Nat) (s : List Nat)
    (len : s.length = n) (p : (h::s).Perm (a::shift r s)) :
    s.Perm (steps r a n) := by
  induction n generalizing a h s with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst s; exact .rfl
  | succ n ih =>
    have head := flow_head p
    rw [len,Nat.succ_mul] at head
    have ne : a ≠ h := by omega
    have ha : a ∈ s := by
      have hh := p.symm.subset (List.mem_cons_self a (shift r s))
      exact (List.mem_cons.mp hh).resolve_left ne
    obtain ⟨xs,ys,es⟩ := List.append_of_mem ha
    let t := xs++ys
    have ps : s.Perm (a::t) := by rw [es]; exact List.perm_middle
    have plen : t.length=n := by
      have le := ps.length_eq
      simp only [List.length_cons] at le
      omega
    have pm := ((ps.map (·+r)).cons a)
    have raw := (List.Perm.swap h a t).trans (((ps.cons h).symm.trans p).trans pm)
    have p' : (a::h::t).Perm (a::(a+r)::shift r t) := by
      simpa only [List.map_cons,shift] using raw
    simpa only [steps] using ps.trans ((ih (a+r) h t plen p'.cons_inv).cons a)

theorem steps_flow (r a n : Nat) :
    ((a+n*r)::steps r a n).Perm (a::shift r (steps r a n)) := by
  induction n generalizing a with
  | zero => simp [steps,shift]
  | succ n ih =>
    have e : a+(n+1)*r=(a+r)+n*r := by rw [Nat.succ_mul]; omega
    rw [e]
    change ((_::a::steps r (a+r) n) : List Nat).Perm
      (a::(a+r)::shift r (steps r (a+r) n))
    exact (List.Perm.swap a _ _).trans ((ih (a+r)).cons a)

/-- A single conserved unit of flow cannot split between residue chains. -/
theorem flow_iff {r : Nat} (hr : 0<r) (a h : Nat) (s : List Nat) :
    (h::s).Perm (a::shift r s) ↔
    h=a+s.length*r ∧ s.Perm (steps r a s.length) := by
  constructor
  · intro p; exact ⟨flow_head p,flow_steps hr s.length a h s rfl p⟩
  · intro ⟨hh,ps⟩
    rw [hh]
    exact (ps.cons _).trans ((steps_flow r a s.length).trans ((ps.map (·+r)).cons a).symm)


/-- consecutive entries a, a+1, ..., a+n-1 -/
def segment (a n : Nat) := steps 1 a n
def ones := segment 1

theorem seg_append (a n k : Nat) :
    segment a n ++ segment (a+n) k = segment a (n+k) := by
  induction n generalizing a with
  | zero => simp [segment,steps]
  | succ n ih =>
    change a :: (segment (a+1) n ++ segment (a+(n+1)) k) =
      segment a (n+1+k)
    rw [show a+(n+1) = a+1+n by omega, ih]
    rw [show n+1+k=(n+k)+1 by omega]
    rfl

theorem shift_segment (r a n : Nat) : shift r (segment a n) = segment (a+r) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (a+r)::shift r (segment (a+1) n) =
      (a+r)::segment (a+r+1) n
    rw [ih,show a+1+r=a+r+1 by omega]

theorem shift_append (r : Nat) (a c : List Nat) :
    shift r (a++c) = shift r a ++ shift r c := by simp [shift]

theorem baseline {r m : Nat} (hr : 0<r) {a c b : List Nat}
    (old : (a++c).Perm (ones m)) (block : b.Perm (ones (r-1))) :
    (b++r::shift r (a++c)).Perm (ones (m+r)) := by
  have sh : (shift r (a++c)).Perm (segment (1+r) m) := by
    have p := old.map (·+r)
    change (shift r (a++c)).Perm (shift r (segment 1 m)) at p
    simpa only [shift_segment] using p
  have p := block.append (sh.cons r)
  change (b++r::shift r (a++c)).Perm (segment 1 (m+r))
  suffices eq : ones (r-1) ++ r::segment (1+r) m = segment 1 (m+r) by
    exact eq ▸ p
  have e : r::segment (1+r) m = segment r (m+1) := by
    rw [Nat.add_comm 1 r]; rfl
  rw [e]
  change segment 1 (r-1) ++ segment r (m+1) = _
  have q := seg_append 1 (r-1) (m+1)
  rw [show 1+(r-1)=r by omega,show r-1+(m+1)=m+r by omega] at q
  exact q

theorem spectra_iff {r m : Nat} (hr : 0<r) {a c b : List Nat}
    (old : (a++c).Perm (ones m)) (block : b.Perm (ones (r-1))) (h : Nat) :
    (b++h::(a++shift r c)).Perm (ones (m+r)) ↔
      h=r+a.length*r ∧ a.Perm (steps r r a.length) := by
  have ref := baseline hr old block
  have eqr : (b++h::(a++shift r c)).Perm (ones (m+r)) ↔
    (b++h::(a++shift r c)).Perm (b++r::shift r (a++c)) :=
    ⟨fun p => p.trans ref.symm, fun p => p.trans ref⟩
  rw [eqr, List.perm_append_left_iff,shift_append]
  change ((h::a)++shift r c).Perm ((r::shift r a)++shift r c) ↔ _
  rw [List.perm_append_right_iff,flow_iff hr]

abbrev Edge := Nat × Nat
def elen (e : Edge) := if e.1 ≤ e.2 then e.2-e.1 else e.1-e.2
def edgeMap (f : Nat→Nat) (e : Edge) : Edge := (f e.1,f e.2)
def gap (g r x : Nat) := if x<g then x else x+r
def crosses (g : Nat) (e : Edge) : Bool := decide
  ((e.1<g ∧ g≤e.2) ∨ (e.2<g ∧ g≤e.1))
def wts (es : List Edge) := es.map elen
def inside (g : Nat) (es : List Edge) := wts (es.filter (fun e => !(crosses g e)))
def outside (g : Nat) (es : List Edge) := wts (es.filter (crosses g))

theorem gap_edge (g r : Nat) (e : Edge) :
    elen (edgeMap (gap g r) e) = if crosses g e then elen e+r else elen e := by
  rcases e with ⟨x,y⟩
  simp only [elen,edgeMap,gap,crosses]
  simp only [decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem translated_edge (g : Nat) (e : Edge) :
    elen (edgeMap (g+·) e) = elen e := by
  rcases e with ⟨x,y⟩; simp only [elen,edgeMap]; split <;> split <;> omega

theorem grouped (g : Nat) (es : List Edge) :
    (inside g es ++ outside g es).Perm (wts es) := by
  have p := (List.filter_append_perm (fun e => !(crosses g e)) es).map elen
  simpa [inside,outside,wts,List.map_append] using p

theorem lifted_groups (g r : Nat) (es : List Edge) :
    (inside g es ++ shift r (outside g es)).Perm (wts (es.map (edgeMap (gap g r)))) := by
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    cases h : crosses g e with
    | false =>
      simpa [inside,outside,wts,h,shift,gap_edge] using ih.cons (elen e)
    | true =>
      have pm := (List.perm_middle (l₁:=inside g es) (l₂:=shift r (outside g es))
        (a:=elen e+r)).trans (ih.cons (elen e+r))
      simpa [inside,outside,wts,h,shift,gap_edge] using pm

/-- Insert the vertices of the second tree into one gap in the first.
    The two distinguished numerical ranks u,v are the bridge endpoints. -/
def graft (g r u v : Nat) (es bs : List Edge) : List Edge :=
  bs.map (edgeMap (g+·)) ++ (gap g r u,g+v)::es.map (edgeMap (gap g r))

/-- Iff for the actual edge multiset, not merely a necessary edge-sum test. -/
theorem graft_iff {r m : Nat} (hr : 0<r) (g u v : Nat) (es bs : List Edge)
    (old : (wts es).Perm (ones m)) (block : (wts bs).Perm (ones (r-1))) :
    (wts (graft g r u v es bs)).Perm (ones (m+r)) ↔
      elen (gap g r u,g+v)=r+(inside g es).length*r ∧
      (inside g es).Perm (steps r r (inside g es).length) := by
  let h := elen (gap g r u,g+v)
  have p := (lifted_groups g r es).cons h
  have b : wts (bs.map (edgeMap (g+·))) = wts bs := by
    simp only [wts,List.map_map,Function.comp_def,translated_edge]
  have shape : wts (graft g r u v es bs) = wts bs ++ h :: wts (es.map (edgeMap (gap g r))) := by
    unfold graft wts; rw [List.map_append]; simp only [List.map_cons]
    change wts (bs.map (edgeMap (g+·))) ++ _ = _; rw [b]; rfl
  rw [shape]
  have pp := p.append_left (wts bs)
  exact Iff.trans ⟨fun q => pp.trans q,fun q => pp.symm.trans q⟩
    (spectra_iff hr ((grouped g es).trans old) block h)


theorem map_gap_lo (a n g r : Nat) (hg : a+n≤g) :
    (segment a n).map (gap g r) = segment a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ha : a < g := by omega
    change gap g r a :: (segment (a+1) n).map (gap g r) = a :: segment (a+1) n
    rw [ih _ (by omega)]; simp [gap,ha]

theorem map_gap_hi (a n g r : Nat) (hg : g≤a) :
    (segment a n).map (gap g r) = segment (a+r) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ha : ¬a < g := by omega
    change gap g r a :: (segment (a+1) n).map (gap g r) = (a+r) :: segment (a+r+1) n
    rw [ih _ (by omega),show a+1+r=a+r+1 by omega]; simp [gap,ha]

theorem shift_left_seg (g a n : Nat) :
    (segment a n).map (g+·) = segment (g+a) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (g+a) :: (segment (a+1) n).map (g+·) = (g+a)::segment (g+a+1) n
    rw [ih,show g+(a+1)=g+a+1 by omega]

/-- No repeated or absent vertex rank is hidden in the edge calculation. -/
theorem vertex_bijection {n r g : Nat} (hg : g≤n) {a b : List Nat}
    (ao : a.Perm (segment 0 n)) (bo : b.Perm (segment 0 r)) :
    ((a.map (gap g r)) ++ (b.map (g+·))).Perm (segment 0 (n+r)) := by
  have decomp := seg_append 0 g (n-g)
  rw [Nat.zero_add,show g+(n-g)=n by omega] at decomp
  have low := ao.map (gap g r)
  rw [←decomp,List.map_append,map_gap_lo _ _ _ _ (by omega),map_gap_hi _ _ _ _ (by omega)] at low
  have bl := bo.map (g+·)
  rw [shift_left_seg,Nat.add_zero] at bl
  have base := low.append bl
  rw [List.append_assoc] at base
  have p := (List.perm_append_comm (l₁:=segment (g+r) (n-g)) (l₂:=segment g r)).append_left (segment 0 g)
  have eq₁ := seg_append g r (n-g)
  have eq₂ := seg_append 0 g (r+(n-g))
  rw [Nat.zero_add,show g+(r+(n-g))=n+r by omega] at eq₂
  simpa only [eq₁,eq₂] using base.trans p

def GracefulRanks (m : Nat) (vs : List Nat) (es : List Edge) : Prop :=
  vs.Perm (segment 0 (m+1)) ∧ (wts es).Perm (ones m)

theorem graceful_graft {r m g : Nat} (hr : 0<r) (hg : g≤m+1)
    (u v : Nat) {av bv : List Nat} {es bs : List Edge}
    (old : GracefulRanks m av es) (block : GracefulRanks (r-1) bv bs) :
    GracefulRanks (m+r) ((av.map (gap g r))++bv.map (g+·)) (graft g r u v es bs) ↔
    elen (gap g r u,g+v)=r+(inside g es).length*r ∧
    (inside g es).Perm (steps r r (inside g es).length) := by
  have vb := block.1
  rw [show r-1+1=r by omega] at vb
  have verts := vertex_bijection hg old.1 vb
  rw [show m+1+r=m+r+1 by omega] at verts
  exact ⟨fun h => (graft_iff hr g u v es bs old.2 block.2).mp h.2,
    fun h => ⟨verts,(graft_iff hr g u v es bs old.2 block.2).mpr h⟩⟩


theorem mem_segment (x a n : Nat) : x ∈ segment a n ↔ a≤x ∧ x<a+n := by
  induction n generalizing a with
  | zero => simp [segment,steps]
  | succ n ih =>
    change x ∈ a::segment (a+1) n ↔ _
    rw [List.mem_cons,ih]; omega

/-- A block wider than every old edge can only be attached across an alpha cut.
    This is *not* an extra hypothesis in the general graft theorem. -/
theorem wide_graft_iff {r m : Nat} (hw : m<r) (g u v : Nat) (es bs : List Edge)
    (old : (wts es).Perm (ones m)) (block : (wts bs).Perm (ones (r-1))) :
    (wts (graft g r u v es bs)).Perm (ones (m+r)) ↔
      inside g es=[] ∧ elen (gap g r u,g+v)=r := by
  rw [graft_iff (by omega : 0<r) g u v es bs old block]
  constructor
  · intro ⟨hh,nums⟩
    have en : inside g es=[] := by
      cases h : inside g es with
      | nil => rfl
      | cons d ds =>
        rw [h,List.length_cons] at nums
        have hm := nums.symm.subset (List.mem_cons_self r (steps r (r+r) ds.length))
        have ha : r ∈ inside g es := by rw [h]; exact hm
        have hc := ((grouped g es).trans old).subset (List.mem_append_left (outside g es) ha)
        have hlim := (mem_segment r 1 m).mp hc
        omega
    exact ⟨en,by simpa [en] using hh⟩
  · rintro ⟨en,hh⟩; simp [en,hh,steps]

/-- If the attachment point on the *inserted* tree may be chosen, some rank
    in a wide block lies exactly r away from any prescribed original rank. -/
theorem wide_partner {r m g u : Nat} (hw : m<r) (hg : g≤m+1) (hu : u≤m) :
    ∃ v, v<r ∧ elen (gap g r u,g+v)=r := by
  by_cases h : u<g
  · refine ⟨u+r-g,by omega,?_⟩
    simp [gap,h,elen]; split <;> omega
  · refine ⟨u-g,by omega,?_⟩
    simp [gap,h,elen]; split <;> omega

/-- Unlimited-width / free tip: existence of this prescribed construction
    is equivalent to the base cut being bipartite, including necessity. -/
theorem wide_free_tip {r m g u : Nat} (hw : m<r) (hg : g≤m+1) (hu : u≤m)
    (es bs : List Edge)
    (old : (wts es).Perm (ones m)) (block : (wts bs).Perm (ones (r-1))) :
    (∃ v, v<r ∧ (wts (graft g r u v es bs)).Perm (ones (m+r))) ↔ inside g es=[] := by
  constructor
  · rintro ⟨v,_,h⟩; exact ((wide_graft_iff hw g u v es bs old block).mp h).1
  · intro h
    obtain ⟨v,hv,hh⟩ := wide_partner hw hg hu
    exact ⟨v,hv,(wide_graft_iff hw g u v es bs old block).mpr ⟨h,hh⟩⟩


theorem steps_lb {r a n x : Nat} (hx : x ∈ steps r a n) : a≤x := by
  induction n generalizing a with
  | zero => simp [steps] at hx
  | succ n ih =>
    rw [steps,List.mem_cons] at hx
    rcases hx with e | h
    · omega
    · have := ih h; omega

theorem steps_start {s : List Nat} {r : Nat} (hs : s≠[])
    (p : s.Perm (steps r r s.length)) : r∈s := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    apply p.mem_iff.mpr
    rw [List.length_cons,steps]; simp

theorem unique_block_width {s : List Nat} {r t : Nat} (hs : s≠[])
    (pr : s.Perm (steps r r s.length)) (pt : s.Perm (steps t t s.length)) : r=t := by
  have a := steps_lb (pt.subset (steps_start hs pr))
  have b := steps_lb (pr.subset (steps_start hs pt))
  omega

theorem length_from_inside {g : Nat} {e : Edge} {es : List Edge} (he : e∈es)
    (hc : crosses g e=false) : elen e ∈ inside g es := by
  apply List.mem_map.mpr
  exact ⟨e,List.mem_filter.mpr ⟨he,by simp [hc]⟩,rfl⟩

/-- For any block of at least two vertices, the old unit edge determines the
    UNIQUE gap, independent of the block size, topology, or attachment roots. -/
theorem unit_pins_gap {r g : Nat} (hr : 2≤r) {es : List Edge} {e : Edge}
    (he : e∈es) (hu : elen e=1)
    (ps : (inside g es).Perm (steps r r (inside g es).length)) : g=max e.1 e.2 := by
  have cross : crosses g e=true := by
    cases h : crosses g e with
    | true => rfl
    | false =>
      have hb := steps_lb (ps.subset (length_from_inside he h))
      omega
  rcases e with ⟨a,b⟩
  simp only [crosses,decide_eq_true_eq] at cross
  simp only [elen] at hu
  rcases cross with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [Nat.max_eq_right (by omega : a≤b)]; split at hu <;> omega
  · rw [Nat.max_eq_left (by omega : b≤a)]; split at hu <;> omega


def clearance (g u : Nat) := if u<g then g-u else u-g+1
theorem ray_tip (g u r : Nat) (hr : 0<r) :
    (∃ v, v<r ∧ elen (gap g r u,g+v)=r) ↔ clearance g u≤r := by
  by_cases h : u<g
  · simp only [clearance,gap,if_pos h,elen]
    constructor
    · rintro ⟨v,_hv,hh⟩; split at hh <;> omega
    · intro hh; exact ⟨u+r-g,by omega,by split <;> omega⟩
  · simp only [clearance,gap,if_neg h,elen]
    constructor
    · rintro ⟨v,hv,hh⟩; split at hh <;> omega
    · intro hh; exact ⟨u-g,by omega,by split <;> omega⟩

theorem alpha_ray {r m g u : Nat} (hr : 0<r)
    (es bs : List Edge) (old : (wts es).Perm (ones m)) (block : (wts bs).Perm (ones (r-1)))
    (ha : inside g es=[]) :
    (∃ v, v<r ∧ (wts (graft g r u v es bs)).Perm (ones (m+r))) ↔ clearance g u≤r := by
  rw [←ray_tip g u r hr]
  constructor
  · rintro ⟨v,hv,p⟩
    have h := ((graft_iff hr g u v es bs old block).mp p).1
    exact ⟨v,hv,by simpa [ha] using h⟩
  · rintro ⟨v,hv,hd⟩
    exact ⟨v,hv,(graft_iff hr g u v es bs old block).mpr (by simp [ha,hd,steps])⟩

/-- An existing zero or maximum can carry a path of every length: add the new
    maximum at a zero tip, then the new zero at a maximum tip, and alternate. -/
structure Layout where
  verts : List Nat
  edges : List Edge

def stepPath (low : Bool) (m : Nat) (d : Layout) : Layout :=
  if low then ⟨d.verts++[m+1],d.edges++[(0,m+1)]⟩
  else ⟨0::shift 1 d.verts,(m+1,0)::d.edges.map (edgeMap (1+·))⟩

theorem new_last (a n : Nat) : segment a n ++ [a+n] = segment a (n+1) := by
  exact seg_append a n 1

theorem step_path_ok (mode : Bool) (m : Nat) (d : Layout)
    (h : GracefulRanks m d.verts d.edges) :
    GracefulRanks (m+1) (stepPath mode m d).verts (stepPath mode m d).edges := by
  rcases h with ⟨hv,he⟩
  cases mode with
  | true =>
    constructor
    · change (d.verts++[m+1]).Perm (segment 0 (m+1+1))
      have p := hv.append_right [m+1]
      simpa only [←new_last,Nat.zero_add] using p
    · change (wts (d.edges++[(0,m+1)])).Perm (ones (m+1))
      have p := he.append_right [m+1]
      simp only [wts,List.map_append,List.map_cons,List.map_nil]
      change (wts d.edges ++ [m+1]).Perm (segment 1 (m+1))
      have eq := new_last 1 m
      rw [Nat.add_comm 1 m] at eq
      rw [←eq]; exact p
  | false =>
    constructor
    · have p := hv.map (·+1)
      change (shift 1 d.verts).Perm (shift 1 (segment 0 (m+1))) at p
      rw [shift_segment] at p
      exact p.cons 0
    · have p : wts (d.edges.map (edgeMap (1+·))) = wts d.edges := by
        simp only [wts,List.map_map,Function.comp_def,translated_edge]
      change ((m+1)::wts (d.edges.map (edgeMap (1+·)))).Perm (ones (m+1))
      rw [p]
      have q := (he.cons (m+1)).trans (List.perm_append_singleton (m+1) (ones m)).symm
      have eq := new_last 1 m
      rw [Nat.add_comm 1 m] at eq
      change ((m+1)::wts d.edges).Perm (segment 1 (m+1))
      rw [←eq]; exact q

def pathFamily (mode : Bool) (m : Nat) (d : Layout) : Nat→Layout
  | 0 => d
  | k+1 => pathFamily (!mode) (m+1) (stepPath mode m d) k

theorem all_path_lengths (mode : Bool) (m : Nat) (d : Layout) (k : Nat)
    (old : GracefulRanks m d.verts d.edges) :
    GracefulRanks (m+k) (pathFamily mode m d k).verts (pathFamily mode m d k).edges := by
  induction k generalizing mode m d with
  | zero => simpa only [pathFamily,Nat.add_zero] using old
  | succ k ih =>
    rw [show m+(k+1)=(m+1)+k by omega]
    exact ih _ _ _ (step_path_ok mode m d old)

#print axioms alpha_ray
#print axioms all_path_lengths

#print axioms unique_block_width
#print axioms unit_pins_gap

#print axioms wide_free_tip

#print axioms graceful_graft
#print axioms flow_iff

end IntervalGraft
