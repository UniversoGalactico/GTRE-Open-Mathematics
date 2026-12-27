import Std

/- A labelled double star: the labels of its two centers, then the lists
   of labels of their respective leaves. Lists enumerate distinguished
   leaves; permutation, never list order, defines a block or gracefulness. -/
namespace ResearchForge.DoubleStar
open List
def dist (a b : Nat) : Nat := if a ≤ b then b-a else a-b
def vs (a b : Nat) (A B : List Nat) := a :: b :: (A ++ B)
def es (a b : Nat) (A B : List Nat) := dist a b :: (A.map (dist a) ++ B.map (dist b))
def BlockGraceful (p q : Nat) : Prop :=
  ∃ (a b : Nat) (A B : List Nat) (s : Nat),
    A.length = p ∧ B.length = q ∧
    (vs a b A B).Perm (range' 0 (p+q+2)) ∧
    (es a b A B).Perm (range' 1 (p+q+1)) ∧
    (A++B).Perm (range' s (p+q))

private theorem sum_perm {u v : List Nat} (h : u.Perm v) : Nat.sum u = Nat.sum v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [Nat.sum_cons, ih]
  | swap x y xs => simp only [Nat.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_app (u v : List Nat) : Nat.sum (u++v) = Nat.sum u + Nat.sum v := by
  induction u with
  | nil => simp [Nat.sum]
  | cons x xs ih => simp [Nat.sum_cons, ih, Nat.add_assoc]

private theorem sum_plus (a : Nat) (u : List Nat) :
    Nat.sum (u.map (a+·)) = Nat.sum u + u.length*a := by
  induction u with
  | nil => simp [Nat.sum]
  | cons x xs ih => simp [Nat.sum_cons, ih, Nat.succ_mul]; omega

private theorem dist_parity (a b : Nat) : dist a b % 2 = (a+b)%2 := by
  unfold dist
  split <;> omega

private theorem incident (c : Nat) (u : List Nat) :
    Nat.sum (u.map (dist c)) % 2 = (Nat.sum u + u.length*c) % 2 := by
  induction u with
  | nil => simp [Nat.sum]
  | cons x xs ih =>
    simp only [map_cons, Nat.sum_cons, length_cons, Nat.succ_mul]
    have := dist_parity c x
    omega

private theorem even_product (n a : Nat) (h : n%2=0) : (n*a)%2=0 := by
  rw [Nat.mul_mod, h]; simp

private theorem necessary {p q : Nat} (H : BlockGraceful p q) : p%2=0 ∨ q%2=0 := by
  rcases H with ⟨a,b,A,B,s,ha,hb,_hv,he,hl⟩
  by_cases pEven : p%2 = 0
  · exact Or.inl pEven
  by_cases qEven : q%2 = 0
  · exact Or.inr qEven
  exfalso
  have hp : p%2=1 := by omega
  have hq : q%2=1 := by omega
  have hN : (p+q)%2=0 := by omega
  have hpa : (p*a)%2 = a%2 := by rw [Nat.mul_mod, hp]; simp
  have hqb : (q*b)%2 = b%2 := by rw [Nat.mul_mod, hq]; simp
  have hs := even_product (p+q) s hN
  have e := sum_perm he
  have l := sum_perm hl
  have x := incident a A
  have y := incident b B
  rw [ha] at x
  rw [hb] at y
  have z := dist_parity a b
  simp only [es, Nat.sum_cons, sum_app] at e
  rw [List.range'_1_concat] at e
  rw [sum_app, List.range'_eq_map_range, sum_plus] at e
  rw [sum_app, List.range'_eq_map_range, sum_plus] at l
  simp only [List.length_range, Nat.mul_one, Nat.sum_cons] at e
  have hn : Nat.sum ([] : List Nat) = 0 := rfl
  rw [hn] at e
  simp only [List.length_range] at l
  omega

private theorem dist_swap (a b : Nat) : dist a b = dist b a := by
  unfold dist
  split <;> split <;> omega

private theorem block_swap {p q : Nat} (h : BlockGraceful p q) : BlockGraceful q p := by
  rcases h with ⟨a,b,A,B,s,ha,hb,hv,he,hl⟩
  refine ⟨b,a,B,A,s,hb,ha,?_,?_,?_⟩
  · rw [Nat.add_comm q p]
    exact ((Perm.swap a b (B++A)).trans ((perm_append_comm.cons b).cons a)).trans hv
  · rw [Nat.add_comm q p]
    unfold es
    rw [dist_swap b a]
    exact (perm_append_comm.cons (dist a b)).trans he
  · rw [Nat.add_comm q p]
    exact perm_append_comm.trans hl

private theorem flipped (r q : Nat) :
    (range' (r+1) q).map (dist (r+r+q+1)) = (range' (r+1) q).reverse := by
  rw [reverse_range', range'_eq_map_range, map_map]
  apply map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  change dist (r+r+q+1) (r+1+i) = (r+1+q-1)-i
  unfold dist
  split <;> omega

private theorem construct (r q : Nat) : BlockGraceful (r+r) q := by
  let m := r+r+q+1
  let L := range' 1 r
  let M := range' (r+1) q
  let R := range' (r+q+1) r
  have compose : L ++ (M ++ R) = range' 1 (r+r+q) := by
    dsimp [L,M,R]
    rw [← append_assoc]
    rw [show r+1 = 1+r by omega, range'_append_1]
    rw [show r+q+1 = 1+(q+r) by omega, range'_append_1]
    congr 1 <;> omega
  have leaves : ((L++R)++M).Perm (range' 1 (r+r+q)) := by
    rw [← compose, append_assoc]
    exact perm_append_comm.append_left L
  refine ⟨0,m,L++R,M,1,?_,?_,?_,?_,leaves⟩
  · simp [L,R]
  · simp [M]
  · unfold vs
    have h1 : (0 :: m :: ((L++R)++M)).Perm (0 :: m :: range' 1 (r+r+q)) :=
      (leaves.cons m).cons 0
    have h2 : (m :: range' 1 (r+r+q)).Perm ((range' 1 (r+r+q)) ++ [m]) := by
      simpa only [append_nil] using
        (@perm_middle Nat m (range' 1 (r+r+q)) []).symm
    apply h1.trans
    apply (h2.cons 0).trans
    have ht : range' 1 (r+r+q) ++ [m] = range' 1 (r+r+q+1) := by
      rw [range'_1_concat]; dsimp [m]; congr 2 <;> omega
    rw [ht, range'_succ 0 (r+r+q+1) 1]
  · unfold es
    have z : dist 0 m = m := by simp [dist]
    have za : (L++R).map (dist 0) = L++R := by
      have f : dist 0 = id := funext (fun x => by simp [dist])
      simp [f]
    have zm : M.map (dist m) = M.reverse := flipped r q
    rw [z,za,zm]
    have h : ((L++R)++M.reverse).Perm (range' 1 (r+r+q)) :=
      ((reverse_perm M).append_left (L++R)).trans leaves
    have h2 : (m :: range' 1 (r+r+q)).Perm ((range' 1 (r+r+q)) ++ [m]) := by
      simpa only [append_nil] using
        (@perm_middle Nat m (range' 1 (r+r+q)) []).symm
    apply (h.cons m).trans
    apply h2.trans
    rw [range'_1_concat]; dsimp [m]
    rw [show 1 + (r+r+q) = r+r+q+1 by omega]

/-- The canonical three-class partition of a double star admits a
    graceful labelling with one consecutive block of leaf labels exactly
    when at least one pendant multiplicity is even. -/
theorem double_star_block_iff (p q : Nat) :
    BlockGraceful p q ↔ p%2 = 0 ∨ q%2 = 0 := by
  constructor
  · exact necessary
  · intro h
    rcases h with hp | hq
    · have eq : p/2 + p/2 = p := by omega
      simpa only [eq] using construct (p/2) q
    · have eq : q/2 + q/2 = q := by omega
      simpa only [eq] using block_swap (construct (q/2) p)

#print axioms double_star_block_iff
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- Vertices are their numeric labels. For a witness satisfying Valid, the list
 of vertices enumerates each integer from zero to the edge count exactly once. -/
structure Lab where
  a : Nat
  b : Nat
  l : List Nat
  r : List Nat
def Lab.verts (g : Lab) := vs g.a g.b g.l g.r
def Lab.Valid (g : Lab) (p q : Nat) : Prop :=
  g.l.length = p ∧ g.r.length = q ∧
  g.verts.Perm (range' 0 (p+q+2)) ∧
  (es g.a g.b g.l g.r).Perm (range' 1 (p+q+1))
def Lab.Adj (g : Lab) (x y : Nat) : Prop :=
  (x=g.a ∧ (y=g.b ∨ y∈g.l)) ∨ (x=g.b ∧ (y=g.a ∨ y∈g.r)) ∨
  (x∈g.l ∧ y=g.a) ∨ (x∈g.r ∧ y=g.b)
def Lab.Solo (g : Lab) (C : Nat → Nat) (x : Nat) : Prop :=
  ∀ y ∈ g.verts, C y = C x → y=x
def Lab.DomColor (g : Lab) (k : Nat) (C : Nat → Nat) : Prop :=
  (∀ x ∈ g.verts, C x < k) ∧
  (∀ x y, g.Adj x y → C x ≠ C y) ∧
  (∀ x ∈ g.verts, g.Solo C x ∨
    ∃ w ∈ g.verts, ∀ y ∈ g.verts, C y=C w → g.Adj x y)
def Lab.classes (g : Lab) (C : Nat → Nat) (c : Nat) :=
  g.verts.filter (fun v => decide (C v = c))
def Lab.Blocks (g : Lab) (C : Nat → Nat) : Prop :=
  ∀ c, ∃ s, (g.classes C c).Perm (range' s (g.classes C c).length)
def Lab.MinDom (g : Lab) (k : Nat) : Prop := ∀ j, j<k → ∀ D, ¬g.DomColor j D
/-- Paper's general definition, with genuine optimization across colourings.
    Empty colour names are harmless, and do not weaken minimality. -/
def DGL (p q : Nat) : Prop :=
  ∃ g : Lab, g.Valid p q ∧ ∃ k C, g.DomColor k C ∧ g.MinDom k ∧ g.Blocks C

private structure Clean (g : Lab) : Prop where
  ab : g.a ≠ g.b
  al : g.a ∉ g.l
  ar : g.a ∉ g.r
  bl : g.b ∉ g.l
  br : g.b ∉ g.r
  ld : g.l.Nodup
  rd : g.r.Nodup
  disj : ∀ x ∈ g.l, x ∉ g.r

private theorem clean_of_vertices {g : Lab} {n : Nat} (h : g.verts.Perm (range' 0 n)) : Clean g := by
  have h1 := h.nodup_iff.mpr (nodup_range' 0 n)
  simp only [Lab.verts, vs, nodup_cons, mem_cons, mem_append, not_or] at h1
  have h2 := (List.pairwise_append.mp h1.2.2)
  refine ⟨h1.1.1,h1.1.2.1,h1.1.2.2,h1.2.1.1,h1.2.1.2,h2.1,h2.2.1,?_⟩
  intro x hx hy
  exact h2.2.2 x hx x hy rfl

private theorem getClean {g : Lab} {p q : Nat} (h : g.Valid p q) : Clean g :=
  clean_of_vertices h.2.2.1

private theorem vm {g : Lab} {x : Nat} :
    x∈g.verts ↔ x=g.a ∨ x=g.b ∨ x∈g.l ∨ x∈g.r := by simp [Lab.verts, vs]

private theorem alone_leaf_L {g : Lab} {x y : Nat} (d : Clean g) (h : x∈g.l)
    (e : g.Adj x y) : y=g.a := by
  rcases e with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,e⟩ | ⟨e,_⟩
  · exact False.elim (d.al (e ▸ h))
  · exact False.elim (d.bl (e ▸ h))
  · exact e
  · exact False.elim (d.disj x h e)

private theorem alone_leaf_R {g : Lab} {x y : Nat} (d : Clean g) (h : x∈g.r)
    (e : g.Adj x y) : y=g.b := by
  rcases e with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,e⟩
  · exact False.elim (d.ar (e ▸ h))
  · exact False.elim (d.br (e ▸ h))
  · exact False.elim (d.disj x e h)
  · exact e

private theorem leaf_or_center {g : Lab} {k : Nat} {C : Nat → Nat}
    (h : g.DomColor k C) {x t : Nat} (hx : x ∈ g.verts)
    (onlyNeighbor : ∀ y, g.Adj x y → y=t) : g.Solo C x ∨ g.Solo C t := by
  rcases h.2.2 x hx with sol | ⟨w,hw,H⟩
  · exact Or.inl sol
  · have wt := onlyNeighbor w (H w hw rfl)
    subst w
    exact Or.inr (fun y hy he => onlyNeighbor y (H y hy he))

private def Lab.flip (g : Lab) : Lab := ⟨g.b,g.a,g.r,g.l⟩
private theorem flip_vs (g : Lab) : g.flip.verts.Perm g.verts := by
  exact (Perm.swap g.a g.b (g.r++g.l)).trans ((perm_append_comm.cons g.b).cons g.a)
private theorem flip_adj (g : Lab) (x y : Nat) : g.flip.Adj x y ↔ g.Adj x y := by
  unfold Lab.Adj Lab.flip
  simp only
  constructor <;> intro h
  all_goals rcases h with h|h|h|h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) |
                       exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))
private theorem flip_valid {g : Lab} {p q : Nat} (h : g.Valid p q) : g.flip.Valid q p := by
  rw [Lab.Valid, Nat.add_comm q p]
  refine ⟨h.2.1,h.1,(flip_vs g).trans h.2.2.1,?_⟩
  dsimp [Lab.flip, es]
  rw [dist_swap g.b g.a]
  exact (perm_append_comm.cons (dist g.a g.b)).trans h.2.2.2
private theorem flip_color (g : Lab) (k : Nat) (C : Nat → Nat) :
    g.flip.DomColor k C ↔ g.DomColor k C := by
  simp only [Lab.DomColor, Lab.Solo, (flip_vs g).mem_iff, flip_adj]
private theorem flip_blocks {g : Lab} {C : Nat → Nat} (h : g.Blocks C) : g.flip.Blocks C := by
  intro c
  have pp : (g.flip.classes C c).Perm (g.classes C c) := (flip_vs g).filter _
  rw [pp.length_eq]
  obtain ⟨s, hs⟩ := h c
  exact ⟨s,pp.trans hs⟩
private theorem flip_DGL {p q : Nat} (h : DGL p q) : DGL q p := by
  obtain ⟨g,v,k,C,hc,hm,hb⟩ := h
  exact ⟨g.flip,flip_valid v,k,C,(flip_color ..).mpr hc,
    fun j hj D hD => hm j hj D ((flip_color ..).mp hD),flip_blocks hb⟩

private theorem one_mem {l : List Nat} (h : 0<l.length) : ∃ x, x ∈ l := by
  cases l with
  | nil => simp at h
  | cons x xs => exact ⟨x,by simp⟩

private theorem two_mem {l : List Nat} (h : 2≤l.length) (d : l.Nodup) :
    ∃ x∈l, ∃ y∈l, x≠y := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      refine ⟨x,by simp,y,by simp,?_⟩
      exact fun e => (nodup_cons.mp d).1 (by simp [e])

private theorem apart {g : Lab} {C : Nat → Nat} {x y : Nat}
    (h : g.Solo C x) (ym : y ∈ g.verts) (ne : x≠y) : C x ≠ C y :=
  fun e => ne (h y ym e.symm).symm

private theorem min_three {g : Lab} {p q : Nat} (v : g.Valid p q)
    (hp : p>0) (hq : q>0) : g.MinDom 3 := by
  intro k hk C hc
  have d := getClean v
  obtain ⟨x,hx⟩ := one_mem (l:=g.l) (by rw [v.1]; omega)
  obtain ⟨y,hy⟩ := one_mem (l:=g.r) (by rw [v.2.1]; omega)
  have am := (vm (g:=g) (x:=g.a)).mpr (Or.inl rfl)
  have bm := (vm (g:=g) (x:=g.b)).mpr (Or.inr (Or.inl rfl))
  have xm := (vm (g:=g) (x:=x)).mpr (Or.inr (Or.inr (Or.inl hx)))
  have ym := (vm (g:=g) (x:=y)).mpr (Or.inr (Or.inr (Or.inr hy)))
  have ca := hc.1 _ am
  have cb := hc.1 _ bm
  have cx := hc.1 _ xm
  have cy := hc.1 _ ym
  have ab := hc.2.1 _ _ (Or.inl ⟨rfl, Or.inl rfl⟩ : g.Adj g.a g.b)
  have xa := hc.2.1 _ _ (Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩)) : g.Adj x g.a)
  have yb := hc.2.1 _ _ (Or.inr (Or.inr (Or.inr ⟨hy,rfl⟩)) : g.Adj y g.b)
  have xb : C x = C g.b := by omega
  have ya : C y = C g.a := by omega
  rcases leaf_or_center hc xm (fun _ e => alone_leaf_L d hx e) with sx | sa
  · exact d.bl (sx _ bm xb.symm ▸ hx)
  · exact d.ar (sa _ ym ya ▸ hy)

private theorem forced_left {g : Lab} {p q k : Nat} {C : Nat → Nat}
    (v : g.Valid p q) (hp : p≥2) (hc : g.DomColor k C) (hk : k≤3) : g.Solo C g.a := by
  apply Classical.byContradiction
  intro no
  have d := getClean v
  obtain ⟨x,hx,y,hy,xy⟩ := two_mem (l:=g.l) (by rw [v.1]; omega) d.ld
  have am := (vm (g:=g) (x:=g.a)).mpr (Or.inl rfl)
  have bm := (vm (g:=g) (x:=g.b)).mpr (Or.inr (Or.inl rfl))
  have xm := (vm (g:=g) (x:=x)).mpr (Or.inr (Or.inr (Or.inl hx)))
  have ym := (vm (g:=g) (x:=y)).mpr (Or.inr (Or.inr (Or.inl hy)))
  have sx := (leaf_or_center hc xm (fun _ e => alone_leaf_L d hx e)).resolve_right no
  have sy := (leaf_or_center hc ym (fun _ e => alone_leaf_L d hy e)).resolve_right no
  have ca := hc.1 _ am
  have cb := hc.1 _ bm
  have cx := hc.1 _ xm
  have cy := hc.1 _ ym
  have ab := hc.2.1 _ _ (Or.inl ⟨rfl, Or.inl rfl⟩ : g.Adj g.a g.b)
  have cxy := apart sx ym xy
  have cxa := apart sx am (fun e => d.al (e ▸ hx))
  have cxb := apart sx bm (fun e => d.bl (e ▸ hx))
  have cya := apart sy am (fun e => d.al (e ▸ hy))
  have cyb := apart sy bm (fun e => d.bl (e ▸ hy))
  omega

private def paint (u v x : Nat) := if x = u then 0 else if x = v then 1 else 2
private theorem paint_lt (u v x : Nat) : paint u v x < 3 := by
  unfold paint; split <;> first | decide | (split <;> decide)
private theorem u_col (u v x : Nat) : paint u v x = 0 ↔ x=u := by
  unfold paint; split <;> first | (solve | simp_all) | (split <;> simp_all)
private theorem v_col {u v : Nat} (huv : u≠v) (x : Nat) : paint u v x = 1 ↔ x=v := by
  unfold paint; split <;> simp_all
private theorem leaf_col (u v x : Nat) : paint u v x = 2 ↔ x≠u ∧ x≠v := by
  unfold paint; split <;> simp_all
private theorem paint_good {g : Lab} {u v : Nat} (uv : u≠v)
    (um : u∈g.verts) (vM : v∈g.verts)
    (loopfree : ∀ x y, g.Adj x y → x≠y)
    (coverE : ∀ x y, g.Adj x y → x=u ∨ x=v ∨ y=u ∨ y=v)
    (coverV : ∀ x∈g.verts, x≠u → x≠v → g.Adj x u ∨ g.Adj x v) :
    g.DomColor 3 (paint u v) := by
  have cu : paint u v u = 0 := (u_col ..).mpr rfl
  have cv : paint u v v = 1 := (v_col uv _).mpr rfl
  have su : g.Solo (paint u v) u := fun y _ eq => (u_col ..).mp (eq.trans cu)
  have sv : g.Solo (paint u v) v := fun y _ eq => (v_col uv _).mp (eq.trans cv)
  refine ⟨fun x _ => paint_lt ..,?_,?_⟩
  · intro x y e eq
    have ne := loopfree _ _ e
    rcases coverE _ _ e with h|h|h|h
    · subst x; exact ne ((u_col ..).mp (eq.symm.trans cu)).symm
    · subst x; exact ne ((v_col uv _).mp (eq.symm.trans cv)).symm
    · subst y; exact ne ((u_col ..).mp (eq.trans cu))
    · subst y; exact ne ((v_col uv _).mp (eq.trans cv))
  · intro x hx
    by_cases xu : x=u
    · subst x; exact Or.inl su
    by_cases xv : x=v
    · subst x; exact Or.inl sv
    right
    rcases coverV _ hx xu xv with e|e
    · exact ⟨u,um,fun y hy he => (su y hy he) ▸ e⟩
    · exact ⟨v,vM,fun y hy he => (sv y hy he) ▸ e⟩

private theorem not_loop {g : Lab} (d : Clean g) (x y : Nat) (e : g.Adj x y) : x≠y := by
  intro eq
  subst y
  rcases e with ⟨h,h'|h'⟩ | ⟨h,h'|h'⟩ | ⟨h',h⟩ | ⟨h',h⟩
  · exact d.ab (h.symm.trans h')
  · exact d.al (h ▸ h')
  · exact d.ab (h'.symm.trans h)
  · exact d.br (h ▸ h')
  · exact d.al (h ▸ h')
  · exact d.br (h ▸ h')

private theorem admissible {g : Lab} (d : Clean g) : g.DomColor 3 (paint g.a g.b) := by
  apply paint_good d.ab (vm.mpr (Or.inl rfl)) (vm.mpr (Or.inr (Or.inl rfl))) (not_loop d)
  · intro x y e
    rcases e with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro x hx xu xv
    rcases vm.mp hx with h|h|h|h
    · exact False.elim (xu h)
    · exact False.elim (xv h)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)))

private theorem paint_blocks {g : Lab} {u v s : Nat} {rest : List Nat} (uv : u≠v)
    (perm : g.verts.Perm (u::v::rest)) (um : u∉rest) (vM : v∉rest)
    (cont : rest.Perm (range' s rest.length)) : g.Blocks (paint u v) := by
  intro c
  let f (z : Nat) := decide (paint u v z=c)
  have pp : (g.classes (paint u v) c).Perm ((u::v::rest).filter f) := perm.filter f
  have cu : paint u v u = 0 := (u_col ..).mpr rfl
  have cv : paint u v v = 1 := (v_col uv _).mpr rfl
  have cr (x : Nat) (h : x∈rest) : paint u v x=2 :=
    (leaf_col ..).mpr ⟨fun e => um (e ▸ h),fun e => vM (e ▸ h)⟩
  rw [pp.length_eq]
  by_cases h2 : c=2
  · subst c
    have fr : rest.filter f = rest := filter_eq_self.mpr (fun x hx => by simp [f, cr x hx])
    have splitF : (u::v::rest).filter f = rest := by
      rw [filter_cons_of_neg, filter_cons_of_neg, fr] <;> simp [f,cu,cv]
    rw [splitF] at pp ⊢
    exact ⟨s, pp.trans cont⟩
  · have fr : rest.filter f = [] := filter_eq_nil.mpr (fun x hx => by simp [f, cr x hx, Ne.symm h2])
    by_cases h0 : c=0
    · subst c
      have splitF : (u::v::rest).filter f = [u] := by
        rw [filter_cons_of_pos, filter_cons_of_neg, fr] <;> simp [f,cu,cv]
      rw [splitF] at pp ⊢
      exact ⟨u,by simpa using pp⟩
    by_cases h1 : c=1
    · subst c
      have splitF : (u::v::rest).filter f = [v] := by
        rw [filter_cons_of_neg, filter_cons_of_pos, fr] <;> simp [f,cu,cv]
      rw [splitF] at pp ⊢
      exact ⟨v,by simpa using pp⟩
    · have splitF : (u::v::rest).filter f = [] := by
        rw [filter_cons_of_neg, filter_cons_of_neg, fr] <;> simp [f,cu,cv,Ne.symm h0,Ne.symm h1]
      rw [splitF] at pp ⊢
      exact ⟨0,by simpa using pp⟩

private theorem dgl_of_block {p q : Nat} (hp : p>0) (hq : q>0)
    (h : BlockGraceful p q) : DGL p q := by
  obtain ⟨a,b,L,R,s,hL,hR,hv,he,hl⟩ := h
  let g : Lab := ⟨a,b,L,R⟩
  have valid : g.Valid p q := ⟨hL,hR,hv,he⟩
  have d := getClean valid
  refine ⟨g,valid,3,paint g.a g.b,admissible d,min_three valid hp hq,?_⟩
  apply paint_blocks d.ab (s:=s) (rest:=g.l++g.r) Perm.rfl
  · simp [d.al,d.ar]
  · simp [d.bl,d.br]
  · change (L++R).Perm (range' s (L++R).length)
    simpa [hL,hR] using hl

private theorem interval_of_large {g : Lab} {p q k : Nat} {C : Nat → Nat}
    (hp : 2≤p) (hq : 2≤q) (v : g.Valid p q)
    (hc : g.DomColor k C) (hm : g.MinDom k) (hb : g.Blocks C) :
    ∃ s, (g.l++g.r).Perm (range' s (p+q)) := by
  have d := getClean v
  have hk : k≤3 := by
    apply Classical.byContradiction
    intro h
    exact hm 3 (by omega) _ (admissible d)
  have sa := forced_left v hp hc hk
  have sbf := forced_left (flip_valid v) hq ((flip_color ..).mpr hc) hk
  have sb : g.Solo C g.b := fun y hy he => sbf y ((flip_vs g).mem_iff.mpr hy) he
  obtain ⟨x,hx⟩ := one_mem (l:=g.l) (by rw [v.1]; omega)
  have xm := (vm (g:=g) (x:=x)).mpr (Or.inr (Or.inr (Or.inl hx)))
  have am := (vm (g:=g) (x:=g.a)).mpr (Or.inl rfl)
  have bm := (vm (g:=g) (x:=g.b)).mpr (Or.inr (Or.inl rfl))
  have ca := hc.1 _ am
  have cb := hc.1 _ bm
  have cx := hc.1 _ xm
  have ab := hc.2.1 _ _ (Or.inl ⟨rfl, Or.inl rfl⟩ : g.Adj g.a g.b)
  have ax := apart sa xm (fun e => d.al (e.symm ▸ hx))
  have bx := apart sb xm (fun e => d.bl (e.symm ▸ hx))
  have na : g.a ∉ g.l++g.r := by simp [d.al,d.ar]
  have nb : g.b ∉ g.l++g.r := by simp [d.bl,d.br]
  have allsame (y : Nat) (h : y∈g.l++g.r) : C y = C x := by
    have ym := (vm (g:=g) (x:=y)).mpr (Or.inr (Or.inr (mem_append.mp h)))
    have cy := hc.1 _ ym
    have ay := apart sa ym (fun e => na (e.symm ▸ h))
    have bY := apart sb ym (fun e => nb (e.symm ▸ h))
    omega
  have filter_eq : g.classes C (C x) = g.l++g.r := by
    unfold Lab.classes Lab.verts vs
    rw [filter_cons_of_neg, filter_cons_of_neg]
    · exact filter_eq_self.mpr (fun y hy => by simp [allsame y hy])
    · simpa using bx
    · simpa using ax
  obtain ⟨s, hs⟩ := hb (C x)
  rw [filter_eq, length_append, v.1, v.2.1] at hs
  exact ⟨s,hs⟩

private theorem block_of_large {p q : Nat} (hp : 2≤p) (hq : 2≤q) (h : DGL p q) :
    BlockGraceful p q := by
  obtain ⟨g,v,k,C,hc,hm,hb⟩ := h
  obtain ⟨s,hs⟩ := interval_of_large hp hq v hc hm hb
  exact ⟨g.a,g.b,g.l,g.r,s,v.1,v.2.1,v.2.2.1,v.2.2.2,hs⟩

private theorem one_side (q : Nat) (hq : q>0) : DGL 1 q := by
  let R := range' 3 q
  let g : Lab := ⟨2,0,[1],R⟩
  have pp : g.verts.Perm (0::1::2::R) := by
    exact (Perm.swap 0 2 (1::R)).trans ((Perm.swap 1 2 R).cons 0)
  have v : g.Valid 1 q := by
    refine ⟨rfl,by simp [g,R],?_,?_⟩
    · rw [show 1+q+2 = ((q+1)+1)+1 by omega]
      simpa [range'_succ,R] using pp
    · have df : dist 0 = id := funext (fun x => by simp [dist])
      rw [show 1+q+1 = (q+1)+1 by omega]
      simpa [g,R,es,range'_succ,df,dist] using (Perm.swap 1 2 R)
  let C := paint 0 1
  refine ⟨g,v,3,C,?_,min_three v (by decide) hq,?_⟩
  · apply paint_good (by decide : 0≠1) (by simp [g,Lab.verts,vs])
      (by simp [g,Lab.verts,vs]) (not_loop (getClean v))
    · intro x y e
      change (x=2 ∧ (y=0 ∨ y∈[1])) ∨ (x=0 ∧ (y=2 ∨ y∈R)) ∨
        (x∈[1] ∧ y=2) ∨ (x∈R ∧ y=0) at e
      simp only [mem_singleton] at e
      rcases e with ⟨_,h|h⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · intro x hx h0 h1
      left
      rcases vm.mp hx with h|h|h|h
      · exact Or.inl ⟨h, Or.inl rfl⟩
      · exact False.elim (h0 h)
      · exact False.elim (h1 (by simpa [g] using h))
      · exact Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))
  · apply paint_blocks (by decide : 0≠1) pp (s:=2)
    · simp [R]
    · simp [R]
    · simp [R,range'_succ]

/-- For p,q≥1, Definition 4 (some minimum dominator colouring):
    the one-leaf-side case or an even number of leaves on either side. -/
theorem double_star_DGL_iff (p q : Nat) (hp : 0<p) (hq : 0<q) :
    DGL p q ↔ p=1 ∨ q=1 ∨ p%2=0 ∨ q%2=0 := by
  constructor
  · intro h
    by_cases h1 : p=1
    · exact Or.inl h1
    by_cases h2 : q=1
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ((double_star_block_iff ..).mp (block_of_large (by omega) (by omega) h)))
  · intro h
    rcases h with h|h|h
    · subst p; exact one_side q hq
    · subst q; exact flip_DGL (one_side p hp)
    · exact dgl_of_block hp hq ((double_star_block_iff ..).mpr h)

#print axioms double_star_DGL_iff
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
/-- The possible vertex sets of the leaves at the nonzero centre. -/
def SymSide (t : Nat) (R : List Nat) : Prop :=
  ∀ x∈R, 0<x ∧ x<t ∧ t-x ∈ R

private theorem attained_max {xs : List Nat} (hn : xs ≠ []) :
    ∃ z∈xs, ∀ x∈xs, x≤z := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs=[]
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨z,hz,hh⟩ := ih he
    by_cases xz : x≤z
    · exact ⟨z,by simp [hz],fun i hi => (mem_cons.mp hi).elim (fun e => e ▸ xz) (hh i)⟩
    · exact ⟨x,by simp,fun i hi => (mem_cons.mp hi).elim (fun e => by omega)
          (fun hm => by have := hh i hm; omega)⟩

private theorem count_unique {α : Type} [DecidableEq α] (x : α) {L : List α} (hn : L.Nodup) :
    count x L = if x∈L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    rcases nodup_cons.mp hn with ⟨notMem,rest⟩
    by_cases e : x=y
    · subst y; simp [List.count_cons, notMem, List.count_eq_zero.mpr notMem]
    · have ne : y≠x := Ne.symm e
      simp [List.count_cons,e,ne,ih rest]

private theorem perm_by_support {A B : List Nat} (da : A.Nodup) (db : B.Nodup)
    (same : ∀ x, x∈A ↔ x∈B) : A.Perm B := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_unique x da,count_unique x db]
  by_cases h : x∈A
  · simp [h,(same x).mp h]
  · have h' : x∉B := fun e => h ((same x).mpr e)
    simp [h,h']

private theorem weights_at_zero {t m : Nat} {L R : List Nat}
    (vertices : (vs 0 t L R).Perm (range' 0 (m+1))) :
    (es 0 t L R).Perm (range' 1 m) ↔ (R.map (dist t)).Perm R := by
  have v : (t::(L++R)).Perm (range' 1 m) := by
    unfold vs at vertices
    rw [range'_succ] at vertices
    exact (perm_cons 0).mp vertices
  have df : dist 0 = id := funext (fun x => by simp [dist])
  have e : es 0 t L R = t::(L++R.map (dist t)) := by simp [es,df]
  rw [e]
  constructor
  · intro h
    exact (perm_append_left_iff L).mp <| (perm_cons t).mp <| h.trans v.symm
  · intro h
    exact ((h.append_left L).cons t).trans v

/-- Necessary and sufficient test with a specified zero centre.
    The vertices, not gracefulness, are the only assumptions on the input. -/
theorem normalized_sides_iff (t m : Nat) (L R : List Nat)
    (vertices : (vs 0 t L R).Perm (range' 0 (m+1))) :
    (es 0 t L R).Perm (range' 1 m) ↔ SymSide t R := by
  rw [weights_at_zero vertices]
  have d := clean_of_vertices (g:=⟨0,t,L,R⟩) vertices
  have not0 : 0∉R := d.ar
  have tpos : 0<t := by have h : 0≠t := d.ab; omega
  constructor
  · intro h x hx
    obtain ⟨z,hz,hmax⟩ := attained_max (List.ne_nil_of_mem hx)
    have zlt : z<t := by
      apply Classical.byContradiction
      intro contra
      obtain ⟨w,hw,heq⟩ := List.mem_map.mp (h.mem_iff.mpr hz)
      have wn : w≠0 := fun e => not0 (e ▸ hw)
      have wpos : w>0 := by omega
      have smaller := hmax w hw
      unfold dist at heq
      split at heq <;> omega
    have xl : x<t := by have := hmax x hx; omega
    have xn : x≠0 := fun e => not0 (e ▸ hx)
    have xp : 0<x := by omega
    have upper : dist t x = t-x := by unfold dist; split <;> omega
    refine ⟨xp,xl,?_⟩
    exact h.mem_iff.mp (mem_map.mpr ⟨x,hx,upper⟩)
  · intro h
    have sub (x : Nat) (hx : x∈R) : dist t x = t-x := by
      have := (h x hx).2.1
      unfold dist; split <;> omega
    have sep : (R.map (dist t)).Nodup := by
      apply pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (p:=d.rd)
      intro x y hx hy ne eq
      rw [sub x hx,sub y hy] at eq
      have xx := (h x hx).2.1
      have yy := (h y hy).2.1
      exact ne (by omega)
    apply perm_by_support sep d.rd
    intro x
    constructor
    · intro hm
      obtain ⟨y,hy,ye⟩ := mem_map.mp hm
      rw [sub y hy] at ye
      exact ye ▸ (h y hy).2.2
    · intro hx
      have refl := (h x hx).2.2
      refine mem_map.mpr ⟨t-x,refl,?_⟩
      rw [sub _ refl]
      have := (h x hx).2.1
      omega
#print axioms normalized_sides_iff
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
private theorem boundV {g : Lab} {p q : Nat} (v : g.Valid p q) (x : Nat) (h : x∈g.verts) :
    x≤p+q+1 := by
  have hh := mem_range'_1.mp (v.2.2.1.mem_iff.mp h)
  omega

/-- At least one extreme label belongs to a centre. No restriction has been
    placed on the location of the largest edge. -/
theorem some_extreme_center {g : Lab} {p q : Nat} (v : g.Valid p q) :
    g.a=0 ∨ g.b=0 ∨ g.a=p+q+1 ∨ g.b=p+q+1 := by
  let m := p+q+1
  have hm : m∈es g.a g.b g.l g.r :=
    v.2.2.2.mem_iff.mpr (mem_range'_1.mpr (by dsimp [m]; omega))
  have am := boundV v g.a (vm.mpr (Or.inl rfl))
  have bm := boundV v g.b (vm.mpr (Or.inr (Or.inl rfl)))
  dsimp [es,m] at hm
  rcases mem_cons.mp hm with c|h
  · unfold dist at c; split at c <;> omega
  · rcases mem_append.mp h with h|h
    · obtain ⟨x,hx,he⟩ := mem_map.mp h
      have xm := boundV v x (vm.mpr (Or.inr (Or.inr (Or.inl hx))))
      unfold dist at he; split at he <;> omega
    · obtain ⟨x,hx,he⟩ := mem_map.mp h
      have xm := boundV v x (vm.mpr (Or.inr (Or.inr (Or.inr hx))))
      unfold dist at he; split at he <;> omega

def Lab.mirror (g : Lab) (m : Nat) : Lab :=
  ⟨m-g.a,m-g.b,g.l.map (m-·),g.r.map (m-·)⟩

private theorem reflected_diff (m x y : Nat) (hx : x≤m) (hy : y≤m) :
    dist (m-x) (m-y) = dist x y := by
  unfold dist; split <;> split <;> omega

/-- Complementing all labels preserves every edge weight, not just feasibility. -/
theorem mirror_valid {g : Lab} {p q : Nat} (v : g.Valid p q) :
    (g.mirror (p+q+1)).Valid p q := by
  let m := p+q+1
  let f := (m-·)
  have am : g.a≤m := boundV v _ (vm.mpr (Or.inl rfl))
  have bm : g.b≤m := boundV v _ (vm.mpr (Or.inr (Or.inl rfl)))
  have leftMem (x : Nat) (hx : x∈g.l) : x≤m :=
    boundV v _ (vm.mpr (Or.inr (Or.inr (Or.inl hx))))
  have rightMem (x : Nat) (hx : x∈g.r) : x≤m :=
    boundV v _ (vm.mpr (Or.inr (Or.inr (Or.inr hx))))
  refine ⟨by simpa [Lab.mirror] using v.1, by simpa [Lab.mirror] using v.2.1,?_,?_⟩
  · have pp := v.2.2.1.map f
    have vmapping : (g.mirror m).verts = g.verts.map f := by simp [Lab.mirror,Lab.verts,vs,f]
    have rev : (range' 0 (m+1)).map f = (range' 0 (m+1)).reverse := by
      rw [reverse_range',← range_eq_range']
      simp [f]
    change (g.mirror m).verts.Perm (range' 0 (m+1))
    rw [vmapping]
    apply pp.trans
    rw [rev]
    apply reverse_perm
  · have lp : (g.l.map f).map (dist (m-g.a)) = g.l.map (dist g.a) := by
      rw [map_map]; apply map_congr_left
      exact fun x hx => reflected_diff m g.a x am (leftMem x hx)
    have rp : (g.r.map f).map (dist (m-g.b)) = g.r.map (dist g.b) := by
      rw [map_map]; apply map_congr_left
      exact fun x hx => reflected_diff m g.b x bm (rightMem x hx)
    change (dist (m-g.a) (m-g.b) :: ((g.l.map f).map (dist (m-g.a)) ++
      (g.r.map f).map (dist (m-g.b)))).Perm _
    rw [reflected_diff m g.a g.b am bm,lp,rp]
    exact v.2.2.2
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
/-- Increasing representatives of subsets invariant under reflection in
    [s, s+n-1], with exactly k elements. -/
def GoodSet (s n k : Nat) (w : List Nat) : Prop :=
  w.Pairwise (·<·) ∧ w.length=k ∧
  ∀ x∈w, s≤x ∧ x<s+n ∧ (s+s+n-1-x)∈w

private def shell (s n : Nat) (w : List Nat) := s :: (w ++ [s+n+1])

private theorem shell_mem (s n x : Nat) (w : List Nat) :
    x∈shell s n w ↔ x=s ∨ x∈w ∨ x=s+n+1 := by simp [shell]
private theorem shell_len (s n : Nat) (w : List Nat) : (shell s n w).length=w.length+2 := by
  simp [shell]

private theorem shell_up {s n k : Nat} {w : List Nat} (h : GoodSet (s+1) n k w) :
    GoodSet s (n+2) (k+2) (shell s n w) := by
  obtain ⟨sorted,len,hh⟩ := h
  refine ⟨?_,by rw [shell_len,len],?_⟩
  · apply pairwise_cons.mpr
    constructor
    · intro x hx
      rcases mem_append.mp hx with hx|hx
      · have := hh x hx; omega
      · have := mem_singleton.mp hx; omega
    · apply pairwise_append.mpr
      refine ⟨sorted,pairwise_singleton ..,?_⟩
      intro x hx y hy
      have := hh x hx
      have := mem_singleton.mp hy
      omega
  · intro x hx
    rcases (shell_mem ..).mp hx with lo|inside|hi
    · subst x; refine ⟨by omega,by omega,?_⟩
      exact (shell_mem ..).mpr (Or.inr (Or.inr (by omega)))
    · have hi := hh _ inside
      refine ⟨by omega,by omega,?_⟩
      apply (shell_mem ..).mpr
      right; left
      rw [show s+s+(n+2)-1-x=(s+1)+(s+1)+n-1-x by omega]
      exact hi.2.2
    · subst x
      refine ⟨by omega,by omega,?_⟩
      exact (shell_mem ..).mpr (Or.inl (by omega))

private theorem shell_down {s n k : Nat} {w : List Nat}
    (h : GoodSet s (n+2) (k+2) (shell s n w)) : GoodSet (s+1) n k w := by
  obtain ⟨sorted,len,hh⟩ := h
  rw [shell_len] at len
  obtain ⟨above,sorted'⟩ := pairwise_cons.mp sorted
  obtain ⟨sortedW,_,below⟩ := pairwise_append.mp sorted'
  refine ⟨sortedW,by omega,?_⟩
  intro x hx
  have lo := above x (mem_append.mpr (Or.inl hx))
  have hi := below x hx (s+n+1) (by simp)
  have hmem := (hh x ((shell_mem ..).mpr (Or.inr (Or.inl hx)))).2.2
  have eq : (s+1)+(s+1)+n-1-x = s+s+(n+2)-1-x := by omega
  rw [eq]
  refine ⟨by omega,by omega,?_⟩
  rcases (shell_mem ..).mp hmem with e|e|e
  · omega
  · exact e
  · omega

private theorem inner_up {s n k : Nat} {w : List Nat} (h : GoodSet (s+1) n k w) :
    GoodSet s (n+2) k w := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  have u := h.2.2 x hx
  refine ⟨by omega,by omega,?_⟩
  rw [show s+s+(n+2)-1-x=(s+1)+(s+1)+n-1-x by omega]
  exact u.2.2

private theorem inner_down {s n k : Nat} {w : List Nat} (h : GoodSet s (n+2) k w)
    (hm : s∉w) : GoodSet (s+1) n k w := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  have u := h.2.2 x hx
  have ne : x≠s := fun e => hm (e ▸ hx)
  have ne' : x≠s+n+1 := by
    intro e
    have fe : s+s+(n+2)-1-x = s := by omega
    exact hm (fe ▸ u.2.2)
  refine ⟨by omega,by omega,?_⟩
  rw [show (s+1)+(s+1)+n-1-x=s+s+(n+2)-1-x by omega]
  exact u.2.2

/-- If an increasing nonempty subset contains both endpoints as its
    minimum and maximum, stripping these gives a uniquely ordered interior. -/
private theorem strip_ends {s n k : Nat} {w : List Nat}
    (h : GoodSet s (n+2) k w) (hm : s∈w) :
    ∃ z, w = shell s n z := by
  have mx : s+n+1 ∈ w := by
    have hz := (h.2.2 s hm).2.2
    rwa [show s+s+(n+2)-1-s = s+n+1 by omega] at hz
  obtain ⟨pre,post,eq⟩ := append_of_mem hm
  have sorted := h.1
  rw [eq] at sorted
  have ep : pre=[] := eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    have lower := h.2.2 x (by rw [eq]; exact mem_append.mpr (Or.inl hx))
    have less := (pairwise_append.mp sorted).2.2 x hx s (by simp)
    omega)
  simp [ep] at eq
  have hpost : s+n+1 ∈ post := by
    rw [eq,mem_cons] at mx; exact mx.resolve_left (by omega)
  obtain ⟨mid,after,em⟩ := append_of_mem hpost
  have sorted2 := h.1
  rw [eq,em] at sorted2
  have it := (pairwise_append.mp (pairwise_cons.mp sorted2).2).2.1
  have ea : after=[] := eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    have ub := h.2.2 x (by rw [eq,em]; simp [hx])
    have less := (pairwise_cons.mp it).1 x hx
    omega)
  exact ⟨mid,by simp [eq,em,ea,shell]⟩
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- Enumerate reflection-stable supports without scanning all subsets. -/
def symSets (s : Nat) : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | 1, 0 => [[]]
  | 1, 1 => [[s]]
  | 1, _+2 => []
  | n+2, k => symSets (s+1) n k ++
      (if 2≤k then (symSets (s+1) n (k-2)).map (shell s n) else [])

private theorem good_zero (s k : Nat) (w : List Nat) :
    GoodSet s 0 k w ↔ w=[] ∧ k=0 := by
  constructor
  · intro h
    have e : w=[] := eq_nil_iff_forall_not_mem.mpr (fun x hx => by have := h.2.2 x hx; omega)
    exact ⟨e, by have l := h.2.1; rw [e] at l; simp_all⟩
  · rintro ⟨rfl,rfl⟩
    simp [GoodSet]

private theorem good_one (s k : Nat) (w : List Nat) :
    GoodSet s 1 k w ↔ (w=[] ∧ k=0) ∨ (w=[s] ∧ k=1) := by
  constructor
  · intro h
    have val (x : Nat) (hx : x∈w) : x=s := by have := h.2.2 x hx; omega
    cases w with
    | nil => exact Or.inl ⟨rfl,by simpa using h.2.1.symm⟩
    | cons x xs =>
      have xe := val x (by simp)
      subst x
      have emp : xs=[] := eq_nil_iff_forall_not_mem.mpr (fun y hy => by
        have ye := val y (by simp [hy])
        have lt := (pairwise_cons.mp h.1).1 y hy
        omega)
      subst xs; exact Or.inr ⟨rfl,by simpa using h.2.1.symm⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [GoodSet]
    · simp [GoodSet]

/-- Extensional correctness: all and only sorted subsets of the prescribed
    size which are closed under reflection appear in the enumerator. -/
theorem symSets_spec : ∀ n s k (w : List Nat), w∈symSets s n k ↔ GoodSet s n k w
  | 0,s,k,w => by cases k <;> simp [symSets,good_zero]
  | 1,s,k,w => by
    cases k with
    | zero => simp [symSets,good_one]
    | succ k => cases k <;> simp [symSets,good_one]
  | n+2,s,k,w => by
    rw [symSets, mem_append]
    constructor
    · rintro (h|h)
      · exact inner_up ((symSets_spec n ..).mp h)
      · split at h
        next hk =>
          obtain ⟨z,hz,rfl⟩ := mem_map.mp h
          have gg := shell_up ((symSets_spec n ..).mp hz)
          rwa [show k-2+2=k by omega] at gg
        next => simp at h
    · intro h
      by_cases present : s∈w
      · right
        obtain ⟨z,rfl⟩ := strip_ends h present
        have lk := h.2.1
        rw [shell_len] at lk
        have hk : 2≤k := by omega
        rw [if_pos hk]
        apply mem_map.mpr
        refine ⟨z,(symSets_spec n ..).mpr ?_,rfl⟩
        apply shell_down
        rwa [show k-2+2=k by omega]
      · exact Or.inl ((symSets_spec n ..).mpr (inner_down h present))

private theorem shell_inj (s n : Nat) {x y : List Nat} (e : shell s n x = shell s n y) :
    x=y := append_cancel_right (List.cons.inj e).2

/-- Each support is counted once, even when symmetries exchange two leaves. -/
theorem symSets_nodup : ∀ n s k, (symSets s n k).Nodup
  | 0,s,k => by cases k <;> simp [symSets]
  | 1,s,k => by cases k with
                | zero => simp [symSets]
                | succ k => cases k <;> simp [symSets]
  | n+2,s,k => by
    rw [symSets]
    split
    next hk =>
      apply pairwise_append.mpr
      refine ⟨symSets_nodup n ..,?_,?_⟩
      · apply pairwise_map.mpr
        exact List.Pairwise.imp (fun ne eq => ne (shell_inj _ _ eq)) (symSets_nodup n (s+1) (k-2))
      · intro a ha b hb e
        rcases mem_map.mp hb with ⟨z,_,rfl⟩
        have hs := ((symSets_spec n ..).mp ha).2.2
        have lo : s∈a := e ▸ ((shell_mem ..).mpr (Or.inl rfl))
        have := hs s lo
        omega
    next => simpa using symSets_nodup n (s+1) k

/-- Pascal recurrence, zero off the edge. No external math library. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | a+1, b+1 => binom a b + binom a (b+1)

def ways (width k : Nat) : Nat :=
  if width%2=0 ∧ k%2=1 then 0 else binom (width/2) (k/2)

private theorem ways_step (n k : Nat) :
    ways (n+2) k = ways n k + (if 2≤k then ways n (k-2) else 0) := by
  have div : (n+2)/2=n/2+1 := by omega
  have md : (n+2)%2=n%2 := by omega
  cases k with
  | zero => simp [ways,md,binom]
  | succ k =>
    cases k with
    | zero => simp [ways,md,binom]
    | succ k =>
      have kd : (k+2)/2=k/2+1 := by omega
      have km : (k+2)%2=k%2 := by omega
      rw [if_pos (by omega)]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc] at *
      simp [ways,div,md,kd,km,binom]
      split <;> simp [Nat.add_comm]

private theorem ways0 (k : Nat) : ways 0 k = if k=0 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : (k+2)/2=k/2+1 := by omega
      simp [ways,h,binom]

private theorem ways1 (k : Nat) : ways 1 k = if k≤1 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : (k+2)/2=k/2+1 := by omega
      simp [ways,h,binom]

/-- A closed binomial count for the actual duplicate-free support enumerator. -/
theorem symSets_card : ∀ n s k, (symSets s n k).length = ways n k
  | 0,s,k => by cases k <;> simp [symSets,ways0]
  | 1,s,k => by
    cases k with
    | zero => simp [symSets,ways1]
    | succ k => cases k <;> simp [symSets,ways1]
  | n+2,s,k => by
    rw [symSets, ways_step, length_append]
    by_cases hk : 2≤k
    · simp [hk,symSets_card n (s+1) k,symSets_card n (s+1) (k-2)]
    · simp [hk,symSets_card n (s+1) k]
#print axioms symSets_spec
#print axioms symSets_nodup
#print axioms symSets_card
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- Build the canonical zero-centred representative. The side not encoded
    by R is forced to contain every remaining non-centre label. -/
def buildZero (m t : Nat) (R : List Nat) : Lab :=
  ⟨0,t,(range' 1 m).filter (fun x => decide (x≠t ∧ x∉R)),R⟩

private theorem sym_equiv {t k : Nat} {R : List Nat} (ht : 0<t) :
    GoodSet 1 (t-1) k R ↔ R.Pairwise (·<·) ∧ R.length=k ∧ SymSide t R := by
  have e₁ : 1+(t-1)=t := by omega
  have e₂ : 1+1+(t-1)-1=t := by omega
  simp only [GoodSet,SymSide,e₁,e₂]
  exact Iff.rfl

private theorem build_vertices (m t : Nat) (R : List Nat) (ht : 0<t) (htm : t≤m)
    (ordered : R.Pairwise (·<·)) (h : SymSide t R) :
    (buildZero m t R).verts.Perm (range' 0 (m+1)) := by
  let L := (buildZero m t R).l
  have key (x : Nat) : x∈L ↔ 0<x ∧ x≤m ∧ x≠t ∧ x∉R := by
    simp only [L,buildZero,mem_filter,decide_eq_true_eq,mem_range'_1]
    constructor
    · rintro ⟨⟨x1,x2⟩,x3,x4⟩; exact ⟨by omega,by omega,x3,x4⟩
    · rintro ⟨x1,x2,x3,x4⟩; exact ⟨⟨by omega,by omega⟩,x3,x4⟩
  have rl : R.Nodup := ordered.imp (fun lt => Nat.ne_of_lt lt)
  have ll : L.Nodup := (nodup_range' 1 m).filter _
  have xt : t∉R := fun hx => by have := (h t hx).2.1; omega
  have d : (t::(L++R)).Nodup := by
    apply nodup_cons.mpr
    constructor
    · intro z
      exact (mem_append.mp z).elim (fun e => (key _|>.mp e).2.2.1 rfl) xt
    · apply pairwise_append.mpr
      exact ⟨ll,rl,fun x hx y hy eq => (key x |>.mp hx).2.2.2 (eq.symm ▸ hy)⟩
  have pp : (t::(L++R)).Perm (range' 1 m) := by
    apply perm_by_support d (nodup_range' ..)
    intro x
    simp only [mem_cons,mem_append,mem_range'_1,key]
    by_cases he : x=t
    · omega
    by_cases hr : x∈R
    · have hh := h x hr; simp [he,hr]; omega
    · simp [he,hr]; omega
  rw [range'_succ]
  exact pp.cons 0

private theorem build_valid {p q t : Nat} {R : List Nat} (ht : 0<t) (bound : t≤p+q+1)
    (h : R∈symSets 1 (t-1) q) : (buildZero (p+q+1) t R).Valid p q := by
  have g := (sym_equiv ht).mp ((symSets_spec ..).mp h)
  have v := build_vertices (p+q+1) t R ht bound g.1 g.2.2
  have e := (normalized_sides_iff t (p+q+1) (buildZero (p+q+1) t R).l R v).mpr g.2.2
  refine ⟨?_,g.2.1,v,e⟩
  have sz := v.length_eq
  simp only [Lab.verts, vs,length_cons,length_range',length_append] at sz
  change ((buildZero (p+q+1) t R).l.length + R.length + 1 + 1) = _ at sz
  omega

private theorem sorted_support_iff {p q t : Nat} (R : List Nat)
    (ht : 0<t) (hb : t≤p+q+1) :
    R∈symSets 1 (t-1) q ↔ R.Pairwise (·<·) ∧ (buildZero (p+q+1) t R).Valid p q := by
  constructor
  · intro h
    exact ⟨((symSets_spec ..).mp h).1, build_valid ht hb h⟩
  · rintro ⟨ord,v⟩
    have S := (normalized_sides_iff t (p+q+1) _ R v.2.2.1).mp v.2.2.2
    exact (symSets_spec ..).mpr ((sym_equiv ht).mpr ⟨ord,v.2.1,S⟩)

/-- The binomial counts all ACTUAL normalized double-star labellings once
    modulo permutations of identically placed leaves, not just abstract
    palindromes: each right support lifts to a valid labelled graph, with
    left leaves its forced complement, and the enumerator has no repeats. -/
theorem normalized_census (p q t : Nat) (ht : 0<t) (hb : t≤p+q+1) :
    let E := symSets 1 (t-1) q
    (∀ R, R∈E ↔ R.Pairwise (·<·) ∧ (buildZero (p+q+1) t R).Valid p q) ∧
    E.Nodup ∧ E.length = ways (t-1) q :=
  ⟨fun R => sorted_support_iff R ht hb, symSets_nodup .., symSets_card ..⟩
#print axioms normalized_census
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- Equivalence exactly under permutations of leaves on the same side.
    The two centres retain their roles; no label complementation is quotiented. -/
def Lab.Same (g h : Lab) : Prop :=
  g.a=h.a ∧ g.b=h.b ∧ g.l.Perm h.l ∧ g.r.Perm h.r

private theorem same_flip {g h : Lab} (s : g.Same h) : g.flip.Same h.flip :=
  ⟨s.2.1,s.1,s.2.2.2,s.2.2.1⟩
private theorem same_mirror {g h : Lab} (m : Nat) (s : g.Same h) :
    (g.mirror m).Same (h.mirror m) :=
  ⟨congrArg (m-·) s.1,congrArg (m-·) s.2.1,s.2.2.1.map _,s.2.2.2.map _⟩
private theorem same_sym {g h : Lab} (s : g.Same h) : h.Same g :=
  ⟨s.1.symm,s.2.1.symm,s.2.2.1.symm,s.2.2.2.symm⟩
private theorem same_trans {g h k : Lab} (s : g.Same h) (u : h.Same k) : g.Same k :=
  ⟨s.1.trans u.1,s.2.1.trans u.2.1,s.2.2.1.trans u.2.2.1,s.2.2.2.trans u.2.2.2⟩

private theorem mirror_twice {g : Lab} {p q : Nat} (v : g.Valid p q) :
    (g.mirror (p+q+1)).mirror (p+q+1) = g := by
  let m := p+q+1
  have f (x : Nat) (hx : x∈g.verts) : m-(m-x)=x := by have := boundV v x hx; dsimp [m]; omega
  have lst (l : List Nat) (all : ∀ x∈l,x∈g.verts) : (l.map (m-·)).map (m-·) = l := by
    rw [map_map]
    calc
      _ = l.map id := map_congr_left (fun x hx => f x (all x hx))
      _ = l := map_id l
  have la := lst g.l (fun x h => vm.mpr <| Or.inr (Or.inr (Or.inl h)))
  have lb := lst g.r (fun x h => vm.mpr <| Or.inr (Or.inr (Or.inr h)))
  have aa := f g.a (vm.mpr (Or.inl rfl))
  have bb := f g.b (vm.mpr (Or.inr (Or.inl rfl)))
  cases g
  dsimp only [Lab.mirror] at *
  dsimp [m] at *
  simp [aa,bb,la,lb]

/-- Oriented graph representatives in the four possible positions of the
    extreme label. The high-centre cases are excluded at maximum weight:
    then BOTH centres are extreme and the low cases already count them. -/
inductive Tag | lowA | lowB | highA | highB deriving DecidableEq, Repr
abbrev Key := Tag × List Nat
def keyOK (p q t : Nat) (key : Key) : Prop :=
  match key.1 with
  | .lowA => key.2∈symSets 1 (t-1) q
  | .lowB => key.2∈symSets 1 (t-1) p
  | .highA => t<p+q+1 ∧ key.2∈symSets 1 (t-1) q
  | .highB => t<p+q+1 ∧ key.2∈symSets 1 (t-1) p

def decodeKey (m t : Nat) (key : Key) : Lab :=
  let z := buildZero m t key.2
  match key.1 with
  | .lowA => z
  | .lowB => z.flip
  | .highA => z.mirror m
  | .highB => z.flip.mirror m

private theorem code_valid {p q t : Nat} {c : Key} (ht : 0<t) (hb : t≤p+q+1)
    (h : keyOK p q t c) : (decodeKey (p+q+1) t c).Valid p q := by
  obtain ⟨tag,R⟩ := c
  cases tag with
  | lowA => exact build_valid ht hb h
  | lowB =>
    have hb' : t≤q+p+1 := by omega
    have v := flip_valid (build_valid (p:=q) (q:=p) ht hb' h)
    simpa only [Nat.add_comm q p] using v
  | highA => exact mirror_valid (build_valid ht hb h.2)
  | highB =>
    have hb' : t≤q+p+1 := by omega
    have v := flip_valid (build_valid (p:=q) (q:=p) ht hb' h.2)
    have v' : (buildZero (p+q+1) t R).flip.Valid p q := by simpa only [Nat.add_comm q p] using v
    exact mirror_valid v'

private theorem key_weight {p q t : Nat} {key : Key} (hb : t≤p+q+1) :
    let d := decodeKey (p+q+1) t key
    dist d.a d.b = t := by
  cases key with
  | mk tag R => cases tag <;> dsimp [decodeKey,buildZero,Lab.flip,Lab.mirror,dist] <;> split <;> omega

private theorem encode_lowA {g : Lab} {p q t : Nat} (v : g.Valid p q) (za : g.a=0)
    (tb : g.b=t) : ∃ R∈symSets 1 (t-1) q, g.Same (buildZero (p+q+1) t R) := by
  obtain ⟨a,b,L,R⟩ := g
  dsimp only at za tb
  subst a; subst b
  have vv : (vs 0 t L R).Perm (range' 0 (p+q+1+1)) := v.2.2.1
  have es1 : (es 0 t L R).Perm (range' 1 (p+q+1)) := v.2.2.2
  have H := (normalized_sides_iff t _ L R vv).mp es1
  have d := getClean v
  have tn : 0≠t := d.ab
  have tp : 0<t := by omega
  have bound : t≤p+q+1 := boundV v _ (vm.mpr (Or.inr (Or.inl rfl)))
  let S := (range' 1 (t-1)).filter (fun x => decide (x∈R))
  have se (x : Nat) : x∈S ↔ x∈R := by
    simp only [S,mem_filter,decide_eq_true_eq,mem_range'_1]
    constructor
    · exact fun h => h.2
    · intro h
      have hh := H x h
      exact ⟨⟨by omega,by omega⟩,h⟩
  have order : S.Pairwise (·<·) := (pairwise_lt_range' 1 (t-1)).filter _
  have rr := perm_by_support d.rd (order.imp (fun hh => Nat.ne_of_lt hh)) (fun x => (se x).symm)
  have rel : S.length=q := rr.length_eq.symm.trans v.2.1
  have stable : SymSide t S := fun x hx =>
    ⟨(H x ((se x).mp hx)).1,(H x ((se x).mp hx)).2.1,(se (t-x)).mpr (H x ((se x).mp hx)).2.2⟩
  have eS : S∈symSets 1 (t-1) q := (symSets_spec ..).mpr ((sym_equiv tp).mpr ⟨order,rel,stable⟩)
  let model := buildZero (p+q+1) t S
  have ok : model.Valid p q := build_valid tp bound eS
  have all : (0::t::(L++R)).Perm (0::t::(model.l++S)) := vv.trans ok.2.2.1.symm
  have X := (perm_cons t).mp <| (perm_cons 0).mp all
  have ll := (perm_append_right_iff R).mp <| X.trans (rr.symm.append_left _)
  exact ⟨S,eS,rfl,rfl,ll,rr⟩
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

private theorem encode_lowB {g : Lab} {p q t : Nat} (v : g.Valid p q) (zb : g.b=0)
    (ta : g.a=t) : ∃ R∈symSets 1 (t-1) p, g.Same (buildZero (p+q+1) t R).flip := by
  obtain ⟨R,hr,gg⟩ := encode_lowA (flip_valid v) zb ta
  refine ⟨R,hr,?_⟩
  have u := same_flip gg
  rw [Nat.add_comm q p] at u
  exact u

private theorem encode_any {g : Lab} {p q t : Nat} (v : g.Valid p q) (w : dist g.a g.b=t) :
    ∃ key, keyOK p q t key ∧ g.Same (decodeKey (p+q+1) t key) := by
  let m := p+q+1
  have ba : g.a≤m := boundV v _ (vm.mpr (Or.inl rfl))
  have bb : g.b≤m := boundV v _ (vm.mpr (Or.inr (Or.inl rfl)))
  by_cases az : g.a=0
  · have bt : g.b=t := by simpa [dist,az] using w
    obtain ⟨R,hr,rr⟩ := encode_lowA v az bt
    exact ⟨(.lowA,R),hr,rr⟩
  by_cases bz : g.b=0
  · have at' : g.a=t := by rw [dist_swap] at w; simpa [dist,bz] using w
    obtain ⟨R,hr,rr⟩ := encode_lowB v bz at'
    exact ⟨(.lowB,R),hr,rr⟩
  have ext := some_extreme_center v
  change g.a=0 ∨ g.b=0 ∨ g.a=m ∨ g.b=m at ext
  rcases (ext.resolve_left az).resolve_left bz with aM|bM
  · have eq : m-g.b=t := by unfold dist at w; split at w <;> omega
    have lt : t<m := by omega
    have vz : (g.mirror m).a=0 := by change m-g.a=0; omega
    obtain ⟨R,hr,rr⟩ := encode_lowA (mirror_valid v) vz eq
    have tr := same_mirror m rr
    change ((g.mirror (p+q+1)).mirror (p+q+1)).Same _ at tr
    rw [mirror_twice v] at tr
    exact ⟨(.highA,R),⟨lt,hr⟩,tr⟩
  · have eq : m-g.a=t := by unfold dist at w; split at w <;> omega
    have lt : t<m := by omega
    have vz : (g.mirror m).b=0 := by change m-g.b=0; omega
    obtain ⟨R,hr,rr⟩ := encode_lowB (mirror_valid v) vz eq
    have tr := same_mirror m rr
    change ((g.mirror (p+q+1)).mirror (p+q+1)).Same _ at tr
    rw [mirror_twice v] at tr
    exact ⟨(.highB,R),⟨lt,hr⟩,tr⟩

private def legalTag (m t : Nat) : Tag → Prop
  | .lowA | .lowB => True
  | .highA | .highB => t<m
private def coords (m t : Nat) : Tag → Nat × Nat
  | .lowA => (0,t)
  | .lowB => (t,0)
  | .highA => (m,m-t)
  | .highB => (m-t,m)
private theorem legal_key {p q t : Nat} {c : Key} (h : keyOK p q t c) :
    legalTag (p+q+1) t c.1 := by
  rcases c with ⟨tag,R⟩
  cases tag <;> first | trivial | exact h.1
private theorem coord_key (m t : Nat) (c : Key) :
    ((decodeKey m t c).a,(decodeKey m t c).b)=coords m t c.1 := by
  rcases c with ⟨tag,R⟩; cases tag <;> simp [decodeKey,coords,Lab.flip,Lab.mirror,buildZero]
private theorem tag_unique {m t : Nat} (tp : 0<t) {i j : Tag}
    (hi : legalTag m t i) (hj : legalTag m t j) (e : coords m t i=coords m t j) : i=j := by
  have f := congrArg Prod.fst e
  have s := congrArg Prod.snd e
  cases i <;> cases j <;> dsimp [coords,legalTag] at hi hj f s <;> first | rfl | (exfalso; omega)

private theorem lowB_valid {p q t : Nat} {R : List Nat} (pos : 0<t) (b : t≤p+q+1)
    (h : R∈symSets 1 (t-1) p) : (buildZero (p+q+1) t R).flip.Valid p q :=
  code_valid pos b (c:=(.lowB,R)) h

private theorem decode_inj {p q t : Nat} {c d : Key} (tp : 0<t) (tm : t≤p+q+1)
    (hc : keyOK p q t c) (hd : keyOK p q t d)
    (same : (decodeKey (p+q+1) t c).Same (decodeKey (p+q+1) t d)) : c=d := by
  have co : coords (p+q+1) t c.1=coords (p+q+1) t d.1 := by
    rw [← coord_key ..,← coord_key ..]
    exact Prod.ext same.1 same.2.1
  have eq := tag_unique tp (legal_key hc) (legal_key hd) co
  rcases c with ⟨i,R⟩; rcases d with ⟨j,S⟩
  change i=j at eq; subst j
  have common (k : Nat) (hr : R∈symSets 1 (t-1) k) (hs : S∈symSets 1 (t-1) k)
      (pm : R.Perm S) : R=S :=
    Perm.eq_of_sorted (fun _ _ _ _ h1 h2 => by omega)
      ((symSets_spec ..).mp hr).1 ((symSets_spec ..).mp hs).1 pm
  congr 1
  cases i with
  | lowA => exact common q hc hd same.2.2.2
  | lowB => exact common p hc hd same.2.2.1
  | highA =>
    have vr := build_valid tp tm hc.2
    have vs := build_valid tp tm hd.2
    have e := same_mirror (p+q+1) same
    change (((buildZero (p+q+1) t R).mirror _).mirror _).Same
      (((buildZero (p+q+1) t S).mirror _).mirror _) at e
    rw [mirror_twice vr,mirror_twice vs] at e
    exact common q hc.2 hd.2 e.2.2.2
  | highB =>
    have vr := lowB_valid tp tm hc.2
    have vs := lowB_valid tp tm hd.2
    have e := same_mirror (p+q+1) same
    change (((buildZero (p+q+1) t R).flip.mirror _).mirror _).Same
      (((buildZero (p+q+1) t S).flip.mirror _).mirror _) at e
    rw [mirror_twice vr,mirror_twice vs] at e
    exact common p hc.2 hd.2 e.2.2.1
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
private def tagList (i : Tag) (E : List (List Nat)) : List Key := E.map (Prod.mk i)
def allKeys (p q t : Nat) : List Key :=
  let A := symSets 1 (t-1) q
  let B := symSets 1 (t-1) p
  (tagList .lowA A ++ tagList .lowB B) ++
    (if t<p+q+1 then tagList .highA A ++ tagList .highB B else [])

private theorem tag_mem (j i : Tag) (S : List Nat) (E : List (List Nat)) :
    (j,S)∈tagList i E ↔ j=i ∧ S∈E := by
  constructor
  · intro h
    obtain ⟨R,hr,eq⟩ := mem_map.mp h
    have jj := congrArg Prod.fst eq
    have ss := congrArg Prod.snd eq
    change R=S at ss
    exact ⟨jj.symm,ss ▸ hr⟩
  · rintro ⟨rfl,h⟩; exact mem_map_of_mem _ h

private theorem mem_keys (p q t : Nat) (c : Key) : c∈allKeys p q t ↔ keyOK p q t c := by
  obtain ⟨i,S⟩ := c
  cases i <;> by_cases h : t<p+q+1 <;> simp [allKeys,keyOK,h,tag_mem]

private theorem tagList_nd (i : Tag) {E : List (List Nat)} (he : E.Nodup) : (tagList i E).Nodup := by
  apply pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) he

private theorem tagOf {i : Tag} {E : List (List Nat)} {c : Key} (h : c∈tagList i E) :
    c.1=i := by
  obtain ⟨j,S⟩ := c
  exact ((tag_mem ..).mp h).1

private theorem twiceND {i j : Tag} {A B : List (List Nat)} (ne : i≠j) (da : A.Nodup) (db : B.Nodup) :
    (tagList i A ++ tagList j B).Nodup := by
  refine pairwise_append.mpr ⟨tagList_nd _ da,tagList_nd _ db,?_⟩
  intro x hx y hy e
  subst y; exact ne ((tagOf hx).symm.trans (tagOf hy))

private theorem allKeys_nd (p q t : Nat) : (allKeys p q t).Nodup := by
  unfold allKeys
  dsimp only
  split
  next =>
    apply pairwise_append.mpr
    refine ⟨twiceND (by decide) (symSets_nodup ..) (symSets_nodup ..),
      twiceND (by decide) (symSets_nodup ..) (symSets_nodup ..),?_⟩
    intro x hx y hy e
    subst y
    rcases mem_append.mp hx with a|a <;> rcases mem_append.mp hy with b|b
    all_goals have wrong := (tagOf a).symm.trans (tagOf b); cases wrong
  next => simpa using twiceND (by decide : Tag.lowA≠Tag.lowB)
                      (symSets_nodup (t-1) 1 q) (symSets_nodup (t-1) 1 p)

def markedCount (p q t : Nat) :=
  (if t<p+q+1 then 2 else 1) * (ways (t-1) p + ways (t-1) q)
private theorem allKeys_card (p q t : Nat) : (allKeys p q t).length = markedCount p q t := by
  by_cases h : t<p+q+1
  all_goals simp [allKeys,markedCount,h,tagList,symSets_card] <;> omega

/-- The complete distribution of graceful double stars by bridge weight.
    Each item represents precisely one labelled graph with its two
    centres distinguished and its leaves unordered on their own side. -/
theorem bistar_spectrum_census (p q t : Nat) (tp : 0<t) (tm : t≤p+q+1) :
    let E := allKeys p q t
    let m := p+q+1
    E.Nodup ∧ E.length = markedCount p q t ∧
    (∀ c∈E, (decodeKey m t c).Valid p q ∧
           dist (decodeKey m t c).a (decodeKey m t c).b=t) ∧
    (∀ g : Lab, g.Valid p q → dist g.a g.b=t →
      ∃ c∈E, g.Same (decodeKey m t c) ∧
        ∀ c'∈E, g.Same (decodeKey m t c') → c'=c) := by
  refine ⟨allKeys_nd ..,allKeys_card ..,?_,?_⟩
  · exact fun c h => ⟨code_valid tp tm ((mem_keys ..).mp h),key_weight tm⟩
  · intro g v h
    obtain ⟨c,ok,eq⟩ := encode_any v h
    refine ⟨c,(mem_keys ..).mpr ok,eq,?_⟩
    intro c' h' e'
    exact decode_inj tp tm ((mem_keys ..).mp h') ok (same_trans (same_sym e') eq)
#print axioms bistar_spectrum_census
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
/-- If the two degrees coincide, erase the artificial centre distinction:
    orient just this tie from smaller numeric centre label to larger.
    Otherwise the p-side is recognized by its degree alone. -/
def Lab.CoSorted (g : Lab) (p q : Nat) := p=q → g.a<g.b
def freeKeys (p q t : Nat) : List Key :=
  if p=q then tagList .lowA (symSets 1 (t-1) q) ++
    (if t<p+q+1 then tagList .highB (symSets 1 (t-1) p) else [])
  else allKeys p q t
def freeCount (p q t : Nat) := if p=q then
  (if t<p+q+1 then 2 else 1) * ways (t-1) q else markedCount p q t

private theorem free_mem {p q t : Nat} (tp : 0<t) (tm : t≤p+q+1) (c : Key) :
    c∈freeKeys p q t ↔ keyOK p q t c ∧ (decodeKey (p+q+1) t c).CoSorted p q := by
  by_cases e : p=q
  · subst p
    obtain ⟨tag,S⟩ := c
    have z : ¬ t<0 := by omega
    have h1 : q+q+1-t <q+q+1 := by omega
    have h2 : ¬ q+q+1 < q+q+1-t := by omega
    cases tag <;> by_cases lt : t<q+q+1 <;>
      simp [freeKeys,keyOK,Lab.CoSorted,decodeKey,buildZero,Lab.flip,Lab.mirror,
            tag_mem,lt,tp,z,h1,h2]
  · simp [freeKeys,e,Lab.CoSorted,mem_keys]

private theorem free_nd (p q t : Nat) : (freeKeys p q t).Nodup := by
  by_cases e : p=q
  · subst p
    by_cases lt : t<q+q+1
    · simp only [freeKeys,if_pos rfl,if_pos lt]
      exact twiceND (by decide) (symSets_nodup ..) (symSets_nodup ..)
    · simpa [freeKeys,lt] using tagList_nd .lowA (symSets_nodup (t-1) 1 q)
  · simpa [freeKeys,e] using allKeys_nd p q t
private theorem free_card (p q t : Nat) : (freeKeys p q t).length = freeCount p q t := by
  by_cases e : p=q
  · subst p
    by_cases h : t<q+q+1 <;> simp [freeKeys,freeCount,h,tagList,symSets_card] <;> omega
  · simp [freeKeys,freeCount,e,allKeys_card]

/-- Every balanced labelled graph, with its centres temporarily named,
    has exactly one of its two role choices sorted. -/
theorem orient_balanced {g : Lab} {q : Nat} (v : g.Valid q q) :
    (g.CoSorted q q ∧ ¬g.flip.CoSorted q q) ∨
    (g.flip.CoSorted q q ∧ ¬g.CoSorted q q) := by
  have ne := (getClean v).ab
  simp [Lab.CoSorted,Lab.flip]
  omega

/-- For unmarked labelled graphs (OEIS convention), sorted centres in
    the equal degree case yield precisely one key per labelled edge set. -/
theorem unmarked_spectrum_census (p q t : Nat) (tp : 0<t) (tm : t≤p+q+1) :
    let E := freeKeys p q t
    let m := p+q+1
    E.Nodup ∧ E.length = freeCount p q t ∧
    (∀ c∈E, (decodeKey m t c).Valid p q ∧ (decodeKey m t c).CoSorted p q ∧
           dist (decodeKey m t c).a (decodeKey m t c).b=t) ∧
    (∀ g : Lab, g.Valid p q → g.CoSorted p q → dist g.a g.b=t →
      ∃ c∈E, g.Same (decodeKey m t c) ∧
        ∀ c'∈E, g.Same (decodeKey m t c') → c'=c) := by
  refine ⟨free_nd ..,free_card ..,?_,?_⟩
  · intro c hc
    obtain ⟨ok,sort⟩ := (free_mem tp tm c).mp hc
    exact ⟨code_valid tp tm ok,sort,key_weight tm⟩
  · intro g v ord wt
    obtain ⟨c,ok,eq⟩ := encode_any v wt
    have sorted : (decodeKey (p+q+1) t c).CoSorted p q := by
      intro h; rw [← eq.1,← eq.2.1]; exact ord h
    refine ⟨c,(free_mem tp tm _).mpr ⟨ok,sorted⟩,eq,?_⟩
    intro c' h' e'
    exact decode_inj tp tm ((free_mem tp tm _).mp h').1 ok (same_trans (same_sym e') eq)
#print axioms unmarked_spectrum_census
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List
/-- Prefix sum of valid supports for centre weights below the maximum. -/
def cumul : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k => cumul n k + ways n k
def cumulClosed (n r : Nat) :=
  let h := n/2
  let k := r/2
  if r%2=1 then binom h (k+1)
  else 2*binom h (k+1) + (n%2)*binom h k

private theorem half2 (h : Nat) : (h+h)/2=h := by omega
private theorem half2s (h : Nat) : (h+h+1)/2=h := by omega
private theorem rem2 (h : Nat) : (h+h)%2=0 := by omega
private theorem rem2s (h : Nat) : (h+h+1)%2=1 := by omega

private theorem hockey_even (h k : Nat) : cumul (h+h) (k+k) = 2*binom h (k+1) := by
  induction h with
  | zero => simp [cumul,binom]
  | succ h ih =>
    rw [show h+1+(h+1) = (h+h)+1+1 by omega, cumul, cumul, ih]
    simp [ways,half2,half2s,rem2,rem2s,binom]
    omega
private theorem hockey_odd (h k : Nat) : cumul (h+h) (k+k+1) = binom h (k+1) := by
  induction h with
  | zero => simp [cumul,binom]
  | succ h ih =>
    rw [show h+1+(h+1) = (h+h)+1+1 by omega, cumul, cumul, ih]
    simp [ways,half2,half2s,rem2,rem2s,binom]
    omega
private theorem parityForm (n : Nat) : (∃z,n=z+z) ∨ (∃z,n=z+z+1) := by
  by_cases e : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨n/2,by omega⟩
theorem cumul_closed (n r : Nat) : cumul n r = cumulClosed n r := by
  rcases parityForm n with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
    rcases parityForm r with ⟨k,rfl⟩|⟨k,rfl⟩
  · simp [cumulClosed,half2,rem2,hockey_even]
  · simp [cumulClosed,half2,half2s,rem2,rem2s,hockey_odd]
  · rw [cumul,hockey_even]
    simp [cumulClosed,ways,half2,half2s,rem2,rem2s]
  · rw [cumul,hockey_odd]
    simp [cumulClosed,ways,half2,half2s,rem2,rem2s]

/-- Total number of distinct labelled edge sets on 0,…,p+q+1
    with the indicated double-star shape (ordinary positive parameters).
    Constant number of binomial evaluations, not a sum over labelings. -/
def closedCount (p q : Nat) : Nat :=
  let N := p+q
  if p=q then 2*cumulClosed N q + ways N q
  else 2*(cumulClosed N p + cumulClosed N q) + ways N p + ways N q

def recordRow (p q t : Nat) := (freeKeys p q t).map (Prod.mk t)
def records (p q : Nat) : Nat → List (Nat × Key)
  | 0 => []
  | t+1 => records p q t ++ recordRow p q (t+1)

private theorem rec_len_lower (p q N : Nat) (hb : N≤p+q) :
    (records p q N).length =
      if p=q then 2*cumul N q else 2*(cumul N p + cumul N q) := by
  induction N with
  | zero => simp [records,cumul]
  | succ n ih =>
    have nn : n≤p+q := by omega
    have low : n+1<p+q+1 := by omega
    rw [records,length_append,ih nn]
    simp only [recordRow,length_map,free_card,freeCount,markedCount,if_pos low,cumul]
    by_cases eq : p=q <;> simp [eq] <;> omega

private theorem rec_len (p q : Nat) : (records p q (p+q+1)).length=closedCount p q := by
  rw [records,length_append,rec_len_lower p q (p+q) (by omega)]
  simp only [recordRow,length_map,free_card,freeCount,markedCount,closedCount,cumul_closed]
  by_cases eq : p=q <;> simp [eq] <;> omega

private theorem rec_mem (p q : Nat) : ∀ N t c,
    (t,c)∈records p q N ↔ 0<t ∧ t≤N ∧ c∈freeKeys p q t
  | 0,t,c => by simp [records]; omega
  | n+1,t,c => by
    rw [records,mem_append,rec_mem p q n]
    by_cases eq : t=n+1
    · subst t; simp [recordRow,mem_map]
    · have ne : n+1≠t := Ne.symm eq
      simp [recordRow,mem_map,ne]; omega

private theorem rec_nd (p q : Nat) : ∀ n, (records p q n).Nodup
  | 0 => by simp [records]
  | n+1 => by
    rw [records]; apply pairwise_append.mpr
    refine ⟨rec_nd p q n,?_,?_⟩
    · apply pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (free_nd ..)
    · rintro ⟨t,c⟩ hx y hy e
      subst y
      have nle := ((rec_mem ..).mp hx).2.1
      rcases mem_map.mp hy with ⟨k,_,eq⟩
      have E := congrArg Prod.fst eq
      change n+1=t at E
      omega

/-- COMPLETE GRAPH CENSUS. The duplicate-free list of records has the
    closed binomial size. Every member is a valid labelling; every valid
    graph in the chosen centre order is represented exactly once modulo
    the irrelevant order of leaves. The centre ordering loses no labelled
    edge set (orient_balanced) and is automatic for unequal degrees. -/
theorem all_bistars_census (p q : Nat) :
    let m := p+q+1
    let E := records p q m
    E.Nodup ∧ E.length = closedCount p q ∧
    (∀ i∈E, (decodeKey m i.1 i.2).Valid p q ∧ (decodeKey m i.1 i.2).CoSorted p q ∧
           dist (decodeKey m i.1 i.2).a (decodeKey m i.1 i.2).b = i.1) ∧
    (∀ g : Lab, g.Valid p q → g.CoSorted p q →
      ∃ i∈E, g.Same (decodeKey m i.1 i.2) ∧
        ∀ j∈E, g.Same (decodeKey m j.1 j.2) → j=i) := by
  refine ⟨rec_nd ..,rec_len ..,?_,?_⟩
  · rintro ⟨t,c⟩ hi
    rcases (rec_mem ..).mp hi with ⟨tp,tm,he⟩
    exact (unmarked_spectrum_census p q t tp tm).2.2.1 c he
  · intro g v sort
    let t := dist g.a g.b
    have am := boundV v g.a (vm.mpr (Or.inl rfl))
    have bm := boundV v g.b (vm.mpr (Or.inr (Or.inl rfl)))
    have ne := (getClean v).ab
    have tp : 0<t := by dsimp [t,dist]; split <;> omega
    have tm : t≤p+q+1 := by dsimp [t,dist]; split <;> omega
    obtain ⟨c,mem,eq,unique⟩ := (unmarked_spectrum_census p q t tp tm).2.2.2 g v sort rfl
    refine ⟨(t,c),(rec_mem ..).mpr ⟨tp,tm,mem⟩,eq,?_⟩
    rintro ⟨s,d⟩ hs hsame
    obtain ⟨sp,sm,hs'⟩ := (rec_mem ..).mp hs
    have w := ((unmarked_spectrum_census p q s sp sm).2.2.1 d hs').2.2
    rw [← hsame.1,← hsame.2.1] at w
    change t=s at w
    subst s
    exact Prod.ext rfl (unique d hs' hsame)
#print axioms all_bistars_census
end ResearchForge.DoubleStar
namespace ResearchForge.DoubleStar
/-- Literal equality of the two labelled adjacency relations. -/
def Lab.EqEdges (g h : Lab) : Prop := ∀ x y, g.Adj x y ↔ h.Adj x y
private def Lab.Hub (g : Lab) (x : Nat) := ∃ y z, y≠z ∧ g.Adj x y ∧ g.Adj x z
private theorem hubs_two {g : Lab} {p q : Nat} (v : g.Valid p q) (hp : 0<p) (hq : 0<q)
    (x : Nat) : g.Hub x ↔ x=g.a ∨ x=g.b := by
  have d := getClean v
  constructor
  · rintro ⟨y,z,ne,ey,ez⟩
    by_cases ha : x=g.a
    · exact Or.inl ha
    by_cases hb : x=g.b
    · exact Or.inr hb
    exfalso
    rcases ey with ⟨a,_⟩ | ⟨b,_⟩ | ⟨l,yv⟩ | ⟨r,yv⟩
    · exact ha a
    · exact hb b
    · exact ne (yv.trans (alone_leaf_L d l ez).symm)
    · exact ne (yv.trans (alone_leaf_R d r ez).symm)
  · rintro (rfl|rfl)
    · obtain ⟨u,hu⟩ := one_mem (l:=g.l) (by rw [v.1]; exact hp)
      exact ⟨g.b,u,fun e => d.bl (e ▸ hu),Or.inl ⟨rfl,Or.inl rfl⟩,Or.inl ⟨rfl,Or.inr hu⟩⟩
    · obtain ⟨u,hu⟩ := one_mem (l:=g.r) (by rw [v.2.1]; exact hq)
      exact ⟨g.a,u,fun e => d.ar (e ▸ hu),Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩),
             Or.inr (Or.inl ⟨rfl,Or.inr hu⟩)⟩

private theorem memL_adj {g : Lab} (d : Clean g) (x : Nat) :
    x∈g.l ↔ g.Adj g.a x ∧ x≠g.b := by
  have ba := Ne.symm d.ab
  simp [Lab.Adj,d.al,d.ar,d.ab,ba]
  constructor
  · intro h; exact ⟨Or.inr h,fun e => d.bl (e ▸ h)⟩
  · rintro ⟨h,n⟩; exact h.resolve_left n

private theorem memR_adj {g : Lab} (d : Clean g) (x : Nat) :
    x∈g.r ↔ g.Adj g.b x ∧ x≠g.a := by
  have ba := Ne.symm d.ab
  simp [Lab.Adj,d.bl,d.br,d.ab,ba]
  constructor
  · intro h; exact ⟨Or.inr h,fun e => d.ar (e ▸ h)⟩
  · rintro ⟨h,n⟩; exact h.resolve_left n

private theorem same_edges {g h : Lab} (s : g.Same h) : g.EqEdges h := by
  intro x y
  simp [Lab.Adj,s.1,s.2.1,s.2.2.1.mem_iff,s.2.2.2.mem_iff]

private theorem same_when_hubs {g h : Lab} (dg : Clean g) (dh : Clean h) (eq : g.EqEdges h)
    (a : g.a=h.a) (b : g.b=h.b) : g.Same h := by
  refine ⟨a,b,perm_by_support dg.ld dh.ld ?_,perm_by_support dg.rd dh.rd ?_⟩
  · intro x; rw [memL_adj dg,memL_adj dh,eq,a,b]
  · intro x; rw [memR_adj dg,memR_adj dh,eq,a,b]

private theorem edge_same_sort {g h : Lab} {p q : Nat} (v : g.Valid p q) (w : h.Valid p q)
    (hp : 0<p) (hq : 0<q) (og : g.CoSorted p q) (oh : h.CoSorted p q) (e : g.EqEdges h) :
    g.Same h := by
  have hubs (x : Nat) : (x=g.a ∨ x=g.b) ↔ (x=h.a ∨ x=h.b) := by
    rw [←hubs_two v hp hq,←hubs_two w hp hq]; unfold Lab.Hub
    constructor
    · rintro ⟨y,z,ne,ey,ez⟩; exact ⟨y,z,ne,(e x y).mp ey,(e x z).mp ez⟩
    · rintro ⟨y,z,ne,ey,ez⟩; exact ⟨y,z,ne,(e x y).mpr ey,(e x z).mpr ez⟩
  have da := (getClean v).ab
  rcases (hubs g.a).mp (Or.inl rfl) with a|a <;>
    rcases (hubs g.b).mp (Or.inr rfl) with b|b
  · exact (da (a.trans b.symm)).elim
  · exact same_when_hubs (getClean v) (getClean w) e a b
  · have f := flip_valid w
    have s := same_when_hubs (getClean v) (getClean f)
                 (fun x y => (e x y).trans (flip_adj h x y).symm) a b
    have lng := s.2.2.1.length_eq
    change g.l.length = h.r.length at lng
    have pq : p=q := v.1.symm.trans (lng.trans w.2.1)
    have u := og pq
    have z := oh pq
    omega
  · exact (da (a.trans b.symm)).elim

/-- Closed census of distinct labelled adjacency relations, not encodings.
    The subject graph need not have marked or presorted centres. -/
theorem labelled_edge_set_census (p q : Nat) (hp : 0<p) (hq : 0<q) :
    let m := p+q+1
    let E := records p q m
    E.Nodup ∧ E.length=closedCount p q ∧
    (∀ i∈E, (decodeKey m i.1 i.2).Valid p q) ∧
    (∀ g : Lab, g.Valid p q → ∃ i∈E, g.EqEdges (decodeKey m i.1 i.2) ∧
        ∀ j∈E, g.EqEdges (decodeKey m j.1 j.2) → j=i) := by
  obtain ⟨nd,len,vals,all⟩ := all_bistars_census p q
  refine ⟨nd,len,fun i hi => (vals i hi).1,?_⟩
  intro g v
  have choose (h : Lab) (w : h.Valid p q) (o : h.CoSorted p q) (f : g.EqEdges h) :
      ∃ i∈records p q (p+q+1), g.EqEdges (decodeKey (p+q+1) i.1 i.2) ∧
        ∀ j∈records p q (p+q+1), g.EqEdges (decodeKey (p+q+1) j.1 j.2) → j=i := by
    obtain ⟨i,hi,matchI,uniq⟩ := all h w o
    refine ⟨i,hi,fun x y => (f x y).trans (same_edges matchI x y),?_⟩
    intro j hj ej
    exact uniq j hj (edge_same_sort w (vals j hj).1 hp hq o (vals j hj).2.1
                            (fun x y => (f x y).symm.trans (ej x y)))
  by_cases o : g.CoSorted p q
  · exact choose g v o (fun _ _ => Iff.rfl)
  · have pq : p=q := by
      by_cases hn : p=q
      · exact hn
      · exact (o (fun he => (hn he).elim)).elim
    subst p
    have rev := (orient_balanced v).resolve_left (fun u => o u.1)
    exact choose g.flip (flip_valid v) rev.1 (fun x y => (flip_adj g x y).symm)
#print axioms labelled_edge_set_census
end ResearchForge.DoubleStar
namespace ResearchForge.DoubleStar
open List
private theorem no_unit_bridge {g : Lab} {p q : Nat} (v : g.Valid p q) (hp : p>0) (hq : q>0) :
    dist g.a g.b ≠ 1 := by
  intro eq
  obtain ⟨k,h,_,_⟩ := (bistar_spectrum_census p q 1 (by decide) (by omega)).2.2.2 g v eq
  cases p <;> cases q <;> try omega
  simp [allKeys,tagList,symSets] at h

private theorem leafset_support {g : Lab} {p q : Nat} (v : g.Valid p q) (x : Nat) :
    x∈g.l++g.r ↔ x≤p+q+1 ∧ x≠g.a ∧ x≠g.b := by
  have clean := getClean v
  have all : x∈g.verts ↔ x≤p+q+1 := by
    rw [v.2.2.1.mem_iff,mem_range'_1]; omega
  constructor
  · intro hx
    have h := mem_append.mp hx
    have vert : x∈g.verts := vm.mpr (Or.inr (Or.inr h))
    refine ⟨all.mp vert,?_,?_⟩
    · rintro rfl; exact h.elim clean.al clean.ar
    · rintro rfl; exact h.elim clean.bl clean.br
  · rintro ⟨le,neA,neB⟩
    have f := vm.mp (all.mpr le)
    exact mem_append.mpr ((f.resolve_left neA).resolve_left neB)

/-- For one valid labeling the canonical leaf-block constraint is exactly
    the event that its bridge receives the largest edge weight. -/
theorem contiguous_iff_maximum_bridge {g : Lab} {p q : Nat}
    (v : g.Valid p q) (hp : 0<p) (hq : 0<q) :
    (∃ s, (g.l++g.r).Perm (range' s (p+q))) ↔ dist g.a g.b=p+q+1 := by
  have a := boundV v g.a (vm.mpr (Or.inl rfl))
  have b := boundV v g.b (vm.mpr (Or.inr (Or.inl rfl)))
  have ne := (getClean v).ab
  have not1 := no_unit_bridge v hp hq
  constructor
  · rintro ⟨s,h⟩
    have B (x : Nat) : (x≤p+q+1 ∧ x≠g.a ∧ x≠g.b) ↔ s≤x ∧ x<s+(p+q) := by
      rw [←leafset_support v, h.mem_iff, mem_range'_1]
    have last := (B (s+(p+q)-1)).mpr (by omega)
    have ca := (B g.a).mpr
    have cb := (B g.b).mpr
    have ra : ¬(s≤g.a ∧ g.a<s+(p+q)) := fun h => (ca h).2.1 rfl
    have rb : ¬(s≤g.b ∧ g.b<s+(p+q)) := fun h => (cb h).2.2 rfl
    by_cases c : g.a ≤ g.b <;> simp only [dist,c,if_true,if_false] at not1 ⊢ <;> omega
  · intro eq
    refine ⟨1,perm_by_support ?_ (nodup_range' ..) ?_⟩
    · have d := (v.2.2.1.nodup_iff.mpr (nodup_range' 0 (p+q+2)))
      exact (nodup_cons.mp (nodup_cons.mp d).2).2
    · intro x
      rw [leafset_support v,mem_range'_1]
      dsimp [dist] at eq
      split at eq <;> omega
#print axioms contiguous_iff_maximum_bridge
end ResearchForge.DoubleStar
namespace ResearchForge.DoubleStar
private theorem choose_pos : ∀ n r : Nat, 0<binom n r ↔ r≤n
  | 0,0 => by decide
  | 0,_+1 => by simp [binom]
  | n+1,0 => by simp [binom]
  | n+1,r+1 => by
    have ih := choose_pos n r
    have ih2 := choose_pos n (r+1)
    rw [binom]
    omega

private theorem k_pos (t r : Nat) (ht : 0<t) :
    0<ways (t-1) r ↔ r<t ∧ (t%2=0 ∨ r%2=0) := by
  unfold ways
  split
  · omega
  · rw [choose_pos];omega

/-- Exact set of attainable central weights, not merely a parity obstruction. -/
theorem central_weight_attainable (p q t : Nat) (tp : 0<t) (tm : t≤p+q+1) :
    (∃ g : Lab, g.Valid p q ∧ dist g.a g.b=t) ↔
    (p<t ∧ (t%2=0 ∨ p%2=0)) ∨ (q<t ∧ (t%2=0 ∨ q%2=0)) := by
  have c := bistar_spectrum_census p q t tp tm
  have equivalent : (∃ g : Lab, g.Valid p q ∧ dist g.a g.b=t) ↔ 0<(allKeys p q t).length := by
    constructor
    · rintro ⟨g,v,h⟩
      obtain ⟨k,mem,_,_⟩ := c.2.2.2 g v h
      cases he : allKeys p q t with
      | nil => simp [he] at mem
      | cons x y => simp
    · intro ht
      have ex : ∃ k, k∈allKeys p q t := by
        cases he : allKeys p q t with
        | nil => simp [he] at ht
        | cons k ks => exact ⟨k,by simp⟩
      obtain ⟨k,mem⟩ := ex
      exact ⟨_,c.2.2.1 k mem⟩
  rw [equivalent,c.2.1]
  have u := k_pos t p tp
  have v := k_pos t q tp
  unfold markedCount
  split <;> omega
#print axioms central_weight_attainable
end ResearchForge.DoubleStar
namespace ResearchForge.DoubleStar
private theorem binom_self (n : Nat) : binom n n = 1 := by
  have high (a : Nat) : ∀ b, a<b → binom a b=0 := by
    induction a with
    | zero => intro b h; cases b <;> simp_all [binom]
    | succ a ih =>
      intro b h
      cases b with
      | zero => omega
      | succ b => simp [binom,ih b (by omega),ih (b+1) (by omega)]
  induction n with
  | zero => rfl
  | succ n ih => simp [binom,ih,high n (n+1) (by omega)]

private theorem binom_symmetric (x y : Nat) : binom (x+y) x = binom (x+y) y := by
  induction x generalizing y with
  | zero => rw [Nat.zero_add,show binom y 0=1 by cases y <;> rfl,binom_self]
  | succ x ih =>
    induction y with
    | zero => simpa only [Nat.add_zero] using binom_self (x+1)
    | succ y ih2 =>
      have u := ih (y+1)
      have v := ih2
      rw [show x+1+y = x+(y+1) by omega] at v
      rw [show x+1+(y+1) = (x+(y+1))+1 by omega]
      rw [binom,binom,u,v]
      omega

/-- Closed balanced subsequences. For n=4k (k≥1), the count is exactly
    the central binomial coefficient. Adjacent n=4k+1 and n=4k+2 coincide.
    n=4k+3 has its own combination of adjacent binomials. -/
def balancedCount (n : Nat) : Nat :=
  if n=2 then 1 else if n=3 then 2 else closedCount ((n-2)/2) ((n-1)/2)

private theorem ss_odd (k : Nat) :
    closedCount (2*k+1) (2*k+1) = 2*binom (2*k+1) (k+1) := by
  let a := 2*k+1
  change closedCount a a = _
  simp [closedCount,cumulClosed,ways, show a%2=1 by dsimp [a];omega,
        show (a+a)%2=0 by omega, show (a+a)/2=2*k+1 by dsimp [a];omega,
        show a/2=k by dsimp [a];omega]

private theorem ss_even (k : Nat) :
    closedCount (2*k) (2*k) = 4*binom (2*k) (k+1) + binom (2*k) k := by
  let a := 2*k
  change closedCount a a = _
  simp [closedCount,cumulClosed,ways, show a%2=0 by dsimp [a];omega,
        show (a+a)%2=0 by omega, show (a+a)/2=2*k by dsimp [a];omega,
        show a/2=k by dsimp [a];omega]
  omega

private theorem ss_odd_even (k : Nat) :
    closedCount (2*k+1) (2*(k+1)) =
    4*binom (2*(k+1)) (k+1+1) + binom (2*(k+1)) (k+1) := by
  let a := 2*k+1
  let b := 2*(k+1)
  change closedCount a b = _
  have ne : a≠b := by dsimp [a,b];omega
  simp only [closedCount,cumulClosed,ways,if_neg ne,
     show a%2=1 by dsimp [a];omega,show b%2=0 by dsimp [b];omega,
     show (a+b)%2=1 by dsimp [a,b];omega,show (a+b)/2=2*k+1 by dsimp [a,b];omega,
     show a/2=k by dsimp [a];omega,show b/2=k+1 by dsimp [b];omega]
  simp only [if_true,if_false,Nat.zero_ne_one,Nat.one_ne_zero,false_and,and_true,Nat.one_mul]
  rw [show 2*(k+1)=(2*k+1)+1 by omega,
      show binom ((2*k+1)+1) (k+1+1)=binom (2*k+1) (k+1)+binom (2*k+1) (k+1+1) by rfl,
      show binom ((2*k+1)+1) (k+1)=binom (2*k+1) k+binom (2*k+1) (k+1) by rfl]
  omega

private theorem ss_even_odd (k : Nat) :
    closedCount (2*k) (2*k+1) =
     6*binom (2*k) (k+1) + 4*binom (2*k) k := by
  let a := 2*k
  let b := 2*k+1
  change closedCount a b = _
  have ne : a≠b := by dsimp [a,b];omega
  simp [closedCount,cumulClosed,ways,ne,
     show a%2=0 by dsimp [a];omega,show b%2=1 by dsimp [b];omega,
     show (a+b)%2=1 by dsimp [a,b];omega,show (a+b)/2=2*k by dsimp [a,b];omega,
     show a/2=k by dsimp [a];omega,show b/2=k by dsimp [b];omega]
  omega

theorem balanced_four_classes (k : Nat) (hk : 0<k) :
    balancedCount (4*k)=binom (2*k) k ∧
    balancedCount (4*k+1)=4*binom (2*k) (k+1)+binom (2*k) k ∧
    balancedCount (4*k+2)=balancedCount (4*k+1) ∧
    balancedCount (4*k+3)=6*binom (2*k) (k+1)+4*binom (2*k) k := by
  cases k with
  | zero => omega
  | succ j =>
    let k := j+1
    change balancedCount (4*k)=_ ∧ balancedCount (4*k+1)=_ ∧ balancedCount (4*k+2)=_ ∧ balancedCount (4*k+3)=_
    have n0 : balancedCount (4*k)=2*binom (2*j+1) k := by
      simp only [balancedCount,if_neg (show 4*k≠2 by omega),if_neg (show 4*k≠3 by omega),
        show (4*k-2)/2=2*j+1 by dsimp [k];omega,show (4*k-1)/2=2*j+1 by dsimp [k];omega,ss_odd,k]
    have n1 : balancedCount (4*k+1)=4*binom (2*k) (k+1) + binom (2*k) k := by
      simp only [balancedCount,if_neg (show 4*k+1≠2 by omega),if_neg (show 4*k+1≠3 by omega),
        show (4*k+1-2)/2=2*j+1 by dsimp [k];omega, show (4*k+1-1)/2=2*k by omega]
      exact ss_odd_even j
    have n2 : balancedCount (4*k+2)=4*binom (2*k) (k+1) + binom (2*k) k := by
      simp only [balancedCount,if_neg (show 4*k+2≠2 by omega),if_neg (show 4*k+2≠3 by omega),
        show (4*k+2-2)/2=2*k by omega, show (4*k+2-1)/2=2*k by omega,ss_even]
    have n3 : balancedCount (4*k+3)=6*binom (2*k) (k+1) + 4*binom (2*k) k := by
      simp only [balancedCount,if_neg (show 4*k+3≠2 by omega),if_neg (show 4*k+3≠3 by omega),
        show (4*k+3-2)/2=2*k by omega,show (4*k+3-1)/2=2*k+1 by omega,ss_even_odd]
    refine ⟨?_,n1,n2.trans n1.symm,n3⟩
    have sym := binom_symmetric j (j+1)
    rw [show j+(j+1)=2*j+1 by omega] at sym
    calc
      balancedCount (4*k) = 2*binom (2*j+1) (j+1) := n0
      _ = binom (2*j+1) j + binom (2*j+1) (j+1) := by omega
      _ = binom ((2*j+1)+1) (j+1) := rfl
      _ = binom (2*(j+1)) (j+1) := by rw [show 2*(j+1)=(2*j+1)+1 by omega]
#print axioms balanced_four_classes
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- Fixed point of view: at n=12 the ordered labels a<b of the two degree-six
    centres identify the two sides of a labelled graph, with no permutation
    of individual leaves being counted. -/
private def fill (a b : Nat) : List Nat → Nat → Nat → List Nat → Nat
  | [], l, r, _ => if l=0 ∧ r=0 then 1 else 0
  | x::xs, l, r, used =>
    (if l>0 ∧ dist a x ∉ used then fill a b xs (l-1) r (dist a x :: used) else 0) +
    (if r>0 ∧ dist b x ∉ used then fill a b xs l (r-1) (dist b x :: used) else 0)

def b55slice (a b : Nat) : Nat :=
  fill a b ((range 12).filter (fun x => x != a && x != b)) 5 5 [dist a b]

def b55row (a : Nat) : Nat := Nat.sum <| ((range 12).filter (fun b => a<b)).map (b55slice a)
def b55total : Nat := Nat.sum <| (range 12).map b55row

set_option maxHeartbeats 0
set_option maxRecDepth 10000
private theorem b55_r0 : b55row 0 = 10 := by decide
private theorem b55_r1 : b55row 1 = 6 := by decide
private theorem b55_r2 : b55row 2 = 0 := by decide
private theorem b55_r3 : b55row 3 = 3 := by decide
private theorem b55_r4 : b55row 4 = 0 := by decide
private theorem b55_r5 : b55row 5 = 1 := by decide
private theorem b55_r6 : b55row 6 = 0 := by decide
private theorem b55_r7 : b55row 7 = 0 := by decide
private theorem b55_r8 : b55row 8 = 0 := by decide
private theorem b55_r9 : b55row 9 = 0 := by decide
private theorem b55_r10 : b55row 10 = 0 := by decide
private theorem b55_r11 : b55row 11 = 0 := by decide
/-- Kernel reduction of every possible unordered centre pair and every side choice. -/
theorem balanced_bistar_twelve : b55total = 20 := by
  change Nat.sum [b55row 0,b55row 1,b55row 2,b55row 3,b55row 4,b55row 5,b55row 6,b55row 7,b55row 8,b55row 9,b55row 10,b55row 11] = 20
  rw [b55_r0,b55_r1,b55_r2,b55_r3,b55_r4,b55_r5,b55_r6,b55_r7,b55_r8,b55_r9,b55_r10,b55_r11]
  rfl
#print axioms balanced_bistar_twelve
end ResearchForge.DoubleStar

namespace ResearchForge.DoubleStar
open List

/-- For individual valid labelings as well: if both sides have at least two
    leaves, arbitrary minimum DGL is exactly maximal-weight membership. -/
theorem large_DGL_iff_maximum {g : Lab} {p q : Nat}
    (v : g.Valid p q) (hp : 2≤p) (hq : 2≤q) :
    (∃ k C, g.DomColor k C ∧ g.MinDom k ∧ g.Blocks C) ↔ dist g.a g.b=p+q+1 := by
  have H := contiguous_iff_maximum_bridge v (by omega) (by omega)
  constructor
  · rintro ⟨k,C,hc,hm,hb⟩
    exact H.mp (interval_of_large hp hq v hc hm hb)
  · intro e
    obtain ⟨s,spec⟩ := H.mpr e
    have d := getClean v
    refine ⟨3,paint g.a g.b,admissible d,min_three v (by omega) (by omega),?_⟩
    apply paint_blocks d.ab (rest:=g.l++g.r) (s:=s) Perm.rfl
    · simp [d.al,d.ar]
    · simp [d.bl,d.br]
    · simpa [v.1,v.2.1] using spec
#print axioms large_DGL_iff_maximum
end ResearchForge.DoubleStar
