import History
namespace IntervalGraft.Fixed12
open List

/-- Swap numerical ranks i and j without changing any named vertex or edge. -/
def exchange (xs : List Nat) (i j : Nat) : List Nat :=
  (List.range xs.length).map fun k => xs[if k=i then j else if k=j then i else k]?.getD 12

/-- Exactly one genuine transposition at some intermediate stage (including the last).
    The post-exchange labeling must itself be ordinary graceful. Indices can be
    assumed i<j since they denote an unordered transposition. -/
inductive WithExchange (T : List Edge) : Nat→Nat→Prop where
  | reset {n c i j : Nat} (h : History T n c) (ij : i<j) (jn : j<n)
      (ok : (wts (active T (exchange (unpack n c) i j))).Perm (ones (n-1))) :
      WithExchange T n (pack (exchange (unpack n c) i j))
  | grow {n c g v u : Nat} (prev : WithExchange T n c) (vg : v<12) (hg : g≤n)
      (fresh : v∉unpack n c) (par : attached T (unpack n c) v=[u])
      (old : (wts (active T (unpack n c))).Perm (ones (n-1)))
      (nw : (wts (graft g 1 u 0 (active T (unpack n c)) [])).Perm (ones n)) :
      WithExchange T (n+1) (pack (ins g v (unpack n c)))

def exchanges (T : List Edge) (n c : Nat) : List Nat :=
  (List.range n).bind fun j => (List.range j).filterMap fun i =>
    let ys := exchange (unpack n c) i j
    if (wts (active T ys)).Perm (ones (n-1)) then some (pack ys) else none

theorem exchange_mem (T : List Edge) {n c i j : Nat} (ij : i<j) (jn : j<n)
    (ok : (wts (active T (exchange (unpack n c) i j))).Perm (ones (n-1))) :
    pack (exchange (unpack n c) i j)∈exchanges T n c := by
  apply List.mem_bind.mpr
  refine ⟨j,List.mem_range.mpr jn,List.mem_filterMap.mpr ⟨i,List.mem_range.mpr ij,?_⟩⟩
  simp [ok]

def exchangeAdmits (T : List Edge) (tab : Nat→List Nat) (n c : Nat) : Bool :=
  (exchanges T n c).all (fun d => (tab n).contains d)

theorem exchangeClosed_of_all (T : List Edge) (pureTab tab : Nat→List Nat) (n : Nat)
    (h : (pureTab n).all (exchangeAdmits T tab n)=true) :
    ∀ c∈pureTab n, ∀ d∈exchanges T n c,d∈tab n := by
  intro c hc d hd
  have h' := List.all_eq_true.mp h c hc
  simpa using List.all_eq_true.mp h' d hd

theorem exchange_covered (T : List Edge) (pureTab tab : Nat→List Nat)
    (p : ∀ n c, History T n c → n≤12 → 1≤n ∧ c∈pureTab n)
    (x : ∀ n, 1≤n → n≤12 → ∀ c∈pureTab n, ∀ d∈exchanges T n c, d∈tab n)
    (k : ∀ n, 1≤n → n<12 → ∀ c∈tab n, ∀ d∈kids T n c,d∈tab (n+1))
    {n c : Nat} (hist : WithExchange T n c) (lim : n≤12) : 1≤n ∧ c∈tab n := by
  induction hist with
  | @reset n c i j h ij jn ok =>
    obtain ⟨pos,mem⟩ := p n c h lim
    exact ⟨pos,x n pos lim c mem _ (exchange_mem T ij jn ok)⟩
  | @grow n c g v u _prev vg hg fresh par old nw ih =>
    obtain ⟨pos,mem⟩ := ih (by omega)
    exact ⟨by omega,k n pos (by omega) c mem _ (child_mem T pos vg hg fresh par old nw)⟩

#print axioms exchange_covered
/-- A finite history with NO bound on the number of graceful transpositions;
    old numerical ranks otherwise only change by the leaf insertion rule. -/
inductive Flexible (T : List Edge) : Nat→Nat→Prop where
  | one (v : Nat) (hv : v<12) : Flexible T 1 v
  | reset {n c i j : Nat} (prev : Flexible T n c) (ij : i<j) (jn : j<n)
      (ok : (wts (active T (exchange (unpack n c) i j))).Perm (ones (n-1))) :
      Flexible T n (pack (exchange (unpack n c) i j))
  | grow {n c g v u : Nat} (prev : Flexible T n c) (vg : v<12) (hg : g≤n)
      (fresh : v∉unpack n c) (par : attached T (unpack n c) v=[u])
      (old : (wts (active T (unpack n c))).Perm (ones (n-1)))
      (nw : (wts (graft g 1 u 0 (active T (unpack n c)) [])).Perm (ones n)) :
      Flexible T (n+1) (pack (ins g v (unpack n c)))

theorem flexible_covered (T : List Edge) (tab : Nat→List Nat)
    (start : ∀ v,v<12 → v∈tab 1)
    (x : ∀ n, 1≤n → n≤12 → ∀ c∈tab n, ∀ d∈exchanges T n c,d∈tab n)
    (k : ∀ n, 1≤n → n<12 → ∀ c∈tab n, ∀ d∈kids T n c,d∈tab (n+1))
    {n c : Nat} (hist : Flexible T n c) (lim : n≤12) : 1≤n ∧ c∈tab n := by
  induction hist with
  | one v hv => exact ⟨by decide,start v hv⟩
  | @reset n c i j _prev ij jn ok ih =>
    obtain ⟨pos,mem⟩ := ih lim
    exact ⟨pos,x n pos lim c mem _ (exchange_mem T ij jn ok)⟩
  | @grow n c g v u _prev vg hg fresh par old nw ih =>
    obtain ⟨pos,mem⟩ := ih (by omega)
    exact ⟨by omega,k n pos (by omega) c mem _ (child_mem T pos vg hg fresh par old nw)⟩
#print axioms flexible_covered
end IntervalGraft.Fixed12
