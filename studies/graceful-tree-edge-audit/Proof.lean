import Tripod
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Tripod
structure Valid (m d x y z:Nat) (s a b c:List Nat):Prop where
  novel : clean s a b c
  unique : uniqueDiffs x y z a b c
  oa : ordered m d x a
  ob : ordered m d y b
  oc : ordered m d z c
  cov : cover d x y z a b c
  count : a.length+b.length+c.length=d

theorem rotate_perm (a b c:List Nat): (a++(b++c)).Perm (b++(c++a)):=by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=a) (l₂:=b++c))
theorem Valid.rotate {m d x y z:Nat} {s a b c:List Nat} (h:Valid m d x y z s a b c):
    Valid m d y z x s b c a:=by
  refine ⟨?_,?_,h.ob,h.oc,h.oa,?_,by have:=h.count;omega⟩
  · exact ((rotate_perm a b c).append_left s).nodup h.novel
  · exact (rotate_perm _ _ _).nodup h.unique
  · intro i hi hd; rcases h.cov i hi hd with l|mid|r
    · exact Or.inr (Or.inr l)
    · exact Or.inl mid
    · exact Or.inr (Or.inl r)

theorem peelA {m d x y z v:Nat} {s a b c:List Nat} (h:Valid m (d+1) x y z s (v::a) b c)
    (hd:delta x v=d+1) : v∉s ∧ Valid m d v y z (v::s) a b c:=by
  have nod:(v::(s++(a++(b++c)))).Nodup:=by
    exact (List.perm_middle (a:=v) (l₁:=s) (l₂:=a++(b++c))).nodup h.novel
  have ed:(delta x v::(diffs v a++(diffs y b++diffs z c))).Nodup:=h.unique
  have miss:= (List.nodup_cons.mp ed).1
  have mb:d+1∉diffs y b:=by intro e;apply miss;rw [hd];simp [e]
  have mc:d+1∉diffs z c:=by intro e;apply miss;rw [hd];simp [e]
  have ha:=h.oa.2.2.2;rw [hd] at ha
  constructor
  · intro mem;exact (List.nodup_cons.mp nod).1 (by simp [mem])
  refine ⟨nod,(List.nodup_cons.mp ed).2,by simpa using ha,shrink h.ob mb,shrink h.oc mc,?_,?_⟩
  · intro i hi hi';rcases h.cov i hi (by omega) with l|mid|r
    · rcases List.mem_cons.mp l with e|e
      · omega
      · exact Or.inl e
    · exact Or.inr (Or.inl mid)
    · exact Or.inr (Or.inr r)
  · have:=h.count;simp only [List.length_cons] at this;omega

theorem scan_complete {m d x y z:Nat} {s a b c:List Nat} (h:Valid m d x y z s a b c):
    scan m d a.length b.length c.length x y z s=true:=by
  induction d generalizing x y z s a b c with
  | zero=>simp [scan,h.count]
  | succ d ih =>
    rcases h.cov (d+1) (by omega) (by omega) with p|p|p
    · obtain ⟨v,t,rfl,e⟩:=top h.oa p
      have ⟨hf,ht⟩:=peelA h e
      have g:next m (d+1) (v::t).length x s
          (fun v' => scan m d ((v::t).length-1) b.length c.length v' y z (v'::s))=true:=
        next_true (by simp) h.oa.1 e hf (by simpa using ih ht)
      simp only [scan,g,Bool.true_or]
    · obtain ⟨v,t,rfl,e⟩:=top h.ob p
      have ⟨hf,ht⟩:=peelA h.rotate e
      have g:next m (d+1) (v::t).length y s
          (fun v' => scan m d a.length ((v::t).length-1) c.length x v' z (v'::s))=true:=
        next_true (by simp) h.ob.1 e hf (by simpa using ih ht.rotate.rotate)
      simp only [scan,g,Bool.or_true,Bool.true_or]
    · obtain ⟨v,t,rfl,e⟩:=top h.oc p
      have ⟨hf,ht⟩:=peelA h.rotate.rotate e
      have g:next m (d+1) (v::t).length z s
          (fun v' => scan m d a.length b.length ((v::t).length-1) x y v' (v'::s))=true:=
        next_true (by simp) h.oc.1 e hf (by simpa using ih ht.rotate)
      simp only [scan,g,Bool.or_true]
end Tripod
