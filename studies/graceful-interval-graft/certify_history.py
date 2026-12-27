#!/usr/bin/env python3
"""Generate and check a sharded Lean 4.12.0 certificate for S(5,3,3).
Untrusted Python only proposes a set of reachable states. Lean checks its closure:
even a faulty Python generator cannot prove a false no-History statement."""
import argparse,concurrent.futures,os,shutil,subprocess,tempfile,time
from pathlib import Path
from target_dp import E,grow_edges,grow_exchange
p=argparse.ArgumentParser();p.add_argument("--lean",default="lean");p.add_argument("--jobs",type=int,default=1)
p.add_argument("--shape",choices=("tripod","fork0","fork2","fork3","all"),default="tripod")
p.add_argument("--exchange",action="store_true",help="also forbid one arbitrary transposition; tripod/fork2 only")
p.add_argument("--unlimited",action="store_true",help="also allow arbitrarily many graceful rank transpositions")
a=p.parse_args();lean=str(Path(shutil.which(a.lean) or a.lean).resolve())
src=Path(__file__).resolve().parent;start=time.monotonic()
targets={"tripod":E,
  "fork0":[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(8,9),(9,10),(9,11)],
  "fork2":[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9),(6,10),(9,11)],
  "fork3":[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(7,9),(8,10),(9,11)]}
if a.shape=="all":
    for shape in (["tripod","fork2"] if a.exchange or a.unlimited else targets):subprocess.run([os.sys.executable,__file__,"--lean",lean,"--jobs",str(a.jobs),"--shape",shape]+(["--exchange"] if a.exchange else [])+(["--unlimited"] if a.unlimited else []),check=True)
    raise SystemExit
shape=a.shape;layers=grow_edges(targets[shape]);sets={"pure":layers}
if a.unlimited:
    if a.exchange or shape not in ("tripod","fork2"):raise SystemExit("Use --unlimited alone for tripod/fork2")
    while True:
        old=sets["pure"];new=[sorted(set(a)|set(b))for a,b in zip(old,grow_exchange(targets[shape],old))]
        if new==old:break
        sets["pure"]=new
    assert not sets["pure"][-1];print("transposition-closed layer sizes:",list(map(len,sets["pure"][1:])),flush=True)
if a.exchange:
    if shape not in ("tripod","fork2"):raise SystemExit("This target has an explicit one-transposition repair.")
    sets["swapped"]=grow_exchange(targets[shape],layers)
    assert not sets["swapped"][-1]
def pack(xs):return sum(x<<(4*i)for i,x in enumerate(xs))
with tempfile.TemporaryDirectory(prefix="rf-tripod-kernel-") as tmp:
    d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d))
    def run(name,code=None):
        if code is None:shutil.copy(src/(name+".lean"),d/(name+".lean"))
        else:(d/(name+".lean")).write_text(code)
        q=subprocess.run([lean,"-j1","-M1600","-s65536","-t0","-o",name+".olean",name+".lean"],
             cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if q.returncode or "warning:" in q.stdout or "sorryAx" in q.stdout:raise RuntimeError(f"{name} ({q.returncode}): {q.stdout}")
        return q.stdout
    print(subprocess.check_output([lean,"--version"],text=True).strip(),flush=True)
    print(run("Graft")+run("History")+(run("Exchange") if a.exchange or a.unlimited else ""),end="",flush=True)
    pre="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace IntervalGraft.Fixed12.Certificate\n"
    end="end IntervalGraft.Fixed12.Certificate\n"
    chunks={};groups={}
    data="import "+("Exchange" if a.exchange or a.unlimited else "History")+"\n"+pre+f"abbrev treeTarget := {shape}\n"
    for key,layers in sets.items():
        for n in range(1,13):
            seq=sorted(map(pack,layers[n]));groups[key,n]=[]
            for i in range(0,len(seq),4):
                name=f"c{key}{n}x{i//4}";chunks[name]=(key,n,seq[i:i+4]);groups[key,n].append(name)
                data+=f"def {name} : List Nat := {seq[i:i+4]}\n"
        data+=f"def tab{key} : Nat→List Nat\n"+"".join(f"  | {n} => "+" ++ ".join(groups[key,n])+"\n"for n in range(1,13) if groups[key,n])+"  | _ => []\n"
    run("Chart",data+end)
    specs=[("P","pure","admissible treeTarget tabpure")]
    if a.exchange:specs +=[("F","pure","exchangeAdmits treeTarget tabswapped"),("X","swapped","admissible treeTarget tabswapped")]
    if a.unlimited:specs += [("U","pure","exchangeAdmits treeTarget tabpure")]
    tasks=[(name,n,tag,pred) for tag,key,pred in specs for name,(k,n,_) in chunks.items() if k==key]
    def job(entry):
        name,n,tag,pred=entry
        run("H"+tag+name,"import Chart\n"+pre+f"theorem ok{tag}{name} : {name}.all ({pred} {n})=true := by decide\n"+end)
        return name
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,min(5,a.jobs)))as ex:
        for j,name in enumerate(ex.map(job,tasks),1):
            if j%48==0:print(f"{j}/{len(tasks)} kernel checks in {time.monotonic()-start:.1f}s",flush=True)
    agg="".join("import H"+tag+name+"\n"for name,_,tag,_ in tasks)+pre
    for tag,key,pred in specs:
        for n in range(1,13):
            parts=groups[key,n]
            agg+=f"private theorem layer{tag}{n} : (tab{key} {n}).all ({pred} {n})=true := by\n"
            if not parts:agg+="  rfl\n";continue
            agg+="  change ("+" ++ ".join(parts)+f").all ({pred} {n})=true\n  simp only [List.all_append, "+", ".join("ok"+tag+k for k in parts)+", Bool.and_self]\n"
        if tag in ("F","U"):
            dst="tabswapped" if tag=="F" else "tabpure"
            agg+=f"private theorem closed{tag} : ∀ n, 1≤n → n≤12 → ∀ c ∈ tabpure n, ∀ d ∈ exchanges treeTarget n c, d∈{dst} n\n  | 0,h,_ => by omega\n"+"".join(f"  | {n},_,_ => exchangeClosed_of_all treeTarget tabpure {dst} {n} layer{tag}{n}\n"for n in range(1,13))+"  | n+13,_,h => by omega\n";continue
        agg+=f"private theorem closed{tag} : ∀ n, 1≤n → n<12 → ∀ c ∈ tab{key} n, ∀ d ∈ kids treeTarget n c, d∈tab{key} (n+1)\n  | 0,h,_ => by omega\n"+"".join(f"  | {n},_,_ => closed_of_all treeTarget tab{key} {n} layer{tag}{n}\n"for n in range(1,12))+"  | n+12,_,h => by omega\n"
    agg+='''private theorem start (v : Nat) (hv : v<12) : v∈tabpure 1 := by
  rw [show tabpure 1=List.range 12 by decide]
  exact List.mem_range.mpr hv
theorem TARGET_no_rank_preserving_history (c : Nat) : ¬ History treeTarget 12 c := by
  intro h
  have m := (covered treeTarget tabpure start closedP h (by decide)).2
  change c∈([]:List Nat) at m
  exact List.not_mem_nil c m
#print axioms TARGET_no_rank_preserving_history
'''
    if a.exchange:agg+='''theorem TARGET_no_single_transposition (c : Nat) : ¬ WithExchange treeTarget 12 c := by
  intro h
  have m := (exchange_covered treeTarget tabpure tabswapped (fun _ _ => covered treeTarget tabpure start closedP)
    closedF closedX h (by decide)).2
  change c∈([]:List Nat) at m
  exact List.not_mem_nil c m
#print axioms TARGET_no_single_transposition
'''
    if a.unlimited:agg+='''theorem TARGET_no_transposition_history (c : Nat) : ¬ Flexible treeTarget 12 c := by
  intro h
  have m := (flexible_covered treeTarget tabpure start closedU closedP h (by decide)).2
  change c∈([]:List Nat) at m
  exact List.not_mem_nil c m
#print axioms TARGET_no_transposition_history
'''
    print(run("Checked",agg.replace("TARGET",shape)+end),end="",flush=True)
    print(f"DONE in {time.monotonic()-start:.2f}s")
