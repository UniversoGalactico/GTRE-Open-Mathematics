#!/usr/bin/env python3
"""Kernel-only finite closure shards; generated files are temporary, never oracles."""
import argparse,concurrent.futures,os,shutil,subprocess,tempfile,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("--lean",default="lean");p.add_argument("--jobs",type=int,default=1)
a=p.parse_args(); lean=str(Path(shutil.which(a.lean) or a.lean).resolve())
src=Path(__file__).resolve().parent; start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="rf-graft-kernel-") as tmp:
    d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d))
    def run(name,code=None):
        if code is None:shutil.copy(src/(name+".lean"),d/(name+".lean"))
        else:(d/(name+".lean")).write_text(code)
        cmd=[lean,"-j1","-M1500","-s65536","-t0","-o",name+".olean",name+".lean"]
        q=subprocess.run(cmd,cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if q.returncode or "warning:" in q.stdout or "sorryAx" in q.stdout:
            raise RuntimeError(f"{name} exit {q.returncode}: {q.stdout}")
        return q.stdout
    print(subprocess.check_output([lean,"--version"],text=True).strip(),flush=True)
    print(run("Graft")+run("Obstruction"),end="",flush=True)
    pairs=[(i,j)for i in range(9)for j in range(9)if i!=j]
    def checkpair(xy):
        x,y=xy; name=f"Branch{x}{y}"
        zs=[z for z in range(9)if z not in xy]
        txt="import Obstruction\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen IntervalGraft.Obstruction\n"
        for z in zs:txt+=f"private theorem t{z} : entry3 {x} {y} {z}=false := by decide\n"
        expr="false"
        for z in reversed(zs):expr=f"(entry3 {x} {y} {z} || {expr})"
        txt+=f"theorem e{x}{y} : entry {x} {y}=false := by\n  rw [entry_eq]\n  change {expr}=false\n  simp only ["+",".join(f"t{z}"for z in zs)+",Bool.or_self]\n"
        run(name,txt);return name
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,min(3,a.jobs))) as ex:
        for k,name in enumerate(ex.map(checkpair,pairs),1):
            if k%8==0:print(f"{k}/72 checked in separate kernel processes",flush=True)
    agg="".join(f"import Branch{x}{y}\n"for x,y in pairs)+"namespace IntervalGraft.Obstruction\n"
    agg+="private theorem all_entries : ∀ x y, x<9 → y<9 → x≠y → entry x y=false\n"
    for x in range(9):
        for y in range(9):
            agg+=(f"  | {x},{y},_,_,_ => e{x}{y}\n"if x!=y else f"  | {x},{y},_,_,h => False.elim (h rfl)\n")
        agg+=f"  | {x},y+9,_,hy,_ => by omega\n"
    agg+="  | x+9,_,hx,_,_ => by omega\n"
    agg+='''theorem no_contiguous_block (f : List Nat) (hf : f.Perm (segment 0 9))
    (old : (wts (base f)).Perm (ones 8)) {r g v : Nat} (hr : 2≤r) (hv : v<r)
    (bs : List Edge) (block : (wts bs).Perm (ones (r-1))) :
    ¬ (wts (graft g r (rank f 4) v (base f) bs)).Perm (ones (8+r)) :=
  impossible_of_entries all_entries f hf old hr hv bs block
#print axioms no_contiguous_block
end IntervalGraft.Obstruction
'''
    print(run("ClosedGraft",agg),end="",flush=True)
    print(f"DONE: {time.monotonic()-start:.2f} seconds")
