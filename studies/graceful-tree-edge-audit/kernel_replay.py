"""Check the optional Lean proof from source; generate and compile small incremental modules."""
from pathlib import Path
import os,subprocess,sys,tempfile,time,shutil
from frontier import emit
HERE=Path(__file__).resolve().parent
def main():
    binary=shutil.which(os.environ.get('LEAN','lean'))
    if not binary:raise SystemExit('set LEAN to a Lean 4.12.0 executable')
    ver=subprocess.check_output([binary,'--version'],text=True)
    if 'version 4.12.0,' not in ver:raise SystemExit('requires Lean 4.12.0')
    with tempfile.TemporaryDirectory(prefix='rf-tree-kernel-') as temp:
        wd=Path(temp);env=dict(os.environ,LEAN_PATH=str(wd))
        def check(mod,src,library=True):
            (wd/(mod+'.lean')).write_text(src,encoding='utf8')
            cmd=[binary,'-j1','-M1024']
            if library:cmd+=['-o',mod+'.olean']
            cmd.append(mod+'.lean');subprocess.run(cmd,cwd=wd,env=env,check=True)
        for name in ('Tripod','Proof','Audit','Family','TwoFronts','GraphModel','OneFront'):check(name,(HERE/(name+'.lean')).read_text())
        out,total,cells=emit(47,44);defs=out.split('namespace Tripod\n',1)[1].rsplit('end Tripod',1)[0]
        blocks=['theorem '+u for u in defs.split('theorem ')[1:]]
        base='Audit';chunksize=20
        for j in range(0,len(blocks),chunksize):
            chunk=blocks[j:j+chunksize]
            mod='Frontier' if j+chunksize>=len(blocks) else f'LeafBlock{j//chunksize:03}'
            source=f'import {base}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Tripod\n'+''.join(chunk)+'end Tripod\n'
            check(mod,source);base=mod
            if not j%100:print('kernel cells',min(j+len(chunk),len(blocks)),'/',len(blocks),flush=True)
        check('Theorem',(HERE/'Theorem.lean').read_text())
        check('Sharpness',(HERE/'Sharpness.lean').read_text())
        alt=os.environ.get('LEAN4LEAN')
        if alt:subprocess.run([alt,'--fresh','Sharpness'],cwd=wd,env=env,check=True)
        print(f'PASS kernel: {total} search states; {cells} checked subclaims.')
if __name__=='__main__':main()


