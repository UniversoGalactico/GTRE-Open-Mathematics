"""Emit a Lean certificate. Each pruned branch must prove its reason in the kernel.
Nothing from Python, including its node counts, is trusted by the final theorem."""
import argparse
def emit(m,k,cut=64):
  ids={};lines=['import Audit','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace Tripod']
  def lean(st): 
    d,C,H,s=st
    return f'scan {m} {d} '+ ' '.join(map(str,C+H))+' ['+','.join(map(str,s))+']'
  def descend(st):
    d,C,H,s=st;ch=[];count=1
    if not d:
      if sum(C)==0:raise ValueError('has a labeling; false certificate is impossible')
      return (st,[],1)
    for j in range(3):
      for x in (H[j]+d,max(0,H[j]-d)):
        if C[j]==0 or x>m or x in s or abs(H[j]-x)!=d:ch.append(None)
        else:
          c=list(C);c[j]-=1;h=list(H);h[j]=x;v=descend((d-1,tuple(c),tuple(h),(x,)+s))
          count+=v[2];ch.append(v)
    return st,ch,count
  def show(v):
    st,ch,cnt=v
    kids=[show(z) if z is not None else None for z in ch] if cnt>cut else []
    idx=len(ids);ids[st]=idx
    lines.append(f'theorem cell{idx} : '+lean(st)+' = false := by')
    if not kids:lines.append('  decide')
    else:
      lines.append('  apply node_false')
      for i in range(0,6,2):
        lines.append('  · apply next_false')
        for key in kids[i:i+2]:
          lines.append('    · '+('left; decide' if key is None else 'right; exact cell'+str(key)))
    return idx
  root=(m,(1,2,k),(0,0,0),(0,));tree=descend(root);last=show(tree)
  lines.extend(['theorem exhaustive48 : scan 47 47 1 2 44 0 0 0 [0]=false := cell'+str(last),'end Tripod'])
  return '\n'.join(lines)+'\n',tree[2],len(ids)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--output',default='Frontier.lean');p.add_argument('--cut',type=int,default=64)
 a=p.parse_args();text,n,q=emit(47,44,a.cut);open(a.output,'w').write(text);print('proof frontier:',n,'states,',q,'kernel-checked subclaims')

