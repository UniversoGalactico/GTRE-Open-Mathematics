// ResearchForge Math. A tree-only descending-edge witness finder. C++17.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
struct Search {
 int n,m,width,anchor,root,used=0; uint64_t limit,spent=0,seed,probes=0,plimit; bool halted=false;
 vector<pair<int,int>> E; vector<vector<pair<int,int>>> A;vector<int>L,owner,pos,order,answer;
 Search(int N,int w,uint64_t budget,uint64_t s,int a,int r,uint64_t pb):n(N),m(n-1),width(w),anchor(a),root(r),limit(budget),seed(s),plimit(pb),A(n),L(n,-1),owner(n,-1),pos(n,-1){}
 uint64_t rng(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
 bool tick(){if(spent==limit){halted=true;return false;}++spent;return true;}
 bool probe(){if(probes==plimit){halted=true;return false;}++probes;return true;}
 bool put(int u,int x,int d){
  if(pos[x]>=0)return false;
  // Distinct, in-range differences to ALL already labelled neighbors, including future edges.
  for(auto [v,e]:A[u])if(L[v]>=0){int delta=abs(L[v]-x);
    if(delta>d || owner[delta]>=0){for(auto [b,j]:A[u]){if(j==e)break;if(L[b]>=0)owner[abs(L[b]-x)]=-1;}return false;}
    owner[delta]=e;}
  L[u]=x;pos[x]=u;++used;return true;
 }
 void pop(int u){int x=L[u];for(auto [v,e]:A[u])if(L[v]>=0)owner[abs(L[v]-x)]=-1;L[u]=-1;pos[x]=-1;--used;}
 bool repLeaf(int u)const{if(A[u].size()!=1)return true;int p=A[u][0].first;
  for(auto [v,e]:A[p]){if(v<u&&A[v].size()==1&&L[v]<0)return false;}return true;}
 string side(int v,int p) const{vector<string>c;for(auto [u,i]:A[v])if(u!=p)c.push_back(side(u,v));sort(c.begin(),c.end());string r="(";for(auto&s:c)r+=s;return r+")";}
 bool dfs(int d){
  if(!tick())return false;
  if(!d){if(used!=n)abort();answer=L;return true;}
  if(owner[d]>=0)return dfs(d-1);
  // j=m-d+1 edges in prefix. A forest without isolates has |V|-j components.
  int room=(m-d+1)+width-used;
  if(room>=1)for(int e:order){if(!probe())return false;auto [u,v]=E[e];if(L[v]>=0)swap(u,v);
   if(L[u]<0||L[v]>=0||!repLeaf(v))continue;
   int xs[2]={L[u]+d,L[u]-d};for(int x:xs){if(!probe())return false;if(x>=0&&x<n&&put(v,x,d)){
     bool ok=dfs(d-1);pop(v);if(ok||halted)return ok;}}
  }
  if(room>=2)for(int e:order){if(!probe())return false;auto [u,v]=E[e];if(L[u]>=0||L[v]>=0||!repLeaf(u)||!repLeaf(v))continue;
   for(int lo=0;lo+d<n;++lo)for(int rev=0;rev<2;++rev){if(!probe())return false;int x=rev?lo+d:lo,y=rev?lo:lo+d;
     if(!put(u,x,d))continue;
     bool ok=false;if(put(v,y,d)){ok=dfs(d-1);pop(v);}pop(u);if(ok||halted)return ok;}
  }
  return false;
 }
 void run(){
  for(int i=0;i<m;++i){auto [u,v]=E[i];A[u].push_back({v,i});A[v].push_back({u,i});}
  order.resize(m);iota(order.begin(),order.end(),0);if(seed)for(int i=m-1;i>0;--i)swap(order[i],order[rng()%(i+1)]);
  if(!m){if(tick())answer={0};return;}
  vector<pair<string,string>> seen;
  for(int e:order){if(!probe())return;if(anchor>=0&&anchor!=e)continue;auto [u,v]=E[e];if(root>=0){if(v==root)swap(u,v);if(root!=u)continue;}auto x=side(u,v),y=side(v,u);if(root<0&&x>y)swap(x,y);
    auto sig=make_pair(x,y);if(find(seen.begin(),seen.end(),sig)!=seen.end())continue;seen.push_back(sig);
    // f->m-f allows this one initial orientation, even with a fixed edge (not an ordered root).
    if(!put(u,0,m)||!put(v,m,m)){abort();}bool ok=dfs(m-1);pop(v);pop(u);if(ok||halted)return;}
 }
};
int main(int argc,char**argv){
 if(argc!=6&&argc!=7){cerr<<"width state_budget shuffle_seed anchor_index(-1=any) root(-1=any) [probe_budget]\n";return 2;}
 int w=stoi(argv[1]);uint64_t b=stoull(argv[2]),s=stoull(argv[3]);int a=stoi(argv[4]),r=stoi(argv[5]);
 int n;while(cin>>n){if(n<1||n>256||w<1||a< -1||a>=n-1||r< -1||r>=n)return 2;
  Search q(n,w,b,s,a,r,argc==7?stoull(argv[6]):numeric_limits<uint64_t>::max());for(int j=1;j<n;++j){int u,v;if(!(cin>>u>>v)||u<0||v<0||u>=n||v>=n||u==v)return 2;q.E.push_back({u,v});}
  // Structural input validity is checked by the public Python entry point; defend standalone too.
  vector<int> uf(n);iota(uf.begin(),uf.end(),0);auto find=[&](int i){while(uf[i]!=i)i=uf[i];return i;};
  for(auto [u,v]:q.E){int x=find(u),y=find(v);if(x==y)return 2;uf[x]=y;}
  q.run();cout<<(q.answer.empty()?(q.halted?"UNKNOWN":"EXHAUSTED"):"SAT")<<' '<<q.spent;if(argc==7)cout<<' '<<q.probes;for(int x:q.answer)cout<<' '<<x;cout<<'\n';
 }return 0;
}


