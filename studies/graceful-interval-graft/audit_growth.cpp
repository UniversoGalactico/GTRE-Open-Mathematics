// Compile: c++ -std=c++17 -O2 audit_growth.cpp -o audit_growth
// Positive/negative coverage of a restricted construction, NOT a GTC solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using U=uint64_t; using Bag=std::unordered_set<U>;
constexpr int M=15;
using Adj=std::array<unsigned,M>;
static int len(U x){return 64-__builtin_clzll(x);}
static U rooted(const Adj& adj,int v,int parent){
  unsigned a=adj[v]; if(parent>=0)a&=~(1u<<parent);
  U children[M]; int nc=0;
  while(a){int u=__builtin_ctz(a);a&=a-1;children[nc++]=rooted(adj,u,v);}
  std::sort(children,children+nc);U c=1;
  for(int i=0;i<nc;i++)c=(c<<len(children[i]))|children[i];return c<<1;
}
static U canonical(U c,int n){
  U d=0;
  for(int k=1;k<n;k++){
    unsigned j=4*(k-1),a=(c>>j)&15;
    d|=U(n-1-k-a)<<j;
  }
  return std::min(c,d);
}
// Independent complete catalogue: a rooted tree is a root plus an unordered
// multiset of smaller rooted trees. Enumerate each sorted multiset once.
static void multi(int left,size_t start,const std::vector<U>&pool,U code,Bag&out){
  if(!left){out.insert(code<<1);return;}
  for(size_t i=start;i<pool.size();i++){
    U child=pool[i];int sz=len(child)/2;
    if(sz>left)break;
    multi(left-sz,i,pool,(code<<len(child))|child,out);
  }
}
static std::vector<Bag> catalog(int n){
 std::vector<Bag> cat(n+1);std::vector<U> pool;
 for(int k=1;k<=n;k++){
   multi(k-1,0,pool,1,cat[k]);
   std::vector<U> add(cat[k].begin(),cat[k].end());std::sort(add.begin(),add.end());
   pool.insert(pool.end(),add.begin(),add.end()); // increasing integer code == size first
 }
 return cat;
}
static std::string show(U code){
 std::string s;for(int k=len(code)-1;k>=0;k--)s+=((code>>k)&1)?'(':')';return s;
}
static U freecode(U code){
  Adj adj{};int stack[M],depth=0,id=0;
  for(int k=len(code)-1;k>=0;k--){
    if((code>>k)&1) {int v=id++;if(depth){int p=stack[depth-1];adj[v]|=1u<<p;adj[p]|=1u<<v;}stack[depth++]=v;}
    else depth--;
  }
  U out=~U(0);for(int v=0;v<id;v++)out=std::min(out,rooted(adj,v,-1));
  return out;
}
// Exchange two adjacent numeric ranks without changing any named edge. Return a
// new state only when every resulting difference is unique. Reflection commutes
// with adjacent swaps after changing index i to n-2-i.
static U neighbors(U c,int n,Bag &out,bool adjacent){
  U changed=0;
  for(int i=0;i+1<n;i++)for(int j=i+1;j<n && (!adjacent||j==i+1);j++){
    auto tr=[&](int a){return a==i?j:(a==j?i:a);};
    U z=0;unsigned used=0;bool ok=true;
    for(int w=1;w<n;w++){
      int a=(c>>(4*(w-1)))&15,b=a+w;a=tr(a);b=tr(b);if(a>b)std::swap(a,b);
      int h=b-a;unsigned bit=1u<<(h-1);
      if(used&bit){ok=false;break;}used|=bit;z|=U(a)<<(4*(h-1));
    }
    if(ok){out.insert(canonical(z,n));changed+=z!=c;}
  }
  return changed;
}
int main(int argc,char**argv){
 int limit=argc>=2?std::atoi(argv[1]):11;bool adjacent=argc==3&&std::string(argv[2])=="--one-swap"; bool one=adjacent||(argc==3&&std::string(argv[2])=="--one-transposition");
 if(argc>3||(argc==3&&!one)){std::cerr<<"usage: audit_growth [order [--one-swap|--one-transposition]]\n";return 2;}
 if(limit<1||limit>M){std::cerr<<"order must be 1..15\n";return 2;}
 auto cat=catalog(limit);Bag states{0},pure{0};
 for(int n=1;n<=limit;n++){
   U swaps=0;if(one)for(U c:pure)swaps+=neighbors(c,n,states,adjacent);
   Bag next,nextPure,actual,can;
   for(U c:states){
    Adj adj{};int a[M]={},b[M]={};unsigned changes[M+1]={};
    for(int w=1;w<n;w++){
      a[w]=(c>>(4*(w-1)))&15;b[w]=a[w]+w;
      if(b[w]>=n)throw std::runtime_error("corrupt parent code");
      adj[a[w]]|=1u<<b[w];adj[b[w]]|=1u<<a[w];
      changes[a[w]+1]^=1u<<(w-1);changes[b[w]+1]^=1u<<(w-1);
    }
    U types[M];for(int u=0;u<n;u++){types[u]=rooted(adj,u,-1);actual.insert(types[u]);}
    unsigned nc=(1u<<(n-1))-1;
    for(int g=0;g<=n;g++){
      nc^=changes[g];if((nc&(nc+1))!=0)continue;
      int h=__builtin_popcount(nc)+1;
      U out=0;
      if(n<limit)for(int w=1;w<n;w++){
        int left=a[w]+(a[w]>=g),right=b[w]+(b[w]>=g);
        out|=U(left)<<(4*(right-left-1));
      }
      for(int u:{g-h,g+h-1})if(u>=0&&u<n){
        can.insert(types[u]);
        if(n<limit){int left=std::min(g,u+(u>=g));
          U z=canonical(out|(U(left)<<(4*(h-1))),n+1);next.insert(z);if(one&&pure.count(c))nextPure.insert(z);}
      }
    }
   }
   size_t aMiss=0,eMiss=0;U first=0;
   for(U x:cat[n]){if(!actual.count(x))aMiss++;if(!can.count(x)){eMiss++;if(!first||x<first)first=x;}}
   if(actual.size()+aMiss!=cat[n].size()||can.size()+eMiss!=cat[n].size())
      throw std::runtime_error("catalog and numeric topology codes disagree");
   std::cout<<"n="<<n<<(one?(adjacent?" at_most_one_adjacent_swap_mod_reflection=":" at_most_one_transposition_mod_reflection="):" hereditary_labelsets_mod_reflection=")<<states.size()
           <<" rooted_types="<<cat[n].size()<<" absent_shapes_at_root="<<aMiss
           <<" unextendable_roots="<<eMiss;
   if(one)std::cout<<" nontrivial_swaps_on_pure="<<swaps;
   if(first)std::cout<<" first_root="<<show(first);
   Bag freeMissing;
   for(U x:cat[n])if(!actual.count(x))freeMissing.insert(freecode(x));
   std::cout<<" absent_unrooted="<<freeMissing.size();
   if(n==12){std::vector<U> temp(freeMissing.begin(),freeMissing.end());std::sort(temp.begin(),temp.end());
     for(U x:temp)std::cout<<" obstruction="<<show(x);}
   std::cout<<std::endl;
   states.swap(next);if(one)pure.swap(nextPure);
 }
}
