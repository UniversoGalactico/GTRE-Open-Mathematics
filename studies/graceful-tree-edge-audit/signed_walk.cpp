// Independent tripod certificate audit. No shared search, pruning or tree code.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <initializer_list>
struct Trial {
 int m,a,b,c,tip,walk[257]{};bool used[256]{};uint64_t cases=0,nodes=0;
 explicit Trial(int m0):m(m0){}
 bool extend(int d,int x,int j){
   while(d==a||d==b||d==c)--d;
   ++nodes;
   if(!d)return true;
   int v[2]={x+d,x-d};
   for(int y:v) if(0<=y&&y<=m&&!used[y]){
      used[y]=true;walk[j]=y;
      if(extend(d-1,y,j+1))return true;
      used[y]=false;
   }
   return false;
 }
 bool run(){
   used[0]=true;
   for(a=1;a<=m;++a){used[a]=true;
   for(b=2;b<=m;++b){if(b==a)continue;used[b]=true;
   for(c=1;c<b;++c){if(c==a)continue;++cases;
     for(int sign:{1,-1}){
       tip=b+sign*c;if(tip<=0||tip>m||used[tip])continue;
       used[tip]=true;if(extend(m,0,0))return true;used[tip]=false;
     }
   } used[b]=false;}used[a]=false;}return false;
 }
};
int main(int argc,char**argv){
 if(argc<2)return 2;
 for(int i=1;i<argc;++i){int m=std::atoi(argv[i]);if(m<4||m>255)return 2;Trial q(m);bool ok=q.run();
  std::printf("%d %s %llu %llu",m,ok?"WITNESS":"NO_HUB_DECREASING",(unsigned long long)q.cases,(unsigned long long)q.nodes);
  if(ok){std::printf(" 0 %d %d %d",q.a,q.b,q.tip);for(int j=0;j<m-3;++j)std::printf(" %d",q.walk[j]);}
  else if(q.cases!=(uint64_t)m*(m-1)*(m-2)/2)return 3;
  std::puts("");std::fflush(stdout);}
}
