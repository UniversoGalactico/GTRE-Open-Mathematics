#include <iostream>
#include <cstdint>
#include <algorithm>
#include <array>
#include <vector>
#include <tuple>
// Only fed triples up to 47 edges by the checked Python wrapper.
using namespace std;using U=uint64_t;
struct S{
 int n,m,rem[3],h[3],arm[3];vector<int> path[3];U st=0,budget,attempt;bool stop=false; 
 U mix(U x){x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
 bool dfs(int d,U mask){
   if(++st>budget){stop=true;return false;}
   if(!d)return true;
   int mv[6],x[6],nc=0;
   for(int i=0;i<3;i++)if(rem[i]){
    bool dup=false;for(int j=0;j<i;j++)if(h[j]==h[i] && rem[j]==rem[i])dup=true;if(dup)continue;
    for(int xx:{h[i]+d,h[i]-d})if(xx>=0&&xx<=m && !((mask>>xx)&1)){mv[nc]=i;x[nc++]=xx;}
   }
   if(!nc)return false;int ofs=attempt?mix(mask^(U(d)<<48)^attempt)%nc:0;
   for(int z=0;z<nc;z++){int j=(z+ofs)%nc,i=mv[j],v=x[j],save=h[i];h[i]=v;rem[i]--;path[i].push_back(v);
    if(dfs(d-1,mask|(U(1)<<v)))return true;
    path[i].pop_back();rem[i]++;h[i]=save;if(stop)return false;
   } return false;
 }
};
int main(){int a,b,c;while(cin>>a>>b>>c){if(a<1||b<a||c<b||c>47||a+b+c>47)return 2;U total=0;bool done=false;for(U k=0;k<10&&!done;k++){
 S s; s.n=a+b+c+1;s.m=s.n-1;int arm[]={a,b,c};for(int i=0;i<3;i++){s.rem[i]=arm[i];s.h[i]=0;}s.budget=k?5000000:2000000;s.attempt=k*0x9e3779b97f4a7c15ULL;bool ok=s.dfs(s.m,1);total+=s.st;
 if(ok||!s.stop){cout<<a<<" "<<b<<" "<<c<<" "<<(ok?"SAT":"EXHAUSTED")<<" "<<total;
  for(auto &A:s.path)for(int v:A)cout<<" "<<v;cout<<endl;done=true;}
 } if(!done)cout<<a<<" "<<b<<" "<<c<<" UNKNOWN "<<total<<endl;}}
