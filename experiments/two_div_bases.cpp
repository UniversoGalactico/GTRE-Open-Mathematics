// Independent exhaustive checker of the sparse order-five SCORE-2 base.
// C++17, standard library; no external data. Enumerate subsets by size.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint32_t;
std::vector<Mask> perms;
std::uint64_t checked=0, gaps=0;
int bitcount(Mask x) { int n=0; while(x){x&=x-1;++n;}return n; }
void check(Mask m){
    ++checked;
    bool below=false,above=false;
    for(Mask p:perms){
        int score=bitcount(m&p);
        if(score==2)return;
        below|=(score<2);above|=(score>2);
    }
    if(below&&above){++gaps;std::cerr<<"gap mask "<<m<<'\n';}
}
void choose(int next,int remaining,Mask m){
    if(remaining==0){check(m);return;}
    for(int j=next;j<=25-remaining;++j)choose(j+1,remaining-1,m|(Mask(1)<<j));
}
int main(){
    std::array<int,5> p{0,1,2,3,4};
    do {Mask m=0;for(int i=0;i<5;++i)m|=Mask(1)<<(5*i+p[i]);perms.push_back(m);}while(std::next_permutation(p.begin(),p.end()));
    for(int k=0;k<=10;++k)choose(0,k,0);
    std::cout<<"matrices="<<checked<<" permutations="<<perms.size()<<" gaps="<<gaps<<'\n';
    return checked==7119516 && gaps==0?0:1;
}
