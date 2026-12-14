#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm(u c){return (c&1)?(F^c):c;}
bool hit(u m,u n){return (m&F)==(n&F)||(((m^n)&F)==F);}
u tg[4]={41120,52800,64250,64908};
u atoms[4]={43690,52428,61680,65280};
long long nodes[10]; 
vector<u> L;
vector<u> unc(){vector<u> r;for(u t:tg){bool any=false;for(u n:L)if(hit(t,n))any=true;if(!any)r.push_back(t);}return r;}
vector<u> cands(){
  vector<u> W(atoms,atoms+4);for(auto it=L.rbegin();it!=L.rend();++it)W.push_back(*it); // order irrelevant
  vector<u> out;
  for(size_t i=0;i<W.size();i++)for(size_t j=i;j<W.size();j++){
    u a=W[i],b=W[j];
    u c[5]={nrm((a)&(b)),nrm(a&(F^b)),nrm((F^a)&b),nrm((F^a)&(F^b)),nrm(a^b)};
    for(u x:c){ if((x&F)==0)continue; bool h=false;for(u w:W)if(hit(x,w)){h=true;break;} if(!h)out.push_back(x);}
  }
  return out;
}
bool search(int k){ // true = no solution
  nodes[k]++;
  auto U=unc();
  if(U.size()==0)return false;
  if(k==0)return true;
  if((int)U.size()>k)return true;
  bool allok=true;
  for(u c:cands()){
    bool cond=((int)U.size()!=k)|| any_of(U.begin(),U.end(),[&](u t){return hit(t,c);});
    if(!cond)continue;
    L.push_back(c);
    bool r=search(k-1);
    L.pop_back();
    if(!r){allok=false;}
  }
  return allok;
}
int main(int argc,char**argv){
  int k=atoi(argv[1]);
  L={41120,64250};
  bool r=search(k);
  printf("k=%d result %d\n",k,(int)r);
  for(int i=0;i<=k;i++)printf("depth-left %d: %lld nodes\n",i,nodes[i]);
}
