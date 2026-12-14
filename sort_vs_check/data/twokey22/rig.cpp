#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm_(u c){return (c&1)?(F^c):c;}
u rs(int p,int c,u n){u mask=p==0?0x5555:0x0F0F;int sh=1<<p;u m=((c?(n>>sh):n)&mask);return m|(m<<sh);}
bool hit(u a,u b){return (a&F)==(b&F)||(((a^b)&F)==F);}
u atoms[4]={43690,52428,61680,65280};
u tg0[2]={52800,64908};
int P,Cc;
u T[2];
vector<u> L;
set<u> Uset; long long nodes=0;
vector<u> cands(){
  vector<u> W(atoms,atoms+4);for(u x:L)W.push_back(x);
  vector<u> out;
  for(size_t i=0;i<W.size();i++)for(size_t j=i;j<W.size();j++){
    u a=W[i],b=W[j];
    u c[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)};
    for(u x:c){ if((x&F)==0)continue; if(!hit(rs(P,Cc,x),x))continue; bool h=false;for(u w:W)if(hit(x,w)){h=true;break;} if(!h)out.push_back(x);}
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
  return out;
}
int unc(){int r=0;for(int i=0;i<2;i++){bool any=false;for(u n:L)if(hit(T[i],n))any=true;if(!any)r++;}return r;}
void dfs(int left){
  nodes++;
  int U=unc();
  if(U==0){ if(left!=0){printf("covering early at len %zu\n",L.size());} for(u x:L)Uset.insert(x); return;}
  if(U>left)return;
  for(u c:cands()){L.push_back(c);dfs(left-1);L.pop_back();}
}
int main(){
  for(P=0;P<=2;P+=2)for(Cc=0;Cc<2;Cc++){
    for(int i=0;i<2;i++)T[i]=nrm_(rs(P,Cc,tg0[i]));
    Uset.clear();nodes=0;L.clear();
    dfs(4);
    printf("p=%d c=%d targets %u %u nodes %lld |U|=%zu :",P,Cc,T[0],T[1],nodes,Uset.size());
    for(u x:Uset)printf(" %u",x);printf("\n");
  }
}
