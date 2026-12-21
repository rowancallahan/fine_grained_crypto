#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm_(u c){return (c&1)?(F^c):c;}
u rs(int p,int c,u n){u mask=p==0?0x5555:0x0F0F;int sh=1<<p;u m=((c?(n>>sh):n)&mask);return m|(m<<sh);}
u atoms[4]={43690,52428,61680,65280};
u TG[4]={41120,52800,64250,64908};
int CONT=1,P,K=8,CANON=1,FAMCHK=1,DEADMAX=2,MAXS=5;
vector<vector<u>> FAM[2]; set<u> UNI[2];
bool triv16(u f){f=nrm_(f);if(f==0)return true;for(int i=0;i<4;i++)if(f==nrm_(atoms[i]))return true;return false;}
u rc(int c,u x){return nrm_(rs(P,c,x));}
vector<u> FL; set<vector<u>> fams5; u T2[2];
vector<u> cands5(int p,int c){
  vector<u> W(atoms,atoms+4);for(u x:FL)W.push_back(x);
  vector<u> out;
  for(size_t i=0;i<W.size();i++)for(size_t j=i;j<W.size();j++){
    u a=W[i],b=W[j];
    u cc[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)};
    for(u x:cc){ if(x==0)continue; if(rs(p,c,x)!=x&&rs(p,c,x)!=(F^x))continue; bool h=false;for(u w:W)if(nrm_(w)==x){h=true;break;} if(!h)out.push_back(x);}
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;
}
void fdfs(int p,int c,int left){
  int U=0;for(int i=0;i<2;i++){bool any=false;for(u n:FL)if(n==T2[i])any=true;if(!any)U++;}
  if(U==0){vector<u> s=FL;sort(s.begin(),s.end());fams5.insert(s); if(!CONT||left==0)return;}
  if(U>left)return;
  for(u x:cands5(p,c)){FL.push_back(x);fdfs(p,c,left-1);FL.pop_back();}
}

int main(int argc,char**argv){
  P=atoi(argv[1]);
  printf("-- p=%d\n",P);
  for(int c=0;c<2;c++){
    u tg0[2]={52800,64908};
    for(int i=0;i<2;i++)T2[i]=nrm_(rs(P,c,tg0[i]));
    fams5.clear();FL.clear();fdfs(P,c,5);
    vector<vector<u>> fam;
    for(auto&s:fams5)if(s.size()>=4&&s.size()<=5)fam.push_back(s);
    set<u> uni;for(auto&f:fam)for(u y:f)uni.insert(y);
    vector<u> U(uni.begin(),uni.end());
    printf("def U9_%d%d : List ℕ := [",P,c);
    for(size_t i=0;i<U.size();i++)printf("%s%u",i?", ":"",U[i]);
    printf("]\n\n");
    printf("def FM9_%d%d : List (ℕ × ℕ) := [",P,c);
    bool first=true;
    for(auto&f:fam){ unsigned long long m=0; for(u y:f){int idx=find(U.begin(),U.end(),y)-U.begin(); m|=1ULL<<idx;}
      printf("%s(%llu, %zu)",first?"":", ",m,f.size()); first=false;}
    printf("]\n\n");
  }
}
