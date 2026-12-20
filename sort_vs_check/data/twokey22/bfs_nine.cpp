#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm_(u c){return (c&1)?(F^c):c;}
u rs(int p,int c,u n){u mask=p==0?0x5555:0x0F0F;int sh=1<<p;u m=((c?(n>>sh):n)&mask);return m|(m<<sh);}
u atoms[4]={43690,52428,61680,65280};
u TG[4]={41120,52800,64250,64908};
int P,K=8;
vector<vector<u>> FAM[2];
bool triv16(u f){f=nrm_(f);if(f==0)return true;for(int i=0;i<4;i++)if(f==nrm_(atoms[i]))return true;return false;}
u rc(int c,u x){return nrm_(rs(P,c,x));}
// state: sorted vector of classes (including base AND, OR)
long long cheapPass=0,famCalls=0;
set<u> UNI[2];
bool cheap(const vector<u>&S){
 int m=S.size()-2;
 for(int c=0;c<2;c++){ set<u> R; for(u x:S){ if(triv16(rs(P,c,x)))continue; u r=rc(c,x); if(!UNI[c].count(r))return false; R.insert(r);} int dead=m-(int)R.size(); if(dead>2)return false;} return true;}
bool okstate(const vector<u>&S){ famCalls++;
  int m=S.size()-2; // nonbase count
  int left=K-S.size();
  for(int c=0;c<2;c++){
    set<u> R; 
    for(u x:S){ if(triv16(rs(P,c,x)))continue; R.insert(rc(c,x)); }
    int dead=m-(int)R.size(); if(dead>2) return false;
    bool f=false;
    for(auto&fam:FAM[c]){bool all=true;for(u y:R)if(!binary_search(fam.begin(),fam.end(),y)){all=false;break;}
      if(all&&(int)fam.size()-(int)R.size()<=left){f=true;break;}}
    if(!f)return false;
  }
  return true;
}
vector<u> FL; set<vector<u>> fams5;u T2[2];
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
  if(U==0){vector<u> s=FL;sort(s.begin(),s.end());fams5.insert(s);return;}
  if(U>left)return;
  for(u x:cands5(p,c)){FL.push_back(x);fdfs(p,c,left-1);FL.pop_back();}
}
int main(int argc,char**argv){
  P=atoi(argv[1]);
  for(int c=0;c<2;c++){
    u tg0[2]={52800,64908};
    for(int i=0;i<2;i++)T2[i]=nrm_(rs(P,c,tg0[i]));
    fams5.clear();FL.clear();fdfs(P,c,5);
    for(auto&s:fams5)if(s.size()>=4)FAM[c].push_back(s);
  }
  for(int c=0;c<2;c++)for(auto&f:FAM[c])for(u y:f)UNI[c].insert(y);
  for(int i=0;i<4;i++)TG[i]=nrm_(TG[i]);
  set<vector<u>> cur; vector<u> base={min(TG[0],TG[2]),max(TG[0],TG[2])}; cur.insert(base);
  long long total=0; long long sol=0;
  for(int lev=2;lev<K;lev++){
    set<vector<u>> nxt; long long edges=0;
    for(auto&S:cur){
      // all targets covered?
      int nu=0;for(int i=0;i<4;i++){bool h=false;for(u n:S)if(n==TG[i])h=true;if(!h)nu++;}
      if(nu==0){sol++;continue;}
      int left=K-S.size(); if(nu>left)continue;
      vector<u> W(atoms,atoms+4);for(u x:S)W.push_back(x);
      set<u> cs;
      for(size_t i=0;i<W.size();i++)for(size_t j=i+1;j<W.size();j++){u a=W[i],b=W[j];
        u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)};
        for(u x:c5){if(triv16(x))continue;bool h=false;for(u w:W)if(nrm_(w)==x)h=true;if(h)continue;cs.insert(x);}}
      for(u x:cs){
        bool istg=false;for(int i=0;i<4;i++)if(TG[i]==x)istg=true;
        if(nu==left&&!istg)continue;
        vector<u> T=S;T.push_back(x);sort(T.begin(),T.end());
        edges++;
        if(!cheap(T))continue; cheapPass++;
        if(!okstate(T))continue;
        nxt.insert(T);
      }
    }
    printf("level %d: states %zu edges %lld\n",lev+1,nxt.size(),edges);
    cur=nxt;
    for(auto&S:cur){int nu=0;for(int i=0;i<4;i++){bool h=false;for(u n:S)if(n==TG[i])h=true;if(!h)nu++;} if(nu==0)sol++;}
  }
  printf("complete states %lld cheapPass %lld famCalls %lld\n",sol,cheapPass,famCalls);
}
