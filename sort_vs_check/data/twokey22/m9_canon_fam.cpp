#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm_(u c){return (c&1)?(F^c):c;}
u rs(int p,int c,u n){u mask=p==0?0x5555:0x0F0F;int sh=1<<p;u m=((c?(n>>sh):n)&mask);return m|(m<<sh);}
u atoms[4]={43690,52428,61680,65280};
u TG[4]={41120,52800,64250,64908};
int P,K=8,CANON=1,FAMCHK=1,DEADMAX=2,MAXS=5;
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
  if(U==0){vector<u> s=FL;sort(s.begin(),s.end());fams5.insert(s);return;}
  if(U>left)return;
  for(u x:cands5(p,c)){FL.push_back(x);fdfs(p,c,left-1);FL.pop_back();}
}
vector<u> L; // generated (non-base) in order; base separate
long long nodes[12],kids[12];
vector<u> cand(const vector<u>&W){
  vector<u> out;
  for(size_t i=0;i<W.size();i++)for(size_t j=i+1;j<W.size();j++){
    u a=W[i],b=W[j];
    u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)};
    for(u x:c5){ if(triv16(x))continue; bool h=false;for(u w:W)if(w==x)h=true; if(!h)out.push_back(x);}
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;
}
long long nCall=0,nCheap=0,nFam=0;
bool badOK(){
  nCall++;
  set<u> Rs[2];
  for(int c=0;c<2;c++){
    set<u> R;int dead=0;
    for(u x:L){ if(triv16(rs(P,c,x))){dead++;continue;} u r=rc(c,x); if(!UNI[c].count(r))return false; if(!R.insert(r).second)dead++;}
    if(dead>DEADMAX)return false;
    Rs[c]=R;
  }
  nCheap++;
  if(!FAMCHK)return true;
  for(int c=0;c<2;c++){
      auto&R=Rs[c];
      int left=K-2-(int)L.size(); bool f=false;
      for(auto&fam:FAM[c]){bool all=true;for(u y:R)if(!binary_search(fam.begin(),fam.end(),y)){all=false;break;}
        if(all&&(int)fam.size()-(int)R.size()<=left){f=true;break;}}
      if(!f)return false;
  }
  nFam++;
  return true;
}
long long sols=0;
void dfs(){
  int left=K-2-(int)L.size();
  nodes[left]++;
  vector<u> W(atoms,atoms+4);W.push_back(TG[0]);W.push_back(TG[2]);for(u x:L)W.push_back(x);
  int nu=0;for(int i=0;i<4;i++){bool h=false;for(u w:W)if(w==TG[i])h=true;if(!h)nu++;}
  if(nu==0){sols++;return;}
  if(left==0||nu>left)return;
  auto cs=cand(W);
  for(u x:cs){
    bool istg=false;for(int i=0;i<4;i++)if(TG[i]==x)istg=true;
    if(nu==left&&!istg)continue;
    if(CANON&&L.size()>=1){u y=L.back(); if(x<y){
        vector<u> W2(W.begin(),W.end()-1); bool av=false; auto c2=cand(W2); for(u z:c2)if(z==x)av=true; // x buildable without y (also if x==... )
        if(av)continue;}}
    L.push_back(x);
    kids[left]++;
    if(badOK())dfs();
    L.pop_back();
  }
}
int main(int argc,char**argv){
  P=atoi(argv[1]);K=atoi(argv[2]);CANON=atoi(argv[3]);FAMCHK=atoi(argv[4]);DEADMAX=atoi(argv[5]);
  for(int c=0;c<2;c++){
    u tg0[2]={52800,64908};
    for(int i=0;i<2;i++)T2[i]=nrm_(rs(P,c,tg0[i]));
    fams5.clear();FL.clear();fdfs(P,c,5);
    for(auto&s:fams5)if(s.size()>=4&&s.size()<=5)FAM[c].push_back(s);
    for(auto&f:FAM[c])for(u y:f)UNI[c].insert(y);
  }
  for(int i=0;i<4;i++)TG[i]=nrm_(TG[i]);
  dfs();
  printf("sols %lld calls %lld cheap %lld fam %lld\n",sols,nCall,nCheap,nFam);for(int i=0;i<=K-2;i++)printf("left %d: nodes %lld kids %lld\n",i,nodes[i],kids[i]);
}
