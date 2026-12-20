#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const u F=65535;
u nrm_(u c){return (c&1)?(F^c):c;}
u rs(int p,int c,u n){u mask=p==0?0x5555:0x0F0F;int sh=1<<p;u m=((c?(n>>sh):n)&mask);return m|(m<<sh);}
u atoms[4]={43690,52428,61680,65280};
u TG[4]={41120,52800,64250,64908};
int SYM=1; int DEAD[2]={0,0}; int P,K,CANON=1,MINS=4,MAXS=5;
// families per c
vector<vector<u>> FAM[2]; // each family sorted vector of canonical classes
// triviality
bool triv16(u f){f=nrm_(f);if(f==0)return true;for(int i=0;i<4;i++)if(f==nrm_(atoms[i]))return true;return false;}
bool triv_r(int c,u x){return triv16(rs(P,c,x));}
u rc(int c,u x){return nrm_(rs(P,c,x));}
bool sym16(u f){ // swap var0 and var2
  u g=0; for(int m=0;m<16;m++){int a0=m&1,b0=(m>>2)&1; int m2=(m&~5)|(b0)|(a0<<2); if((f>>m)&1) g|=1u<<m2;}
  return nrm_(g)==nrm_(f);}
bool gphase=false; // true after g chosen

struct St{ vector<u> R; vector<int> cand; };
vector<u> L; vector<u> Rr[2]; vector<vector<int>> candStack[2];
long long nodes[12],sols=0; int consf[16]; int NEED=1;
bool isTg(u x){for(int i=0;i<4;i++)if(nrm_(TG[i])==x)return true;return false;}
int unconsumed(){int c=0;for(size_t i=0;i<L.size();i++)if(!consf[i]&&!isTg(L[i]))c++;return c;}

bool inR(int c,u r){for(u x:Rr[c])if(x==r)return true;return false;}
int unc_mask(){int m=0;for(int i=0;i<4;i++){bool h=false;for(u n:L)if(n==TG[i]||nrm_(n)==nrm_(TG[i]))h=true;if(!h)m|=1<<i;}return m;}
void dfs(int left){
  nodes[left]++;
  int um=unc_mask();
  int nu=__builtin_popcount(um);
  if(nu==0){
    if(NEED&&unconsumed()!=0)return;
    // check final: R_c exact family
    bool ok=true;
    for(int c=0;c<2;c++){
      vector<u> s=Rr[c];sort(s.begin(),s.end());
      bool f=false;for(auto&fam:FAM[c])if(fam==s){f=true;break;}
      if(!f)ok=false;}
    if(ok){sols++; printf("SOL:");for(u x:L)printf(" %u",x);printf("\n");}
    // also continue? extra gates beyond cover are not needed (L is a cover list; but may contain non-target gates all already). stop.
    return;
  }
  if(left==0||nu>left)return;
  if(NEED){int U0=unconsumed(); if(U0>2*left)return;}
  vector<u> W(atoms,atoms+4);for(u x:L)W.push_back(x);
  set<u> cs;
  for(size_t i=0;i<W.size();i++)for(size_t j=i+1;j<W.size();j++){
    u a=W[i],b=W[j];
    u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)};
    for(u x:c5){ if(triv16(x))continue; bool h=false;for(u w:W)if(nrm_(w)==x)h=true; if(h)continue; cs.insert(x);}
  }
  for(u x:cs){
    if(L.size()>2 && CANON){u y=L.back(); if(x<y){ // x must need y
        bool avail=false; vector<u> W2(atoms,atoms+4); for(size_t k=0;k+1<L.size();k++)W2.push_back(L[k]);
        for(size_t i=0;i<W2.size()&&!avail;i++)for(size_t j=i+1;j<W2.size()&&!avail;j++){u a=W2[i],b=W2[j];
          u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)}; for(u z:c5)if(z==x)avail=true;}
        if(avail)continue;}}
    bool symx=sym16(x); bool setg=false;
    if(SYM){ if(!gphase){ if(!symx){ // x is g: must contain atom TV as operand
          int tvv=P; u tvt=atoms[tvv]; bool okg=false;
          for(size_t i=0;i<W.size()&&!okg;i++){ if(W[i]!=tvt)continue; for(size_t j=0;j<W.size()&&!okg;j++){ if(j==i)continue; u a=W[i],b=W[j];
            u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)}; for(u z:c5)if(z==x)okg=true;}}
          if(!okg)continue; setg=true; } } }
    bool istg=false;for(int i=0;i<4;i++)if(nrm_(TG[i])==x&&(um>>i&1))istg=true;
    if(nu==left&&!istg)continue;
    // restriction checks
    bool ok=true; bool dead[2]; u r[2];
    for(int c=0;c<2;c++){
      r[c]=rc(c,x);
      dead[c]=triv_r(c,x)||inR(c,r[c]);
      if(!dead[c]){
        // need subset of some family
        vector<u> s=Rr[c];s.push_back(r[c]);
        // augment with restricted uncovered targets (excluding x itself being target)
        for(int i=1;i<4;i+=2){ u tgc=nrm_(TG[i]); bool cov=(tgc==x); for(u n:L)if(n==tgc)cov=true; if(!cov){u rt=nrm_(rs(P,c,tgc)); bool in=false;for(u y:s)if(y==rt)in=true; if(!in)s.push_back(rt);} }
        bool f=false;
        for(auto&fam:FAM[c]){bool all=true;for(u y:s)if(!binary_search(fam.begin(),fam.end(),y)){all=false;break;}if(all && (int)fam.size()-(int)Rr[c].size()-1 <= left-1){f=true;break;}}
        if(!f)ok=false;
      }
    }
    for(int c=0;c<2;c++) if(dead[c]&&DEAD[c]+1>2) ok=false;
    for(int c=0;c<2;c++){ int rsz=Rr[c].size()+(dead[c]?0:1); if(rsz+(left-1)<4) ok=false; }
    if(!ok)continue;
    for(int c=0;c<2;c++) if(dead[c])DEAD[c]++;
    vector<int> marked;
    if(NEED){ // wires: indices 0..3 atoms, 4+k = L[k]
      for(size_t i=0;i<W.size();i++)for(size_t j=i+1;j<W.size();j++){u a=W[i],b=W[j];
        u c5[5]={nrm_(a&b),nrm_(a&(F^b)),nrm_((F^a)&b),nrm_((F^a)&(F^b)),nrm_(a^b)}; bool m=false;for(u z:c5)if(z==x)m=true;
        if(m){ for(size_t q:{i,j}) if(q>=4 && !consf[q-4]){consf[q-4]=1;marked.push_back(q-4);} } } }
    if(setg)gphase=true;
    L.push_back(x);consf[L.size()-1]=0;for(int c=0;c<2;c++)if(!dead[c])Rr[c].push_back(r[c]);
    dfs(left-1);
    L.pop_back();for(int c=0;c<2;c++)if(!dead[c])Rr[c].pop_back();
    for(int q:marked)consf[q]=0;
    if(setg)gphase=false;
    for(int c=0;c<2;c++) if(dead[c])DEAD[c]--;
  }
}
// family enumeration
vector<u> FL; set<vector<u>> fams5;
u T2[2];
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
  P=atoi(argv[1]);K=atoi(argv[2]);if(argc>3){MAXS=atoi(argv[3]);} if(argc>4)CANON=atoi(argv[4]); if(argc>5)SYM=atoi(argv[5]);
  for(int c=0;c<2;c++){
    u tg0[2]={52800,64908};
    for(int i=0;i<2;i++)T2[i]=nrm_(rs(P,c,tg0[i]));
    fams5.clear();FL.clear();fdfs(P,c,5);
    for(auto&s:fams5)if(s.size()>=MINS && s.size()<=MAXS)FAM[c].push_back(s);
    printf("c=%d families %zu\n",c,FAM[c].size());
  }
  for(int i=0;i<4;i++)TG[i]=nrm_(TG[i]);
  L.push_back(TG[0]);L.push_back(TG[2]);consf[0]=consf[1]=0;
  dfs(K-2);
  printf("P=%d K=%d sols %lld\n",P,K,sols);for(int i=0;i<=K-2;i++)printf("left %d: %lld\n",i,nodes[i]);
}
