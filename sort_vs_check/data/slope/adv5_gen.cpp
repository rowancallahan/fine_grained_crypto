// adder/comparator hybrid sorter generator. usage: adv5_gen n seconds seed maxcmp
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,R; u64 FM,VM[8],TH[8];
mt19937_64 rng;
struct G{int a,b,tt;};
vector<u64> W; vector<G> gs; // W includes inputs
const int OPT[5]={8,4,2,14,6};
inline u64 app(u64 x,u64 y,int op){switch(op){case 0:return x&y;case 1:return x&~y&FM;case 2:return ~x&y&FM;case 3:return x|y;default:return x^y;}}
int addg(int a,int b,int op){u64 v=app(W[a],W[b],op);W.push_back(v);gs.push_back({a,b,OPT[op]});return W.size()-1;}
int find(u64 t){for(int i=0;i<(int)W.size();i++)if(W[i]==t)return i;return -1;}
// synth normalised target within depth d; returns wire idx or -1
int synth(u64 T,int d,int maxPool=1000){
  int f=find(T); if(f>=0)return f; if(d==0)return -1;
  int m=W.size(); int lo=max(0,m-maxPool);
  if(d==1){ for(int i=lo;i<m;i++)for(int j=i+1;j<m;j++)for(int o=0;o<5;o++) if(app(W[i],W[j],o)==T) return addg(i,j,o); return -1;}
  vector<array<int,3>> c; for(int i=lo;i<m;i++)for(int j=i+1;j<m;j++)for(int o=0;o<5;o++){u64 v=app(W[i],W[j],o); if(v!=0&&find(v)<0)c.push_back({i,j,o});}
  shuffle(c.begin(),c.end(),rng); set<u64> seen;
  for(auto&e:c){u64 v=app(W[e[0]],W[e[1]],e[2]); if(seen.count(v))continue; seen.insert(v);
    size_t sw=W.size(),sg=gs.size(); addg(e[0],e[1],e[2]); int r=synth(T,d-1,maxPool); if(r>=0)return r; W.resize(sw);gs.resize(sg);}
  return -1;}
int mkresults[64];
struct Res{int N,mk,sum;int k[16];};
bool isTriv(u64 c){ if(c==0)return true; for(int i=0;i<n;i++)if(c==VM[i])return true; return false;}
Res eval(){ Res r; vector<u64> s; for(size_t k=n;k<W.size();k++) if(!isTriv(W[k]))s.push_back(W[k]); sort(s.begin(),s.end()); s.erase(unique(s.begin(),s.end()),s.end()); r.N=s.size(); r.mk=0;r.sum=0;int idx=0;
 for(int v=0;v<n;v++)for(int c=0;c<2;c++){int sh=1<<v; vector<u64>q; for(u64 f:s){u64 m=0;for(int a=0;a<R;a++)if(a>>v&1)m|=1ULL<<a; u64 h; if(c){h=f&m;h|=h>>sh;}else{h=f&~m&FM;h|=h<<sh;} h&=FM; if(h&1)h^=FM; if(!isTriv(h))q.push_back(h);} sort(q.begin(),q.end()); int d=unique(q.begin(),q.end())-q.begin(); r.k[idx]=r.N-d; r.mk=max(r.mk,r.N-d); r.sum+=r.N-d; idx++;}
 return r;}
int main(int argc,char**argv){
  n=atoi(argv[1]); double secs=atof(argv[2]); rng.seed(atoi(argv[3])); int maxcmp=atoi(argv[4]); R=1<<n; FM=(R==64)?~0ULL:((1ULL<<R)-1);
  for(int i=0;i<n;i++){u64 m=0;for(int a=0;a<R;a++)if(a>>i&1)m|=1ULL<<a;VM[i]=m;}
  for(int t=1;t<=n;t++){u64 m=0;for(int a=0;a<R;a++)if(__builtin_popcount(a)>=t)m|=1ULL<<a; if(m&1)m^=FM; TH[t]=m;}
  auto t0=chrono::steady_clock::now(); long tried=0,valid=0; int bestmk=99,bestsum=999; map<int,long> hist; Res bestr; vector<G> bestg; int bestcmp=0,bestdepth=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    tried++; W.clear();gs.clear(); for(int i=0;i<n;i++)W.push_back(VM[i]);
    vector<vector<int>> col(8); for(int i=0;i<n;i++)col[0].push_back(i);
    int cmpleft=rng()%(maxcmp+1); int cmpused=0; bool bad=false; int fa3=rng()%4, ddep=1+rng()%2;
    set<pair<int,int>> cmpd;
    while(true){
      int c=-1; vector<int> cand; for(int w=0;w<7;w++) if(col[w].size()>=2)cand.push_back(w); if(cand.empty())break;
      c=cand[rng()%cand.size()]; auto&C=col[c]; shuffle(C.begin(),C.end(),rng);
      int r=rng()%10;
      if(cmpleft>0&&r<3){ // comparator on two wires
        int a=C[0],b=C[1]; if(cmpd.count({min(a,b),max(a,b)})){ cmpleft--; continue;} cmpd.insert({min(a,b),max(a,b)});
        int x=addg(a,b,0),y=addg(a,b,3); cmpleft--; cmpused++; C.erase(C.begin(),C.begin()+2); C.push_back(x);C.push_back(y); // both stay; mark compared
        cmpd.insert({min(x,y),max(x,y)}); continue;}
      if(C.size()>=3 && (r<8||true) && !(C.size()==2)){
        int a=C[0],b=C[1],cc=C[2]; C.erase(C.begin(),C.begin()+3);
        int x=addg(a,b,4); int s=addg(x,cc,4);
        // carry: maj class
        u64 T=0; { u64 A=W[a],B=W[b],Cc=W[cc]; T=(A&B)|(A&Cc)|(B&Cc); if(T&1)T^=FM; }
        int cy=synth(T,3,6+0); if(cy<0){bad=true;break;} C.push_back(s); col[c+1].push_back(cy); }
      else { int a=C[0],b=C[1]; C.erase(C.begin(),C.begin()+2); int s=addg(a,b,4); int cy=addg(a,b,0); C.push_back(s); col[c+1].push_back(cy);}
    }
    if(bad)continue;
    // decoder
    bool ok=true; vector<int> order; for(int t=1;t<=n;t++)order.push_back(t); shuffle(order.begin(),order.end(),rng);
    for(int t:order){ int r=synth(TH[t],ddep,1000); if(r<0&&ddep<2) r=synth(TH[t],2,1000); if(r<0){ok=false;break;} }
    if(!ok)continue; valid++;
    Res r=eval(); hist[r.mk]++;
    if(r.mk<bestmk||(r.mk==bestmk&&r.sum<bestsum)){bestmk=r.mk;bestsum=r.sum;bestr=r;bestg=gs;bestcmp=cmpused;}
  }
  printf("n=%d tried=%ld valid=%ld best mk=%d sum=%d N=%d cmp=%d kills:",n,tried,valid,bestmk,bestsum,bestr.N,bestcmp); for(int i=0;i<2*n;i++)printf(" %d",bestr.k[i]);
  printf("\nhist:");for(auto&p:hist)printf(" %d:%ld",p.first,p.second); printf("\ngates(size %zu): [",bestg.size()); for(size_t i=0;i<bestg.size();i++)printf("%s[%d,%d,[%d,%d,%d,%d]]",i?",":"",bestg[i].a,bestg[i].b,bestg[i].tt&1,bestg[i].tt>>1&1,bestg[i].tt>>2&1,bestg[i].tt>>3&1); printf("]\n");
}
