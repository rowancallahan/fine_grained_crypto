// C++ search: set-based BFS over gate-table sets, S_n + normalisation symmetry. usage: bfs n L [maxdepth]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef vector<u64> S;
int n,R,L,NP; u64 MASK; u64 T[8],V[8];
vector<vector<int>> pm;
static inline u64 nrm(u64 t){return (t&1)?(t^MASK):t;}
u64 applyp(int p,u64 t){u64 r=0;for(int a=0;a<R;a++)if(t>>a&1)r|=1ULL<<pm[p][a];return r;}
struct H{size_t operator()(const S&s)const{u64 h=1469598103934665603ULL;for(u64 x:s){h^=x;h*=1099511628211ULL;h^=h>>29;}return h;}};
int main(int argc,char**argv){
  n=atoi(argv[1]);L=atoi(argv[2]);int maxd=argc>3?atoi(argv[3]):L;R=1<<n;MASK=(R==64)?~0ULL:((1ULL<<R)-1);
  for(int i=0;i<n;i++){u64 t=0;for(int a=0;a<R;a++)if(a>>i&1)t|=1ULL<<a;V[i]=t;}
  for(int t=1;t<=n;t++){u64 f=0;for(int a=0;a<R;a++)if(__builtin_popcount(a)>=t)f|=1ULL<<a;T[t-1]=nrm(f);}
  vector<int> p(n);iota(p.begin(),p.end(),0);
  do{vector<int> m(R);for(int a=0;a<R;a++){int b=0;for(int i=0;i<n;i++)if(a>>i&1)b|=1<<p[i];m[a]=b;}pm.push_back(m);}while(next_permutation(p.begin(),p.end()));
  NP=pm.size();
  // global input complement: t(x) -> t(~x), then normalise (maps T_k->~T_{n+1-k})
  auto canon=[&](const S&s){S best;bool f=true;
    for(int c=0;c<2;c++)for(int q=0;q<NP;q++){S m;m.reserve(s.size());
      for(u64 y:s){u64 z=applyp(q,y); if(c){u64 w=0;for(int a=0;a<R;a++)if(z>>a&1)w|=1ULL<<(R-1-a);z=w;} m.push_back(nrm(z));}
      sort(m.begin(),m.end()); if(f||m<best){best=m;f=false;}}
    return best;};
  unordered_set<S,H> cur; cur.insert(S());
  auto t0=chrono::steady_clock::now(); u64 total=0;
  for(int d=0;d<maxd;d++){
    unordered_set<S,H> nxt; int rem=L-d-1;
    for(auto&s:cur){
      vector<u64> all(V,V+n); all.insert(all.end(),s.begin(),s.end());
      int have=0;for(int t=0;t<n;t++)if(binary_search(s.begin(),s.end(),T[t]))have++;
      for(size_t k=1;k<all.size();k++)for(size_t j=0;j<k;j++){
        u64 u=all[j],v=all[k]; u64 r[5]={u&v,u&~v&MASK,~u&MASK&v,~(u|v)&MASK,u^v};
        for(int o=0;o<5;o++){u64 x=nrm(r[o]); if(x==0)continue;
          if(find(all.begin(),all.end(),x)!=all.end())continue;
          bool tx=false;for(int t=0;t<n;t++)if(T[t]==x)tx=true;
          int miss=n-have-(tx?1:0); if(miss>rem)continue;
          if(miss>0&&miss==rem){ /* all remaining must be targets one-step reachable: cheap check below via lb */ }
          if(miss>0){ // lb: if no missing target reachable in one step from all+x, need miss+1
            vector<u64> a2=all;a2.push_back(x); int reach=0;
            for(int t=0;t<n;t++){u64 tt=T[t]; if(tt==x||binary_search(s.begin(),s.end(),tt))continue;
              bool r1=false;
              for(size_t k2=1;k2<a2.size()&&!r1;k2++)for(size_t j2=0;j2<k2&&!r1;j2++){u64 a=a2[j2],b=a2[k2];
                if(nrm(a&b)==tt||nrm(a&~b&MASK)==tt||nrm(~a&MASK&b)==tt||nrm(~(a|b)&MASK)==tt||nrm(a^b)==tt)r1=true;}
              if(r1)reach++;}
            if(reach==0&&miss+1>rem)continue;
            // if rem==miss every step must produce a target; not enforced here (it is checked by next level's reach)
          }
          S nn=s;nn.push_back(x);sort(nn.begin(),nn.end());
          nxt.insert(canon(nn));}
      }
    }
    cur.swap(nxt); total+=cur.size();
    printf("depth %d states %zu t=%.1fs\n",d+1,cur.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);
  }
  int cnt=0;for(auto&s:cur){bool ok=true;for(int t=0;t<n;t++)if(!binary_search(s.begin(),s.end(),T[t]))ok=false;if(ok){cnt++; if(cnt<=3){printf("SOL:");for(u64 y:s)printf(" %llu",y);puts("");}}}
  printf("n=%d L=%d solutions(sets)=%d\n",n,L,cnt);
}
