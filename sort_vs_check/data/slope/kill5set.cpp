// n=5 set-BFS: families of 32-bit tables, thresholds T1..T5, canon under S5 x complement (240), kill cap prune.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 ALL=0xFFFFFFFFu; static const int NV=5, MX=16, NG=240;
static inline u32 nrm(u32 t){return (t&1)?(t^ALL):t;}
u32 V[5],T[5]; u32 P[NG][4][256];
struct K{ u32 a[MX]; bool operator==(const K&o)const{return memcmp(a,o.a,sizeof a)==0;} };
struct KH{ size_t operator()(const K&k)const{ u64 h=1469598103934665603ULL; const u64*p=(const u64*)k.a; for(int i=0;i<MX/2;i++){h^=p[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;} return h;} };
static inline u32 app(int g,u32 t){return P[g][0][t&255]|P[g][1][(t>>8)&255]|P[g][2][(t>>16)&255]|P[g][3][t>>24];}
static inline bool isThr(u32 x){for(int i=0;i<5;i++)if(x==T[i])return true;return false;}
static inline bool isVar(u32 x){for(int i=0;i<5;i++)if(x==V[i])return true;return false;}
K canon(const u32*s,int n){
  K best; bool have=false; u32 m[MX];
  for(int g=0;g<NG;g++){
    for(int i=0;i<n;i++)m[i]=nrm(app(g,s[i]));
    sort(m,m+n);
    bool less=!have; if(have){for(int i=0;i<n;i++){if(m[i]!=best.a[i]){less=m[i]<best.a[i];break;}}}
    if(less){memset(best.a,0,sizeof best.a);memcpy(best.a,m,n*4);have=true;}
  }
  return best;
}
static inline u32 restr(u32 t,int v,int c){
  if(c){u32 m=V[v];u32 x=t&m;return x|(x>>(1<<v));}
  else{u32 m=~V[v];u32 x=t&m;return x|(x<<(1<<v));}
}
int killsOf(const u32*s,int n,int*kv){
  int mk=0;
  for(int v=0;v<NV;v++)for(int c=0;c<2;c++){
    u32 r[MX];int m=0;
    for(int i=0;i<n;i++){u32 x=nrm(restr(s[i],v,c)); if(x==0||isVar(x))continue; r[m++]=x;}
    sort(r,r+m); int d=unique(r,r+m)-r; int k=n-d; kv[v*2+c]=k; mk=max(mk,k);
  }
  return mk;
}
int main(int argc,char**argv){
  int L=atoi(argv[1]); int Kcap=atoi(argv[2]);
  for(int i=0;i<5;i++){u32 f=0;for(int a=0;a<32;a++)if(a>>i&1)f|=1u<<a;V[i]=f;}
  for(int t=1;t<=5;t++){u32 f=0;for(int a=0;a<32;a++)if(__builtin_popcount(a)>=t)f|=1u<<a;T[t-1]=nrm(f);}
  int g=0,p[5]={0,1,2,3,4};
  do{ for(int comp=0;comp<2;comp++){
      int pm[32]; for(int a=0;a<32;a++){int b=0;for(int i=0;i<5;i++)if(a>>i&1)b|=1<<p[i]; if(comp)b^=31; pm[a]=b;}
      for(int h=0;h<4;h++)for(int x=0;x<256;x++){u32 r=0;for(int j=0;j<8;j++)if(x>>j&1)r|=1u<<pm[8*h+j];P[g][h][x]=r;}
      g++; }
  }while(next_permutation(p,p+5));
  vector<K> cur; {K e; memset(e.a,0,sizeof e.a); cur.push_back(e);}
  double t0=omp_get_wtime();
  for(int d=0;d<L;d++){
    int rem2=L-d-1;
    vector<unordered_set<K,KH>> loc(omp_get_max_threads());
    #pragma omp parallel
    {
      auto&mine=loc[omp_get_thread_num()];
      unordered_set<u32> inS;
      #pragma omp for schedule(dynamic,16)
      for(size_t si=0;si<cur.size();si++){
        const K&st=cur[si]; u32 s[MX]; int n=0; while(n<MX&&st.a[n]){s[n]=st.a[n];n++;}
        u32 all[24]; int na=0; for(int i=0;i<5;i++)all[na++]=V[i]; for(int i=0;i<n;i++)all[na++]=s[i];
        int have=0; for(int i=0;i<n;i++)if(isThr(s[i]))have++;
        inS.clear(); for(int i=0;i<n;i++)inS.insert(s[i]);
        for(int k=1;k<na;k++)for(int j=0;j<k;j++){
          u32 u=all[j],v=all[k]; u32 r[5]={u&v,u&~v,~u&v,~u&~v,u^v};
          for(int o=0;o<5;o++){u32 x=nrm(r[o]); if(x==0||isVar(x)||inS.count(x))continue;
            bool dup=false; for(int q=0;q<o;q++)if(nrm(r[q])==x)dup=true; if(dup)continue;
            int m=5-have-(isThr(x)?1:0); if(m>rem2)continue;
            u32 ns[MX]; memcpy(ns,s,n*4); ns[n]=x; int nn=n+1;
            inS.insert(x);
            u32 a2[24]; int n2=0; for(int i=0;i<5;i++)a2[n2++]=V[i]; for(int i=0;i<nn;i++)a2[n2++]=ns[i];
            bool sat[24]; memset(sat,0,sizeof sat);
            for(int kk=1;kk<n2;kk++)for(int jj=0;jj<kk;jj++){
              u32 uu=a2[jj],vv=a2[kk]; u32 rr[5]={uu&vv,uu&~vv,~uu&vv,~uu&~vv,uu^vv};
              for(int oo=0;oo<5;oo++){u32 y=nrm(rr[oo]); if(y&&y!=uu&&y!=vv&&inS.count(y)){sat[jj]=sat[kk]=true;break;}}
            }
            inS.erase(x);
            int u_=0; for(int i=0;i<nn;i++)if(!isThr(ns[i])&&!sat[5+i])u_++;
            if(u_>rem2+m)continue;
            int kv_[10]; if(killsOf(ns,nn,kv_)>Kcap)continue;
            mine.insert(canon(ns,nn));
          }
        }
      }
    }
    unordered_set<K,KH> all; for(auto&l:loc){ for(auto&k:l)all.insert(k); l.clear(); }
    cur.assign(all.begin(),all.end());
    fprintf(stderr,"depth %d states %zu t=%.1f\n",d+1,cur.size(),omp_get_wtime()-t0); fflush(stderr);
  }
  map<int,long> hist; int shown=0;
  for(auto&k:cur){int n=0;while(n<MX&&k.a[n])n++; int kv[10]; int mk=killsOf(k.a,n,kv); hist[mk]++;
    if(shown<3){shown++;printf("FAMILY tables:");for(int i=0;i<n;i++)printf(" %u",k.a[i]);printf("\n kills:");for(int i=0;i<10;i++)printf(" %d",kv[i]);printf("\n");}}
  printf("n=5 L=%d cap=%d families=%zu time=%.1fs hist:",L,Kcap,cur.size(),omp_get_wtime()-t0);
  for(auto&h:hist)printf(" %d:%ld",h.first,h.second); printf("\n");
}
