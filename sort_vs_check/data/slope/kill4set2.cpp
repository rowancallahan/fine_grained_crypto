// set-based enumerator of SL families containing all nrm(T_k), size L; BFS by levels, canon under S4 x global complement.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
static inline u32 nrm(u32 t){return (t&1)?(t^65535):t;}
static const u32 V[4]={43690,52428,61680,65280};
u32 T[4]; int NG=48; u16 P[48][2][256];
static const int MX=12;
struct K{ u16 a[MX]; bool operator==(const K&o)const{return memcmp(a,o.a,sizeof a)==0;} };
struct KH{ size_t operator()(const K&k)const{ u64 h=1469598103934665603ULL; const u64*p=(const u64*)k.a; for(int i=0;i<3;i++){h^=p[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;} return h;} };
static inline u32 app(int g,u32 t){return P[g][0][t&255]|P[g][1][t>>8];}
static inline bool isThr(u32 x){return x==T[0]||x==T[1]||x==T[2]||x==T[3];}
static inline bool isVar(u32 x){return x==V[0]||x==V[1]||x==V[2]||x==V[3];}
K canon(const u16*s,int n){
  K best; bool have=false; u16 m[MX];
  for(int g=0;g<NG;g++){
    for(int i=0;i<n;i++)m[i]=nrm(app(g,s[i]));
    sort(m,m+n);
    K k; memset(k.a,0,sizeof k.a); memcpy(k.a,m,n*2);
    if(!have||memcmp(k.a,best.a,sizeof k.a)<0){ // need lexicographic by value, memcmp on little endian is not; use manual
    }
    bool less=!have; if(have){for(int i=0;i<n;i++){if(k.a[i]!=best.a[i]){less=k.a[i]<best.a[i];break;}}}
    if(less){best=k;have=true;}
  }
  return best;
}
// restriction
static inline u32 restr(u32 t,int v,int c){
  if(c){u32 m=V[v];u32 x=t&m;return x|(x>>(1<<v));}
  else{u32 m=~V[v]&65535;u32 x=t&m;return x|(x<<(1<<v));}
}
int MODE=1;
int twoKill(const u16*s,int n,int*kv){
  int mk=0,idx=0;
  for(int v=0;v<4;v++)for(int u=0;u<4;u++)if(u!=v)for(int c=0;c<2;c++)for(int d=0;d<2;d++){
    u16 r[MX]; int m=0;
    for(int i=0;i<n;i++){u32 x=nrm(restr(restr(s[i],v,c),u,d)); if(x==0||isVar(x))continue; r[m++]=x;}
    sort(r,r+m); int dd=unique(r,r+m)-r; int k=n-dd; if(idx<24)kv[idx]=k; idx++; mk=max(mk,k);
  }
  return mk;
}
int killsOf(const u16*s,int n,int*kv){
  if(MODE==2){int tmp[64]; int r=twoKill(s,n,tmp); for(int i=0;i<8;i++)kv[i]=tmp[i]; return r;}
  int mk=0;
  for(int v=0;v<4;v++)for(int c=0;c<2;c++){
    vector<u32> r;
    for(int i=0;i<n;i++){u32 x=nrm(restr(s[i],v,c)); if(x==0||isVar(x))continue; r.push_back(x);}
    sort(r.begin(),r.end()); int d=unique(r.begin(),r.end())-r.begin();
    int k=n-d; kv[v*2+c]=k; mk=max(mk,k);
  }
  return mk;
}
int main(int argc,char**argv){
  int L=atoi(argv[1]); int prune=argc>2?atoi(argv[2]):1; int Kcap=argc>3?atoi(argv[3]):99; MODE=argc>4?atoi(argv[4]):1;
  for(int t=1;t<=4;t++){u32 f=0;for(int a=0;a<16;a++)if(__builtin_popcount(a)>=t)f|=1u<<a;T[t-1]=nrm(f);}
  int g=0; int p[4]={0,1,2,3};
  do{ for(int comp=0;comp<2;comp++){
      int pm[16];
      for(int a=0;a<16;a++){int b=0;for(int i=0;i<4;i++)if(a>>i&1)b|=1<<p[i]; if(comp)b^=15; pm[a]=b;}
      for(int h=0;h<2;h++)for(int x=0;x<256;x++){u32 r=0;for(int j=0;j<8;j++)if(x>>j&1)r|=1u<<pm[8*h+j];P[g][h][x]=r;}
      g++; }
  }while(next_permutation(p,p+4));
  vector<K> cur; {K e; memset(e.a,0,sizeof e.a); cur.push_back(e);}
  double t0=omp_get_wtime();
  for(int d=0;d<L;d++){
    int rem2=L-d-1;
    vector<unordered_set<K,KH>> loc(omp_get_max_threads());
    #pragma omp parallel
    {
      auto&mine=loc[omp_get_thread_num()];
      vector<u16> inS(65536,0);
      #pragma omp for schedule(dynamic,64)
      for(size_t si=0;si<cur.size();si++){
        const K&st=cur[si]; u16 s[MX]; int n=0; while(n<MX&&st.a[n])s[n++]=st.a[n];
        u32 all[20]; int na=0; for(int i=0;i<4;i++)all[na++]=V[i]; for(int i=0;i<n;i++)all[na++]=s[i];
        int have=0; for(int t=0;t<4;t++)for(int i=0;i<n;i++)if(s[i]==T[t])have++;
        for(int i=0;i<n;i++)inS[s[i]]=1;
        for(int k=1;k<na;k++)for(int j=0;j<k;j++){
          u32 u=all[j],v=all[k]; u32 r[5]={u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v};
          for(int o=0;o<5;o++){u32 x=nrm(r[o]); if(x==0||isVar(x)||inS[x])continue;
            bool dup=false; for(int q=0;q<o;q++)if(nrm(r[q])==x)dup=true; if(dup)continue;
            int m=4-have-(isThr(x)?1:0); if(m>rem2)continue;
            u16 ns[MX]; memcpy(ns,s,n*2); ns[n]=x; int nn=n+1; 
            if(prune){
              // unsatisfied count
              inS[x]=1;
              u32 a2[20]; int n2=0; for(int i=0;i<4;i++)a2[n2++]=V[i]; for(int i=0;i<nn;i++)a2[n2++]=ns[i];
              bool sat[20]; memset(sat,0,sizeof sat);
              for(int kk=1;kk<n2;kk++)for(int jj=0;jj<kk;jj++){
                u32 uu=a2[jj],vv=a2[kk]; u32 rr[5]={uu&vv,uu&~vv&65535,~uu&65535&vv,~uu&~vv&65535,uu^vv};
                for(int oo=0;oo<5;oo++){u32 y=nrm(rr[oo]); if(y&&inS[y]&&y!=uu&&y!=vv){sat[jj]=sat[kk]=true;break;}}
              }
              inS[x]=0;
              int u_=0; for(int i=0;i<nn;i++)if(!isThr(ns[i])&&!sat[4+i])u_++;
              if(u_>rem2+m)continue;
            }
            if(Kcap<99){int kv_[8]; if(killsOf(ns,nn,kv_)>Kcap)continue;}
            K c=canon(ns,nn); mine.insert(c);
          }
        }
        for(int i=0;i<n;i++)inS[s[i]]=0;
      }
    }
    unordered_set<K,KH> all; for(auto&l:loc){ for(auto&k:l)all.insert(k); l.clear(); }
    cur.assign(all.begin(),all.end());
    fprintf(stderr,"depth %d states %zu t=%.1f\n",d+1,cur.size(),omp_get_wtime()-t0);
  }
  // evaluate
  map<int,long> hist; int best=99; vector<K> bestf; long all4=0; vector<K> all4f;
  for(auto&k:cur){
    int n=0; while(n<MX&&k.a[n])n++;
    bool ok=true; for(int t=0;t<4;t++){bool f=false;for(int i=0;i<n;i++)if(k.a[i]==T[t])f=true; if(!f)ok=false;}
    if(!ok||n!=L){printf("BAD family\n");continue;}
    int kv[8]; int mk=killsOf(k.a,n,kv); hist[mk]++;
    bool a4=true; for(int i=0;i<8;i++)if(kv[i]!=4)a4=false; if(a4){all4++; if(all4f.size()<5)all4f.push_back(k);}
    if(mk<best){best=mk;bestf.clear();} if(mk==best&&bestf.size()<3)bestf.push_back(k);
  }
  printf("L=%d families=%zu time=%.1fs\nhist MaxKill:",L,cur.size(),omp_get_wtime()-t0);
  for(auto&h:hist)printf(" %d:%ld",h.first,h.second); printf("\nmin MaxKill=%d\nall-kills-equal-4 families: %ld\n",best,all4);
  auto pr=[&](const K&k,const char*tag){int n=0;while(n<MX&&k.a[n])n++;int kv[8];int mk=killsOf(k.a,n,kv);printf("%s tables:",tag);for(int i=0;i<n;i++)printf(" %u",k.a[i]);printf("\n  (first 8 of kills)(v,c order x0=0,x0=1,..):");for(int i=0;i<8;i++)printf(" %d",kv[i]);printf(" max=%d\n",mk);};
  for(auto&k:bestf)pr(k,"MIN");
  for(auto&k:all4f)pr(k,"ALL4");
}
