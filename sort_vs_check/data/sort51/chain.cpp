// C++ search: does an L-gate B2 chain compute all thresholds T_1..T_n of n vars?  usage: chain n L
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,L,R; u64 MASK;
u64 tab[40]; int use_[40]; int sup[40]; // support var mask
u64 T[8]; int nt;
u64 nodes, found; u64 cntD[40];
int jj[40],kk[40],oo[40];
static inline u64 nrm(u64 t){return (t&1)?(t^MASK):t;}
inline int tindex(u64 x){for(int i=0;i<nt;i++)if(T[i]==x)return i;return -1;}
int have; // bitmask of targets present
int dang; // gates (non-target) with use 0
int unusedVars;
void report(int tot){
  printf("FOUND:");for(int i=n;i<tot;i++)printf(" [%d,%d,op%d,%llu]",jj[i],kk[i],oo[i],tab[i]);puts("");fflush(stdout);
}
void dfs(int m, int lj,int lk,int lo){
  nodes++; cntD[m]++;
  int g=m-n, rem=L-g;
  int miss=nt-__builtin_popcount(have);
  if(miss==0){ if(dang==0&&unusedVars==0){found++; if(found<=3)report(m);} return;}
  if(rem<miss) return;
  if(unusedVars+dang>2*rem) return;
  bool forced=(rem==miss);
  for(int k=1;k<m;k++)for(int j=0;j<k;j++){
    u64 u=tab[j],v=tab[k];
    u64 r[5]={u&v,u&~v&MASK,~u&MASK&v,~(u|v)&MASK,u^v};
    for(int o=0;o<5;o++){
      if(m>n&&k!=m-1){ if(!(k>lk||(k==lk&&(j>lj||(j==lj&&o>lo)))))continue; }
      u64 x=nrm(r[o]); if(x==0)continue;
      bool dup=false;for(int i=0;i<m;i++)if(tab[i]==x){dup=true;break;}
      if(dup)continue;
      int ti=tindex(x);
      if(forced&&ti<0)continue;
      // update
      tab[m]=x; jj[m]=j;kk[m]=k;oo[m]=o; sup[m]=sup[j]|sup[k];
      int sd=dang, su=unusedVars, sh=have;
      if(use_[j]++==0){ if(j<n)unusedVars--; else if(tindex(tab[j])<0)dang--; }
      if(use_[k]++==0){ if(k<n)unusedVars--; else if(tindex(tab[k])<0)dang--; }
      use_[m]=0;
      if(ti>=0)have|=1<<ti; else dang++;
      dfs(m+1,j,k,o);
      dang=sd;unusedVars=su;have=sh;use_[j]--;use_[k]--;
    }
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]);L=atoi(argv[2]);R=1<<n;MASK=(R==64)?~0ULL:((1ULL<<R)-1);
  for(int i=0;i<n;i++){u64 t=0;for(int a=0;a<R;a++)if(a>>i&1)t|=1ULL<<a;tab[i]=t;sup[i]=1<<i;}
  nt=n;for(int t=1;t<=n;t++){u64 f=0;for(int a=0;a<R;a++)if(__builtin_popcount(a)>=t)f|=1ULL<<a;T[t-1]=nrm(f);}
  unusedVars=n;dang=0;have=0;
  auto t0=chrono::steady_clock::now();
  dfs(n,0,0,0);
  double s=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("n=%d L=%d found=%llu nodes=%llu time=%.2fs\n",n,L,found,nodes,s);
  for(int i=n;i<=n+L;i++)printf("d%d:%llu ",i-n,cntD[i]);puts("");
}
