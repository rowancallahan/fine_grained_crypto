#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
static inline u32 nrm(u32 t){return (t&1)?(t^65535):t;}
u32 T[4]; int tg[4]; // target tables normalized
u32 tab[16]; int usedc[16]; // use count
int L; // total new gates allowed
unsigned long long nodes; bool found; u32 sol[16];
int nv=4; int FIRST=0;
bool isT(u32 x){for(int i=0;i<4;i++)if(T[i]==x)return true;return false;}
int missing(int n){int m=0;for(int t=0;t<4;t++){bool p=false;for(int i=4;i<n;i++)if(tab[i]==T[t])p=true;if(!p)m++;}return m;}
int unusedNT(int n){int u=0;for(int i=4;i<n;i++)if(!usedc[i]&&!isT(tab[i]))u++;return u;}
int lastj,lastk; 
void dfs(int n,int lj,int lk,int op0){
  nodes++;
  int g=n-4; int m=missing(n);
  if(m==0){ if(unusedNT(n)==0){found=true;for(int i=4;i<n;i++)sol[i]=tab[i];} return;}
  int rem=L-g; if(rem<m) return;
  if(unusedNT(n)>2*rem) {}
  bool forced=(rem==m);
  for(int k=1;k<n&&!found;k++)for(int j=0;j<k&&!found;j++){
    // canonical: if gate doesn't use n-1 (k!=n-1), key (j,k) must be > previous key
    if(n>4 && k!=n-1){ if(!(k>lk||(k==lk&&j>lj)))continue; }
    u32 u=tab[j],v=tab[k];
    u32 r[5]={u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v};
    for(int o=0;o<5;o++){
      if(n==4&&FIRST&&!(j==0&&k==1&&o==0))continue;
      u32 x=nrm(r[o]);
      if(x==0)continue;
      bool dup=false;for(int i=0;i<n;i++)if(tab[i]==x){dup=true;break;}
      if(dup)continue;
      if(forced&&!isT(x))continue;
      tab[n]=x;usedc[n]=0;usedc[j]++;usedc[k]++;
      dfs(n+1,j,k,o);
      usedc[j]--;usedc[k]--;
    }
  }
}
int main(int argc,char**argv){
  L=atoi(argv[1]); if(argc>2)FIRST=1;
  u32 V[4]={43690,52428,61680,65280};
  for(int i=0;i<4;i++)tab[i]=V[i];
  for(int t=1;t<=4;t++){u32 f=0;for(int a=0;a<16;a++)if(__builtin_popcount(a)>=t)f|=1u<<a;T[t-1]=nrm(f);}
  // T1=OR ... note bit a of table = value on assignment a
  auto t0=chrono::steady_clock::now();
  dfs(4,0,0,0);
  double s=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("L=%d found=%d nodes=%llu time=%.2fs\n",L,(int)found,nodes,s);
  if(found){for(int i=4;i<4+L&&sol[i]||i<4+L&&i<16&&sol[i];i++)printf("%u ",sol[i]);puts("");}
}
