// Enumerate useful chains of exactly L normalised classes over 4 vars containing all thresholds T1..T4;
// for each, compute max over 8 restrictions x_v:=c of kill = L - N(restricted). Report distribution of max-kill.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
static inline u32 nrm(u32 t){return (t&1)?(t^65535):t;}
u32 T[4], tab[24], V[4]={43690,52428,61680,65280}; int usedc[24], L; unsigned long long nodes, sols; long long hist[20];
bool isT(u32 x){for(int i=0;i<4;i++)if(T[i]==x)return true;return false;}
int missing(int n){int m=0;for(int t=0;t<4;t++){bool p=false;for(int i=4;i<n;i++)if(tab[i]==T[t])p=true;if(!p)m++;}return m;}
int unusedNT(int n){int u=0;for(int i=4;i<n;i++)if(!usedc[i]&&!isT(tab[i]))u++;return u;}
u32 restr(u32 t,int v,int c){u32 r=0;for(int a=0;a<16;a++){int b=c?(a|1<<v):(a&~(1<<v));if(t>>b&1)r|=1u<<a;}return nrm(r);}
bool triv(u32 x){if(x==0)return true;for(int i=0;i<4;i++)if(x==V[i])return true;return false;}
int maxkill(int n,int*per){int best=0;for(int v=0;v<4;v++)for(int c=0;c<2;c++){set<u32> s;for(int i=4;i<n;i++){u32 r=restr(tab[i],v,c);if(!triv(r))s.insert(r);}int k=(n-4)-(int)s.size();per[v*2+c]=k;best=max(best,k);}return best;}
u32 worst[24]; int worstk=99;
void dfs(int n,int lj,int lk,int op0){
  nodes++; int g=n-4,m=missing(n);
  if(m==0){ if(g==L&&unusedNT(n)==0){sols++;int per[8];int k=maxkill(n,per);hist[k]++;if(k<worstk){worstk=k;memcpy(worst,tab,sizeof tab);}} if(g==L)return;}
  int rem=L-g; if(rem<m||rem==0) return;
  if(unusedNT(n)>2*rem) return; // each remaining gate can use at most 2 unused
  bool forced=(rem==m);
  for(int k=1;k<n;k++)for(int j=0;j<k;j++){
    u32 u=tab[j],v=tab[k]; u32 r[5]={u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v};
    for(int o=0;o<5;o++){
      if(n>4&&k!=n-1){ if(!(k>lk||(k==lk&&(j>lj||(j==lj&&o>op0)))))continue; }
      u32 x=nrm(r[o]); if(x==0)continue;
      bool dup=false;for(int i=0;i<n;i++)if(tab[i]==x){dup=true;break;} if(dup)continue;
      if(forced&&!isT(x))continue;
      tab[n]=x;usedc[n]=0;usedc[j]++;usedc[k]++; dfs(n+1,j,k,o); usedc[j]--;usedc[k]--;
    }
  }
}
int main(int argc,char**argv){L=atoi(argv[1]);for(int i=0;i<4;i++)tab[i]=V[i];
  for(int t=1;t<=4;t++){u32 f=0;for(int a=0;a<16;a++)if(__builtin_popcount(a)>=t)f|=1u<<a;T[t-1]=nrm(f);}
  dfs(4,0,0,0); printf("L=%d nodes=%llu sols=%llu\n",L,nodes,sols);
  for(int k=0;k<20;k++)if(hist[k])printf(" maxkill=%d: %lld chains\n",k,hist[k]);
  if(sols){printf(" worst chain:");for(int i=4;i<4+L;i++)printf(" %u",worst[i]);puts("");}}
