#include <bits/stdc++.h>
using namespace std;
// semantic SL sets containing sorted_n with K classes. Stats on kills by 1-move and 2-move sequences (to sorted_{n-1}, sorted_{n-2}).
int n; typedef unsigned int u32;
struct Sp{int n,NB;u32 FULL;vector<u32> var;
  void init(int n_){n=n_;NB=1<<n;FULL=(NB==32)?0xffffffffu:((1u<<NB)-1);var.clear();for(int i=0;i<n;i++){u32 m=0;for(int x=0;x<NB;x++)if((x>>i)&1)m|=1u<<x;var.push_back(m);}}
  u32 norm(u32 f)const{return (f&1)?(~f)&FULL:f;}
  bool triv(u32 f)const{if(f==0)return true;for(auto v:var)if(f==v)return true;return false;}
};
Sp P[8];
// moves from space n to n-1: maps y index -> x index
vector<vector<int>> mv[8]; vector<string> mvn[8];
void mkmoves(int n){int NB2=1<<(n-1);
  {vector<int> m(NB2);for(int y=0;y<NB2;y++)m[y]=y<<1;mv[n].push_back(m);mvn[n].push_back("L0");}
  {vector<int> m(NB2);for(int y=0;y<NB2;y++)m[y]=y|(1<<(n-1));mv[n].push_back(m);mvn[n].push_back("R1");}
  for(int i=0;i+1<n;i++){vector<int> m(NB2);for(int y=0;y<NB2;y++){int lo=y&((1<<(i+1))-1);int hi=y>>i;m[y]=lo|(hi<<(i+1));}mv[n].push_back(m);mvn[n].push_back("I"+to_string(i));}
}
u32 app(const vector<int>&m,u32 f){u32 r=0;for(size_t y=0;y<m.size();y++)if((f>>m[y])&1)r|=1u<<y;return r;}
vector<u32> image(int nn,int mi,const vector<u32>&S){vector<u32> r;for(u32 f:S){u32 g=P[nn-1].norm(app(mv[nn][mi],f));if(!P[nn-1].triv(g)&&find(r.begin(),r.end(),g)==r.end())r.push_back(g);}return r;}
int K;long long cnt=0;vector<u32> S;u32 sortedF;
map<pair<int,int>,long long> hist; // (best1,best2)
long long L0L0hist[20]; long long LRhist[20]; int printed=0;
void check(){cnt++;
  int b1=0,b2=0;int kLL=0,kLR=0;
  for(size_t a=0;a<mv[n].size();a++){auto S1=image(n,a,S);int k1=S.size()-S1.size();b1=max(b1,k1);
    if(n>=4)for(size_t b=0;b<mv[n-1].size();b++){auto S2=image(n-1,b,S1);int k2=S.size()-S2.size();b2=max(b2,k2);
      if(a==0&&b==0)kLL=k2; if(a==0&&b==1)kLR=k2;}}
  hist[{b1,b2}]++;L0L0hist[kLL]++;LRhist[kLR]++;
  if((b1<2&&b2<4) && printed<10){printed++;printf("BAD b1=%d b2=%d:",b1,b2);for(u32 f:S)printf(" %x",f);printf("\n");}
}
int suppcount(const vector<u32>&wires){ // number of vars on which no S function depends
  int u=0;const Sp&p=P[n];for(int i=0;i<n;i++){bool dep=false;for(size_t k=n;k<wires.size()&&!dep;k++){u32 f=wires[k];u32 sh=(f>>(1<<i));if(((f^sh)&~p.var[i])&p.FULL)dep=true;}if(!dep)u++;}return u;}
void dfs(vector<u32>&wires){const Sp&p=P[n];int W=wires.size();u32 FULL=p.FULL;
  int R=K-(int)S.size();
  if(suppcount(wires)>R)return;
  if(R==1){for(int i=0;i<W;i++)for(int j=i+1;j<W;j++){u32 u=wires[i],v=wires[j];u32 c[5]={u&v,u&~v&FULL,~u&v&FULL,(~u&~v)&FULL,u^v};
      for(int k=0;k<5;k++)if(p.norm(c[k])==sortedF){S.push_back(sortedF);check();S.pop_back();return;}}return;}
  u32 last=S.empty()?0:S.back();vector<u32> seen;
  for(int i=0;i<W;i++)for(int j=i+1;j<W;j++){u32 u=wires[i],v=wires[j];u32 c[5]={u&v,u&~v&FULL,~u&v&FULL,(~u&~v)&FULL,u^v};
    bool usesLast=(j==W-1)&&!S.empty();
    for(int k=0;k<5;k++){u32 f=p.norm(c[k]);if(p.triv(f))continue;if(f==sortedF)continue;
      if(!(f>last||usesLast))continue;
      bool in=false;for(u32 w:wires)if(w==f){in=true;break;}if(in)continue;
      if(find(seen.begin(),seen.end(),f)!=seen.end())continue;seen.push_back(f);
      S.push_back(f);wires.push_back(f);dfs(wires);wires.pop_back();S.pop_back();}}
}
int main(int argc,char**argv){n=atoi(argv[1]);K=atoi(argv[2]);for(int i=1;i<=n;i++)P[i].init(i);for(int i=2;i<=n;i++)mkmoves(i);
  const Sp&p=P[n];sortedF=0;for(int x=0;x<p.NB;x++){bool ok=true;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(((x>>i)&1)&&!((x>>j)&1))ok=false;if(ok)sortedF|=1u<<x;}sortedF=p.norm(sortedF);
  vector<u32> wires=p.var;dfs(wires);
  printf("n=%d K=%d sets(with dups)=%lld\n",n,K,cnt);
  for(auto&kv:hist)printf(" best1=%d best2=%d : %lld\n",kv.first.first,kv.first.second,kv.second);
  printf(" L0L0 kills:");for(int i=0;i<20;i++)if(L0L0hist[i])printf(" %d:%lld",i,L0L0hist[i]);printf("\n L0R1 kills:");for(int i=0;i<20;i++)if(LRhist[i])printf(" %d:%lld",i,LRhist[i]);printf("\n");
}
