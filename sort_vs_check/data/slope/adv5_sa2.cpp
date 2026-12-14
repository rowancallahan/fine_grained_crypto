// SA over B2 circuits: usage adv5_sa n G seconds seed [seedfile]
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,R,G; u64 FM, VM[8], TH[8], VN[8]; 
struct Gt{int a,b,tt;}; 
static inline u64 nrm(u64 f){return (f&1)?(f^FM):f;}
static inline u64 ev(u64 x,u64 y,int tt){u64 r=0; if(tt&1)r|=~x&~y; if(tt&2)r|=~x&y; if(tt&4)r|=x&~y; if(tt&8)r|=x&y; return r&FM;}
// tt bit (2p+q): index p=x value,q=y value ; bit0:(0,0),1:(0,1),2:(1,0),3:(1,1)
vector<u64> tab; 
struct Res{int dist;int miss,mk,sum,N;int k[16];};
bool isTriv(u64 c){ if(c==0) return true; for(int i=0;i<n;i++) if(c==VN[i]) return true; return false;}
Res eval(const vector<Gt>&g){
  tab.assign(n+G,0); for(int i=0;i<n;i++) tab[i]=VM[i];
  for(int k=0;k<G;k++) tab[n+k]=ev(tab[g[k].a],tab[g[k].b],g[k].tt);
  Res r; r.miss=0; r.dist=0; for(int t=1;t<=n;t++){u64 T=nrm(TH[t]); int bd=99; for(int k=0;k<G;k++){int d=__builtin_popcountll(nrm(tab[n+k])^T); if(d<bd)bd=d;} if(bd>0){r.miss++; r.dist+=bd;}}
  vector<u64> s; for(int k=0;k<G;k++){u64 c=nrm(tab[n+k]); if(!isTriv(c)) s.push_back(c);} sort(s.begin(),s.end()); s.erase(unique(s.begin(),s.end()),s.end()); r.N=s.size();
  r.mk=0;r.sum=0;int idx=0;
  for(int v=0;v<n;v++)for(int c=0;c<2;c++){
    int sh=1<<v; vector<u64> q;
    for(int k=0;k<G;k++){u64 f=tab[n+k]; u64 m=VM[v]; u64 h; if(c) {h=f&m; h|=h>>sh;} else {h=f&~m&FM; h|=h<<sh;} u64 cc=nrm(h&FM); if(!isTriv(cc)) q.push_back(cc);}
    sort(q.begin(),q.end()); int d=unique(q.begin(),q.end())-q.begin(); int kl=r.N-d; r.k[idx++]=kl; r.mk=max(r.mk,kl); r.sum+=kl;}
  return r;}
double cost(const Res&r){return 12.0*r.dist+30.0*r.miss+20.0*max(0,r.mk-0)+0.3*r.sum;}
int main(int argc,char**argv){
  n=atoi(argv[1]);G=atoi(argv[2]);double secs=atof(argv[3]);int seed=atoi(argv[4]); mt19937_64 rng(seed);
  R=1<<n; FM=(R==64)?~0ULL:((1ULL<<R)-1);
  for(int i=0;i<n;i++){u64 m=0;for(int a=0;a<R;a++)if(a>>i&1)m|=1ULL<<a;VM[i]=m;VN[i]=nrm(m);}
  for(int t=1;t<=n;t++){u64 m=0;for(int a=0;a<R;a++)if(__builtin_popcount(a)>=t)m|=1ULL<<a;TH[t]=m;}
  vector<Gt> g(G);
  for(int k=0;k<G;k++){int w=n+k; g[k].a=rng()%w; g[k].b=rng()%w; g[k].tt=rng()%16;}
  if(argc>5){ ifstream f(argv[5]); int m; f>>m; for(int k=0;k<m&&k<G;k++){f>>g[k].a>>g[k].b>>g[k].tt;} }
  Res cur=eval(g); double cc=cost(cur); Res best=cur; vector<Gt> bg=g; double bc=cc;
  auto t0=chrono::steady_clock::now(); long it=0; double T=3.0; double T0=atof(getenv("T0")?getenv("T0"):"3");
  map<int,long> hist;
  while(true){
    if((it&1023)==0){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs)break; T=T0*(1-el/secs)+0.3;}
    it++;
    vector<Gt> h=g; int nm=1+(rng()%3==0);
    for(int z=0;z<nm;z++){int k=rng()%G; int w=n+k; int ty=rng()%3; if(ty==0)h[k].a=rng()%w; else if(ty==1)h[k].b=rng()%w; else h[k].tt=rng()%16;}
    Res r=eval(h); double c=cost(r);
    if(c<=cc|| exp((cc-c)/T)>(rng()%1000000)/1e6){g=h;cur=r;cc=c; if(r.miss==0){hist[r.mk]++; if(r.mk<best.mk||best.miss>0||(r.mk==best.mk&&r.sum<best.sum)){best=r;bg=g;bc=c;}}}
  }
  printf("n=%d G=%d seed=%d iters=%ld best miss=%d mk=%d sum=%d N=%d kills:",n,G,seed,it,best.miss,best.mk,best.sum,best.N);
  for(int i=0;i<2*n;i++)printf(" %d",best.k[i]); printf("\nhist(mk of accepted valid):"); for(auto&p:hist)printf(" %d:%ld",p.first,p.second);
  printf("\ngates:"); for(auto&x:bg)printf(" [%d,%d,%d]",x.a,x.b,x.tt); printf("\n");
}
