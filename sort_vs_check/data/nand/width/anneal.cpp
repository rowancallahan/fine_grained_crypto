// NAND sorter annealer: anneal.cpp init.txt out.txt seed seconds spare
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,w,N,G,NO,W;
vector<int> ga,gb,outs; vector<vector<u64>> tt, tgt;
mt19937_64 rng;
void evalfrom(int g){ // recompute gates g..G-1
  for(int i=g;i<G;i++){ u64*d=tt[N+i].data(); u64*x=tt[ga[i]].data(); u64*y=tt[gb[i]].data(); for(int k=0;k<W;k++) d[k]=~(x[k]&y[k]); }
}
bool okout(){ for(int o=0;o<NO;o++) if(memcmp(tt[outs[o]].data(),tgt[o].data(),W*8)) return false; return true; }
int livecount(){ vector<char> u(N+G,0); for(int o:outs)u[o]=1; int c=0; for(int i=G-1;i>=0;i--) if(u[N+i]){c++;u[ga[i]]=1;u[gb[i]]=1;} return c;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int g0; fscanf(f,"%d %d %d %d",&n,&w,&g0,&NO); N=n*w; outs.resize(NO); for(auto&o:outs)fscanf(f,"%d",&o);
  int spare=atoi(argv[5]); G=g0+spare; ga.resize(G);gb.resize(G); for(int i=0;i<g0;i++)fscanf(f,"%d %d",&ga[i],&gb[i]);
  rng.seed(atoi(argv[3]));
  { // interleave spare gates at random positions
    vector<int> pos(G); iota(pos.begin(),pos.end(),0); vector<int> isspare(G,0);
    vector<int> slots(G); for(int i=0;i<G;i++)slots[i]=i; shuffle(slots.begin(),slots.end(),rng);
    for(int i=0;i<spare;i++) isspare[slots[i]]=1;
    vector<int> mp(N+G); for(int i=0;i<N;i++)mp[i]=i; vector<int> na(G,0),nb(G,0),no; int k=0;
    for(int i=0;i<G;i++){ if(isspare[i]){na[i]=0;nb[i]=0;} else {na[i]=mp[ga[k]];nb[i]=mp[gb[k]]; mp[N+k]=N+i; k++;} }
    for(int o:outs)no.push_back(mp[o]); ga=na;gb=nb;outs=no; }
 double secs=atof(argv[4]);
  int T=1<<N; W=max(1,T/64); tt.assign(N+G,vector<u64>(W,0)); tgt.assign(NO,vector<u64>(W,0));
  for(int x=0;x<T;x++){ for(int p=0;p<N;p++) if((x>>p)&1) tt[p][x/64]|=1ULL<<(x%64);
    vector<int> keys(n); for(int i=0;i<n;i++){int v=0; for(int j=0;j<w;j++) v|=((x>>(i*w+j))&1)<<(w-1-j); keys[i]=v;} sort(keys.begin(),keys.end());
    for(int i=0;i<n;i++)for(int j=0;j<w;j++) if((keys[i]>>(w-1-j))&1) tgt[i*w+j][x/64]|=1ULL<<(x%64);}
  if(T<64){fprintf(stderr,"small\n");return 1;}
  evalfrom(0); if(!okout()){fprintf(stderr,"seed bad\n");return 1;}
  int cur=livecount(),best=cur; auto bga=ga,bgb=gb; auto bouts=outs;
  auto t0=chrono::steady_clock::now(); double Temp=0.6; long it=0;
  vector<u64> save(W);
  while(true){
    it++; if((it&1023)==0){ double e=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(e>secs)break; Temp=0.5*(1-e/secs)+0.08; }
    int r=rng()%100;
    if(r<8){ // output redirect to equal wire
      int o=rng()%NO; int c=rng()%(N+G); if(c==outs[o]||memcmp(tt[c].data(),tgt[o].data(),W*8))continue;
      int old=outs[o]; outs[o]=c; int nl=livecount(); int d=nl-cur;
      if(d<=0||exp(-d/Temp)>(rng()%100000)/1e5){cur=nl;} else outs[o]=old;
    } else {
      int g=rng()%G; int a=rng()%(N+g), b=rng()%(N+g);
      if(r<40){ // bias: pick from live-ish recent
        a=rng()%(N+g); b=rng()%(N+g);}
      if(a>b)swap(a,b);
      int oa=ga[g],ob=gb[g]; if(a==oa&&b==ob)continue;
      // save tts from g on
      static vector<vector<u64>> sv; sv.assign(G-g,vector<u64>());
      for(int i=g;i<G;i++) sv[i-g]=tt[N+i];
      ga[g]=a;gb[g]=b; evalfrom(g);
      bool ok=okout(); int nl=0; if(ok) nl=livecount();
      if(ok){ int d=nl-cur; if(d<=0||exp(-d/Temp)>(rng()%100000)/1e5){cur=nl;} else ok=false; }
      if(!ok){ ga[g]=oa;gb[g]=ob; for(int i=g;i<G;i++) tt[N+i]=sv[i-g]; }
    }
    if(cur<best){best=cur;bga=ga;bgb=gb;bouts=outs; fprintf(stderr,"best %d it %ld\n",best,it);}
  }
  // write compacted best
  ga=bga;gb=bgb;outs=bouts; vector<char> u(N+G,0); for(int o:outs)u[o]=1; for(int i=G-1;i>=0;i--) if(u[N+i]){u[ga[i]]=1;u[gb[i]]=1;}
  vector<int> mp(N+G); for(int i=0;i<N;i++)mp[i]=i; vector<pair<int,int>> ng;
  for(int i=0;i<G;i++) if(u[N+i]){mp[N+i]=N+ng.size(); ng.push_back({mp[ga[i]],mp[gb[i]]});}
  FILE*o=fopen(argv[2],"w"); fprintf(o,"%d %d %zu %d\n",n,w,ng.size(),NO); for(int x:outs)fprintf(o,"%d ",mp[x]); fprintf(o,"\n"); for(auto&p:ng)fprintf(o,"%d %d\n",p.first,p.second);
  printf("%s final %zu\n",argv[1],ng.size());
}
