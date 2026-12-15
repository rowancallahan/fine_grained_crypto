// Exhaustive search: smallest straight-line (SL) family (classes up to complement) containing
// the outputs of the sorter of n keys of w bits.  Usage: fam n w B [splitdepth lo hi]
//  - DFS over SETS of classes, canonical build order = "greedy smallest buildable first"
//    (lazy: when x is chosen from candidate list C, every y<x in C is forbidden for the rest of the branch).
//  - budget prune: |S| + missing targets <= B; when equal only targets may be added.
//  - symmetry: key permutations and complement-all-inputs (maps outputs to outputs up to complement).
//    Used only at the root (first class x1 must be orbit-minimal and all root candidates with smaller
//    orbit-min are forbidden): complete because the family in an orbit with least x1 survives.
//  - chunking: nodes at depth `splitdepth` are numbered in DFS order; only those in [lo,hi) are expanded.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,w,nv,B; u64 FULL; u64 atoms[8]; vector<u64> targets;
static inline u64 nrm(u64 t){return (t&1)?(~t&FULL):t;}
vector<vector<int>> gmaps; // assignment permutations
u64 applyp(const vector<int>&m,u64 t){u64 r=0;for(int a=0;a<(1<<nv);a++)if(t>>a&1)r|=1ULL<<m[a];return r;}
u64 orbmin(u64 t){u64 b=t;for(auto&m:gmaps){u64 x=nrm(applyp(m,t));if(x<b)b=x;}return b;}
// forbidden set with undo
vector<u64> fb; unordered_set<u64> fbs;
vector<u64> wires; vector<u64> S;
int ntarg; 
long long nodes=0,found=0; int splitd=-1; long long lo=0,hi=1LL<<62,cnt=0; bool stopfirst=false; int bestsize=1000;
static bool isTarget(u64 x){for(u64 t:targets)if(t==x)return true;return false;}
void report(){found++; if((int)S.size()<bestsize){bestsize=S.size();printf("FOUND size %zu:",S.size());for(u64 x:S)printf(" %llx",x);printf("\n");fflush(stdout);}}
void dfs(vector<u64> cand,int missing){
  nodes++;
  int depth=S.size();
  if(missing==0){report();return;}
  int r=B-depth; // steps remaining
  if(r<missing)return;
  if(depth==splitd){ long long c=cnt++; if(c<lo||c>=hi)return; }
  bool onlyT=(r==missing);
  vector<u64> iter; for(u64 y:cand){ if(onlyT&&!isTarget(y))continue; iter.push_back(y);}
  // iterate in ascending order; forbidding smaller ones is realised by the cand list trimming
  size_t fbmark=fb.size();
  for(size_t i=0;i<iter.size();i++){
    u64 x=iter[i];
    // forbid candidates smaller than x (all of cand < x), done incrementally: after finishing x, forbid x itself
    // build child cand
    vector<u64> nc; nc.reserve(cand.size()+wires.size()*5);
    for(u64 y:cand) if(y>x && !fbs.count(y)) nc.push_back(y);
    size_t wn=wires.size();
    vector<u64> add;
    for(size_t j=0;j<wn;j++){u64 u=wires[j];u64 q[5]={x&u,x&~u&FULL,~x&FULL&u,~x&~u&FULL,x^u};
      for(int k=0;k<5;k++){u64 z=nrm(q[k]); if(!z||z==x)continue; bool dup=false;for(size_t a=0;a<wn;a++)if(wires[a]==z){dup=true;break;} if(dup)continue; if(fbs.count(z))continue; add.push_back(z);}}
    // also candidates y<x in cand are forbidden (they were forbidden by earlier iterations' push, see below)
    sort(add.begin(),add.end());add.erase(unique(add.begin(),add.end()),add.end());
    vector<u64> m; m.reserve(nc.size()+add.size());
    set_union(nc.begin(),nc.end(),add.begin(),add.end(),back_inserter(m)); // nc sorted (cand sorted)
    // remove x's own presence handled (x not > x). 
    int miss2=missing-(isTarget(x)?1:0);
    S.push_back(x);wires.push_back(x);
    dfs(m,miss2);
    S.pop_back();wires.pop_back();
    // forbid x for later siblings
    if(!fbs.count(x)){fbs.insert(x);fb.push_back(x);}
  }
  for(size_t i=fbmark;i<fb.size();i++)fbs.erase(fb[i]); fb.resize(fbmark);
}
int main(int argc,char**argv){
  n=atoi(argv[1]);w=atoi(argv[2]);B=atoi(argv[3]); if(argc>4){splitd=atoi(argv[4]);lo=atoll(argv[5]);hi=atoll(argv[6]);}
  nv=n*w; FULL=(nv==6)?~0ULL:((1ULL<<(1<<nv))-1);
  for(int v=0;v<nv;v++){u64 t=0;for(int a=0;a<(1<<nv);a++)if(a>>v&1)t|=1ULL<<a;atoms[v]=t;wires.push_back(t);}
  for(int k=0;k<n;k++)for(int j=0;j<w;j++){u64 t=0;for(int a=0;a<(1<<nv);a++){vector<int> ks(n);for(int i=0;i<n;i++){int v=0;for(int jj=0;jj<w;jj++)v=v*2+((a>>(i*w+jj))&1);ks[i]=v;}sort(ks.begin(),ks.end());if(ks[k]>>(w-1-j)&1)t|=1ULL<<a;}targets.push_back(nrm(t));}
  // symmetries
  vector<int> p(n);iota(p.begin(),p.end(),0);
  do{for(int c=0;c<2;c++){vector<int> m(1<<nv);for(int a=0;a<(1<<nv);a++){int b=0;for(int i=0;i<n;i++)for(int j=0;j<w;j++)if(a>>(i*w+j)&1)b|=1<<(p[i]*w+j); if(c)b^=(1<<nv)-1; m[a]=b;}gmaps.push_back(m);}}while(next_permutation(p.begin(),p.end()));
  // check symmetry preserves targets
  for(auto&m:gmaps){for(u64 t:targets){u64 x=nrm(applyp(m,t));if(!isTarget(x)){fprintf(stderr,"sym broken\n");return 1;}}}
  fprintf(stderr,"n=%d w=%d B=%d nsym=%zu\n",n,w,B,gmaps.size());
  // root: candidates = ops of atoms
  vector<u64> c0; for(int i=0;i<nv;i++)for(int j=0;j<i;j++){u64 x=atoms[i],u=atoms[j];u64 q[5]={x&u,x&~u&FULL,~x&FULL&u,~x&~u&FULL,x^u};for(int k=0;k<5;k++){u64 z=nrm(q[k]);if(z)c0.push_back(z);}}
  sort(c0.begin(),c0.end());c0.erase(unique(c0.begin(),c0.end()),c0.end());
  // remove atoms themselves (ops can equal an atom? and/xor of atoms never equals atom) fine.
  // root with symmetry: iterate x1 orbit-minimal; forbid root cands with orbmin<x1
  auto t0=chrono::steady_clock::now();
  size_t fb0=fb.size();
  for(size_t i=0;i<c0.size();i++){
    u64 x=c0[i];
    if(orbmin(x)==x){
      // forbid root candidates y with orbmin(y)<x (those >x ; those <x are excluded by list trimming)
      size_t mark=fb.size();
      for(u64 y:c0)if(y>x&&orbmin(y)<x&&!fbs.count(y)){fbs.insert(y);fb.push_back(y);}
      vector<u64> nc; for(u64 y:c0)if(y>x&&!fbs.count(y))nc.push_back(y);
      vector<u64> add; size_t wn=wires.size();
      for(size_t j=0;j<wn;j++){u64 u=wires[j];u64 q[5]={x&u,x&~u&FULL,~x&FULL&u,~x&~u&FULL,x^u};
        for(int k=0;k<5;k++){u64 z=nrm(q[k]);if(!z||z==x)continue;bool dup=false;for(u64 a:wires)if(a==z)dup=true;if(dup||fbs.count(z))continue;add.push_back(z);}}
      sort(add.begin(),add.end());add.erase(unique(add.begin(),add.end()),add.end());
      vector<u64> m;set_union(nc.begin(),nc.end(),add.begin(),add.end(),back_inserter(m));
      // note: root candidates <x are forbidden: dropped from nc; but regenerated 'add' entries could be root cands <x
      // (they would be ops of atoms only if involving no x, so add never contains them except via x-ops: ok but check fbs)
      for(size_t a=0;a<i;a++){fbs.insert(c0[a]);fb.push_back(c0[a]);}
      m.erase(remove_if(m.begin(),m.end(),[&](u64 z){return fbs.count(z)>0;}),m.end());
      S.push_back(x);wires.push_back(x);
      dfs(m,(int)targets.size()-(isTarget(x)?1:0));
      S.pop_back();wires.pop_back();
      for(size_t a=mark;a<fb.size();a++)fbs.erase(fb[a]);fb.resize(mark);
    }
  }
  double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("RESULT n=%d w=%d B=%d nodes=%lld found=%lld best=%d splitcount=%lld time=%.2fs\n",n,w,B,nodes,found,bestsize==1000?-1:bestsize,cnt,el);
}
