#include <bits/stdc++.h>
using namespace std;
// n=4 semantic SL sets. find sets containing sorted where no move kills >=2 classes.
int n; int NB; typedef unsigned int u32;
u32 FULL; vector<u32> var;
u32 norm(u32 f){ return (f&1)? (~f)&FULL : f; }
bool triv(u32 f){ if(f==0) return true; for(auto v:var) if(f==v) return true; return false;}
u32 sortedF;
vector<vector<int>> moves; // each: map from y index (0..2^(n-1)-1) to x index
vector<string> mname;
int NB2; u32 FULL2; vector<u32> var2;
u32 norm2(u32 f){ return (f&1)? (~f)&FULL2 : f; }
bool triv2(u32 f){ if(f==0) return true; for(auto v:var2) if(f==v) return true; return false;}
u32 app(const vector<int>&m,u32 f){ u32 r=0; for(int y=0;y<NB2;y++) if((f>>m[y])&1) r|=1u<<y; return r;}
int K; long long cnt=0, bad=0; 
vector<u32> S; int printed=0;
int minBest=100;
void check(){
  cnt++;
  int best=0; 
  for(auto&m:moves){ set<u32> im; for(u32 f:S){u32 g=norm2(app(m,f)); if(!triv2(g)) im.insert(g);} int kills=(int)S.size()-(int)im.size(); best=max(best,kills);}
  if(best<2){ bad++; if(printed<40){printed++; printf("BAD best=%d:",best); for(u32 f:S) printf(" %04x",f); printf("\n");}}
}
void dfs(vector<u32>&wires, int nw_before_last){
  // wires = vars + S. candidates: ops over pairs
  int W=wires.size();
  if((int)S.size()==K-1){
    // last must be sorted
    for(int i=0;i<W;i++)for(int j=i+1;j<W;j++){u32 u=wires[i],v=wires[j];
      u32 c[5]={u&v,u&~v&FULL,~u&v&FULL,(~u&~v)&FULL,u^v};
      for(int k=0;k<5;k++) if(norm(c[k])==sortedF){ S.push_back(sortedF); check(); S.pop_back(); return; }}
    return;
  }
  u32 last = S.empty()?0:S.back();
  set<u32> seen;
  for(int i=0;i<W;i++)for(int j=i+1;j<W;j++){u32 u=wires[i],v=wires[j];
    u32 c[5]={u&v,u&~v&FULL,~u&v&FULL,(~u&~v)&FULL,u^v};
    bool usesLast = (j==W-1) && !S.empty();
    for(int k=0;k<5;k++){u32 f=norm(c[k]); if(triv(f)) continue; if(f==sortedF) continue;
      bool in=false; for(u32 w:wires) if(w==f){in=true;break;} if(in) continue;
      if(!(f>last || usesLast)) continue;
      // if f>last but not uses last fine; if f<last and usesLast: need f not derivable without last: approximate: skip check (dups allowed)
      if(seen.count(f)) continue; seen.insert(f);
      S.push_back(f); wires.push_back(f); dfs(wires,W); wires.pop_back(); S.pop_back();
    }}
}
int main(int argc,char**argv){ n=atoi(argv[1]); K=atoi(argv[2]); NB=1<<n; FULL=(NB==32)?0xffffffffu:((1u<<NB)-1);
  for(int i=0;i<n;i++){u32 m=0; for(int x=0;x<NB;x++) if((x>>i)&1) m|=1u<<x; var.push_back(m);}
  int pm=atoi(argv[3]);
  sortedF=0; for(int x=0;x<NB;x++){bool ok=true; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(((x>>i)&1)&&!((x>>j)&1)) ok=false;
     for(int i=0;i+1<n;i++) if(!((pm>>i)&1) && (((x>>i)&1)!=((x>>(i+1))&1))) ok=false; if(ok) sortedF|=1u<<x;}
  sortedF=norm(sortedF);
  NB2=1<<(n-1); FULL2=(1u<<NB2)-1; for(int i=0;i<n-1;i++){u32 m=0; for(int x=0;x<NB2;x++) if((x>>i)&1) m|=1u<<x; var2.push_back(m);}
  // moves
  if(pm&1){vector<int> m(NB2); for(int y=0;y<NB2;y++) m[y]=y<<1; moves.push_back(m); mname.push_back("x0=0");}
  if((pm>>(n-2))&1){vector<int> m(NB2); for(int y=0;y<NB2;y++) m[y]=y|(1<<(n-1)); moves.push_back(m);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){vector<int> m(NB2); for(int y=0;y<NB2;y++){ // remove var j, set equal to var i
     int lo=y&((1<<j)-1); int hi=y>>j; int x=lo|(hi<<(j+1)); if((y>>i)&1) x|=1<<j; m[y]=x;} moves.push_back(m);}
  vector<u32> wires=var; dfs(wires,0);
  printf("n=%d K=%d sets(with dups)=%lld bad=%lld\n",n,K,cnt,bad);
}
