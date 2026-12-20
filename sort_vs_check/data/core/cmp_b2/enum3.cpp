// enumerate all optimal normalized B2 circuits for LE_w (w=2) with S gates
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t T;
int n, S; int NT; T FULL; T target;
vector<T> wires; // normalized (bit0==0)
struct G{int u,v,type;}; // type 0..3 AND variants, 4 xor
vector<G> gs;
set<vector<array<int,3>>> sols;
T apply(T a,T b,int ty){
  T r;
  switch(ty){case 0:r=a&b;break;case 1:r=a&~b;break;case 2:r=~a&b;break;case 3:r=~a&~b;break;default:r=a^b;}
  r&=FULL; if(r&1) r=(~r)&FULL; return r;
}
bool usedall(){
  // every gate except last used by some later gate
  int m=gs.size(); vector<int> used(n+m,0);
  for(auto&g:gs){used[g.u]=1;used[g.v]=1;}
  for(int k=0;k<m-1;k++) if(!used[n+k]) return false;
  return true;
}
void rec(int k){
  int m=wires.size();
  if(k==S-1){
    for(int u=0;u<m;u++)for(int v=u+1;v<m;v++)for(int ty=0;ty<5;ty++){
      T r=apply(wires[u],wires[v],ty);
      if(r==target){ gs.push_back({u,v,ty}); if(usedall()){
          // canonical: sorted gates by (function) with input functions
          vector<T> fn(wires); fn.push_back(r);
          vector<array<int,3>> c; // store as functions
          for(int i=0;i<(int)gs.size();i++){c.push_back({(int)fn[gs[i].u]*65536*0+0,0,0});}
          // canonical via function triples
          vector<array<int,3>> cc;
          for(int i=0;i<(int)gs.size();i++){ int a=fn[gs[i].u],b=fn[gs[i].v]; int ty=gs[i].type; if(a>b){swap(a,b); if(ty==1)ty=2; else if(ty==2)ty=1;} cc.push_back({(int)fn[n+i]*8+ty, a,b});}
          sort(cc.begin(),cc.end()); sols.insert(cc);
        } gs.pop_back(); }
    }
    return;
  }
  for(int u=0;u<m;u++)for(int v=u+1;v<m;v++)for(int ty=0;ty<5;ty++){
    T r=apply(wires[u],wires[v],ty);
    if(r==0||r==target) continue;
    bool dup=false; for(T x:wires) if(x==r){dup=true;break;}
    if(dup) continue;
    // canonical ordering: gate k must be > previous gate in (v) unless it uses previous gate
    
    wires.push_back(r); gs.push_back({u,v,ty});
    rec(k+1);
    gs.pop_back(); wires.pop_back();
  }
}
int main(int argc,char**argv){
  int w=atoi(argv[1]); S=atoi(argv[2]); n=2*w; NT=1<<n; FULL=(NT==32)?0xFFFFFFFFu:((1u<<NT)-1);
  // truth table: index x bits: a0..a{w-1}(MSB first), b0.. ; index = sum x_i<<... use bit i of index = variable i
  for(int i=0;i<n;i++){T t=0; for(int x=0;x<NT;x++) if((x>>i)&1) t|=1u<<x; wires.push_back(t);}
  target=0; for(int x=0;x<NT;x++){ int a=0,b=0; for(int i=0;i<w;i++){a=a*2+((x>>i)&1); b=b*2+((x>>(w+i))&1);} if(a<=b) target|=1u<<x;}
  if(target&1) target=(~target)&FULL;
  rec(0);
  printf("%zu circuits\n",sols.size());
  for(auto&c:sols){ for(auto&g:c) printf("%d:%d(%d,%d) ",g[0]/8,g[0]%8,g[1],g[2]); printf("\n"); }
}
