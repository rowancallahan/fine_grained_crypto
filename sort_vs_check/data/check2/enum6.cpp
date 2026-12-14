// Exhaustive B2 single-output chain search over 6 vars (64-bit tables). usage: enum6 s  -> counts/prints circuits of exactly s gates computing CHECK(3,2).
// Normal form: every wire f(0)=0 (gate = and-type/xor/or of normalized inputs); target = ~check (check(0)=1).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int S; u64 T; u64 W[20]; int pa[20],pb[20],po[20]; int used[20]; long long nodes=0, found=0;
u64 ap(int op,u64 u,u64 v){switch(op){case 0:return u&v;case 1:return u&~v;case 2:return ~u&v;case 3:return u|v;default:return u^v;}}
const char* on[5]={"and","a&~b","~a&b","or","xor"};
void dfs(int g,int D,int lastkey){ // g = number of gates placed; wires 0..5+g-1
  int n=6+g, r=S-g; nodes++;
  if(r==0){ if(W[n-1]==T){found++; printf("FOUND:"); for(int i=0;i<S;i++)printf(" g%d=%s(%d,%d)",6+i,on[po[i]],pa[i],pb[i]); printf("\n"); fflush(stdout);} return;}
  for(int b=1;b<n;b++)for(int a=0;a<b;a++)for(int op=0;op<5;op++){
    int key=(b*32+a)*8+op;
    bool dep=(b==n-1||a==n-1)&&g>0; if(g>0&&!dep&&key<=lastkey)continue;
    u64 f=ap(op,W[a],W[b]); if(f==0||f==~0ULL)continue;
    bool dup=false; for(int i=0;i<n;i++)if(W[i]==f){dup=true;break;} if(dup)continue;
    int Dn=D-(used[a]==0)-(used[b]==0)+1; // dangling after
    if(Dn>r) continue;  // need D_final=1 after r-1 more gates: Dn-(r-1)<=1
    if(r==1&&f!=T)continue;
    W[n]=f;pa[g]=a;pb[g]=b;po[g]=op;used[a]++;used[b]++;used[n]=0;
    dfs(g+1,Dn,key);
    used[a]--;used[b]--;
  }
}
int main(int c,char**v){S=atoi(v[1]);
  u64 chk=0; for(int x=0;x<64;x++){int k[3];for(int i=0;i<3;i++)k[i]=2*((x>>(2*i))&1)+((x>>(2*i+1))&1); if(k[0]<=k[1]&&k[1]<=k[2])chk|=1ULL<<x;}
  T=~chk; assert(!(T&1));
  for(int i=0;i<6;i++){u64 m=0;for(int x=0;x<64;x++)if((x>>i)&1)m|=1ULL<<x;W[i]=m;}
  dfs(0,6,-1); printf("S=%d found=%lld nodes=%lld\n",S,found,nodes);}
