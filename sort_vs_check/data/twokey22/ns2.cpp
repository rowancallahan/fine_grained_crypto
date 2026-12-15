#include <bits/stdc++.h>
using namespace std;
typedef uint16_t u16;
u16 norm(u16 f){return (f&1)?(u16)~f:f;}
int TV; // restricted variable index (0 = a0, 2 = b0)
int rest(u16 f,int t,int c){int out=0;for(int m=0;m<8;m++){int idx=0,j=0;for(int i=0;i<4;i++){int bit;if(i==t)bit=c;else{bit=(m>>j)&1;j++;}idx|=bit<<i;}if((f>>idx)&1)out|=1<<m;}return out;}
bool triv8(int f){if(f==0||f==255)return true;int v[3]={0xAA,0xCC,0xF0};for(int x:v)if(f==x||f==(255^x))return true;return false;}
int n8(int f){return (f&1)?255^f:f;}
u16 tg[4];
u16 W[16];int nw; long long nodes[8],sols=0; u16 var[4];
vector<int> RS[2];
set<int> AL[2];
bool sym(u16 f){ // symmetric under swap a0<->b0 (bit0<->bit2)
  for(int m=0;m<16;m++){int a0=m&1,a1=(m>>1)&1,b0=(m>>2)&1,b1=(m>>3)&1;int m2=b0|(a1<<1)|(a0<<2)|(b1<<3);if(((f>>m)&1)!=((f>>m2)&1))return false;}return true;}
bool inRS(int c,int r){return find(RS[c].begin(),RS[c].end(),r)!=RS[c].end();}
bool hitT(u16 t,u16 f){return t==f;}
void dfs(int left,int gused,int unc){ // unc bitmask of uncovered targets
  nodes[left]++;
  if(!unc && gused && left==0){sols++;return;}
  if(left==0)return;
  int nunc=__builtin_popcount(unc);
  if(nunc>left)return;
  if(!gused && left<1)return;
  set<u16> cand;
  for(int i=0;i<nw;i++)for(int j=i+1;j<nw;j++){u16 a=W[i],b=W[j];
    u16 r[5]={(u16)(a&b),(u16)(a&~b),(u16)(~a&b),(u16)(~a&~b),(u16)(a^b)};
    for(int k=0;k<5;k++){u16 f=norm(r[k]);if(f==0)continue;
      bool dup=false;for(int m=0;m<nw;m++)if(W[m]==f)dup=true;if(dup)continue;
      cand.insert(f);}}
  if(left==4&&nodes[4]<3)fprintf(stderr,"left4 cand %zu nunc %d gused %d\n",cand.size(),nunc,gused);
  for(u16 f:cand){
    int tb=0;for(int i=0;i<4;i++)if(f==tg[i])tb|=1<<i;
    if(nunc==left && !(tb&unc))continue;
    int r0=n8(rest(f,TV,0)),r1=n8(rest(f,TV,1));
    bool okc=AL[0].count(r0)&&AL[1].count(r1);
    bool live=okc&&!triv8(rest(f,TV,0))&&!triv8(rest(f,TV,1))&&!inRS(0,r0)&&!inRS(1,r1);
    if(live){
      RS[0].push_back(r0);RS[1].push_back(r1);W[nw++]=f;
      dfs(left-1,gused,unc&~tb);
      nw--;RS[0].pop_back();RS[1].pop_back();
    }
    if(!gused && !sym(f)){ // special gate
      W[nw++]=f; dfs(left-1,1,unc&~tb); nw--;
    }
  }
}
int main(int argc,char**argv){
  TV=atoi(argv[1]);
  for(int c=0;c<2;c++){ for(int i=3+c*0;i<argc;i++){} }
  {int c=0; for(int i=2;i<argc;i++){ if(string(argv[i])=="|"){c=1;continue;} AL[c].insert(atoi(argv[i])); }}
  for(int i=0;i<4;i++)var[i]=0;for(int m=0;m<16;m++)for(int i=0;i<4;i++)if((m>>i)&1)var[i]|=1<<m;
  u16 t[4]={0,0,0,0};
  for(int m=0;m<16;m++){int A0=m&1,A1=(m>>1)&1,B0=(m>>2)&1,B1=(m>>3)&1;int a=2*A0+A1,b=2*B0+B1;int mn=min(a,b),mx=max(a,b);
    if(mn>>1)t[0]|=1<<m;if(mx>>1)t[1]|=1<<m;if(mn&1)t[2]|=1<<m;if(mx&1)t[3]|=1<<m;}
  for(int i=0;i<4;i++)tg[i]=norm(t[i]);
  u16 A=norm((u16)(var[0]&var[2])),O=norm((u16)(var[0]|var[2]));
  nw=0;for(int i=0;i<4;i++)W[nw++]=var[i];W[nw++]=A;W[nw++]=O;
  int unc=0;for(int i=0;i<4;i++)if(tg[i]!=A&&tg[i]!=O)unc|=1<<i;
  dfs(5,0,unc);
  printf("TV=%d sols %lld\n",TV,sols);for(int i=0;i<=5;i++)printf("left %d: %lld\n",i,nodes[i]);
}
