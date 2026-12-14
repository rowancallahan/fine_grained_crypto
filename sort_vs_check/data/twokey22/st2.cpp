#include <bits/stdc++.h>
using namespace std;
typedef uint16_t u16;
u16 norm(u16 f){return (f&1)?(u16)~f:f;}
int rest(u16 f,int t,int c){int out=0;for(int m=0;m<8;m++){int idx=0,j=0;for(int i=0;i<4;i++){int bit;if(i==t)bit=c;else{bit=(m>>j)&1;j++;}idx|=bit<<i;}if((f>>idx)&1)out|=1<<m;}return out;}
bool triv8(int f){if(f==0||f==255)return true;int v[3]={0xAA,0xCC,0xF0};for(int x:v)if(f==x||f==(255^x))return true;return false;}
int n8(int f){return (f&1)?255^f:f;}
u16 T1,T2; // min1,max1
u16 W[16];int nw; long long nodes=0,sols=0;
set<int> RS[2];
vector<pair<int,int>> added;
bool live(u16 f,int c){int r=rest(f,0,c); return !triv8(r) && !RS[c].count(n8(r));}
void dfs(int left,int unc1,int unc2){
  nodes++;
  if(!unc1&&!unc2){sols++;return;}
  if(unc1+unc2>left)return;
  if(left==0)return;
  set<u16> cand;
  for(int i=0;i<nw;i++)for(int j=i+1;j<nw;j++){u16 a=W[i],b=W[j];
    u16 r[5]={(u16)(a&b),(u16)(a&~b),(u16)(~a&b),(u16)(~a&~b),(u16)(a^b)};
    for(int k=0;k<5;k++){u16 f=norm(r[k]);if(f==0)continue;
      bool dup=false;for(int m=0;m<nw;m++)if(W[m]==f)dup=true;if(dup)continue;
      if(!live(f,0)||!live(f,1))continue;
      if(unc1+unc2==left && !((unc1&&f==T1)||(unc2&&f==T2)))continue;
      cand.insert(f);}}
  for(u16 f:cand){
    int r0=n8(rest(f,0,0)),r1=n8(rest(f,0,1));
    RS[0].insert(r0);RS[1].insert(r1);W[nw++]=f;
    dfs(left-1,unc1&&f!=T1,unc2&&f!=T2);
    nw--;RS[0].erase(r0);RS[1].erase(r1);
  }
}
int main(){
  u16 var[4]={0,0,0,0};for(int m=0;m<16;m++)for(int i=0;i<4;i++)if((m>>i)&1)var[i]|=1<<m;
  u16 t[4]={0,0,0,0};
  for(int m=0;m<16;m++){int A0=m&1,A1=(m>>1)&1,B0=(m>>2)&1,B1=(m>>3)&1;int a=2*A0+A1,b=2*B0+B1;int mn=min(a,b),mx=max(a,b);
    if(mn>>1)t[0]|=1<<m;if(mx>>1)t[1]|=1<<m;if(mn&1)t[2]|=1<<m;if(mx&1)t[3]|=1<<m;}
  T1=norm(t[2]);T2=norm(t[3]);
  // wires: a1 b0 b1 and G over all 16-bit g? iterate over all g candidates (nontrivial, any)
  // candidate g shapes
  u16 a0=var[0],a1=var[1],b0=var[2],b1=var[3];
  vector<u16> vs={a1,b1,(u16)(a0&b0),(u16)(a0|b0),(u16)(a1&b1),(u16)(a1&~b1),(u16)(~a1&b1),(u16)(a1|b1),(u16)(a1^b1)};
  set<u16> gs;
  auto ops5=[&](u16 a,u16 b){u16 r[5]={(u16)(a&b),(u16)(a&~b),(u16)(~a&b),(u16)(~a&~b),(u16)(a^b)};return vector<u16>(r,r+5);};
  for(u16 tt:{a0,b0}){for(u16 v:vs){for(u16 f:ops5(tt,v)){f=norm(f);if(f)gs.insert(f);}}}
  for(u16 f:ops5(a0,b0)){f=norm(f);if(f)gs.insert(f);}
  long long totalnodes=0;int ng=0;
  for(u16 G:gs){
    nodes=0;sols=0;
    RS[0].clear();RS[1].clear();
    // initial wires atoms a1(var1) b0(var2) b1(var3) and G
    nw=0;W[nw++]=var[1];W[nw++]=var[2];W[nw++]=var[3];W[nw++]=G;
    // G is not live-counted
    // G itself may equal target
    int u1=(G!=T1),u2=(G!=T2);
    dfs(4,u1,u2);
    totalnodes+=nodes; ng++; if(sols) printf("sol for G=%04x\n",G);
  }
  printf("G count %d total nodes %lld\n",ng,totalnodes);
}
