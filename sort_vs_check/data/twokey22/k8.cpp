#include <bits/stdc++.h>
using namespace std;
typedef uint16_t u16;
u16 norm_(u16 f){return (f&1)?(u16)~f:f;}
int TV;
int rest(u16 f,int t,int c){int out=0;for(int m=0;m<8;m++){int idx=0,j=0;for(int i=0;i<4;i++){int bit;if(i==t)bit=c;else{bit=(m>>j)&1;j++;}idx|=bit<<i;}if((f>>idx)&1)out|=1<<m;}return out;}
bool triv8(int f){if(f==0||f==255)return true;int v[3]={0xAA,0xCC,0xF0};for(int x:v)if(f==x||f==(255^x))return true;return false;}
int n8(int f){return (f&1)?255^f:f;}
u16 tg[4];u16 W[16];int nw;long long nodes[10],sols=0;u16 var[4];
vector<int> RS[2]; set<int> AL[2]; int D[2]={0,0},E[2]={0,0}; int DB,EB;
bool inRS(int c,int r){return find(RS[c].begin(),RS[c].end(),r)!=RS[c].end();}
void dfs(int left,int unc){
  nodes[left]++;
  if(!unc&&left==0){sols++;return;}
  if(left==0)return;
  int nunc=__builtin_popcount(unc);
  if(nunc>left)return;
  set<u16> cand;
  for(int i=0;i<nw;i++)for(int j=i;j<nw;j++){u16 a=W[i],b=W[j];
    u16 r[5]={(u16)(a&b),(u16)(a&~b),(u16)(~a&b),(u16)(~a&~b),(u16)(a^b)};
    for(int k=0;k<5;k++){u16 f=norm_(r[k]);if(f==0)continue;
      bool dup=false;for(int m=0;m<nw;m++)if(W[m]==f)dup=true;if(dup)continue;cand.insert(f);}}
  for(u16 f:cand){
    int tb=0;for(int i=0;i<4;i++)if(f==tg[i])tb|=1<<i;
    if(nunc==left&&!(tb&unc))continue;
    int t[2],r[2],bad[2],ex[2],push[2];
    bool ok=true;
    for(int c=0;c<2;c++){t[c]=triv8(rest(f,TV,c));r[c]=n8(rest(f,TV,c));
      bad[c]=t[c]||inRS(c,r[c]);
      ex[c]=(!t[c])&&!AL[c].count(r[c]);
      if(D[c]+bad[c]>DB||E[c]+ex[c]>EB)ok=false;}
    if(!ok)continue;
    for(int c=0;c<2;c++){push[c]=!bad[c]; if(push[c])RS[c].push_back(r[c]); D[c]+=bad[c];E[c]+=ex[c];}
    W[nw++]=f;dfs(left-1,unc&~tb);nw--;
    for(int c=0;c<2;c++){D[c]-=bad[c];E[c]-=ex[c];if(push[c])RS[c].pop_back();}
  }
}
int main(int argc,char**argv){
  TV=atoi(argv[1]);int K=atoi(argv[2]);DB=atoi(argv[3]);EB=atoi(argv[4]);
  {int c=0;for(int i=5;i<argc;i++){if(string(argv[i])=="|"){c=1;continue;}AL[c].insert(atoi(argv[i]));}}
  for(int m=0;m<16;m++)for(int i=0;i<4;i++)if((m>>i)&1)var[i]|=1<<m;
  u16 t[4]={0,0,0,0};
  for(int m=0;m<16;m++){int A0=m&1,A1=(m>>1)&1,B0=(m>>2)&1,B1=(m>>3)&1;int a=2*A0+A1,b=2*B0+B1;int mn=min(a,b),mx=max(a,b);
    if(mn>>1)t[0]|=1<<m;if(mx>>1)t[1]|=1<<m;if(mn&1)t[2]|=1<<m;if(mx&1)t[3]|=1<<m;}
  for(int i=0;i<4;i++)tg[i]=norm_(t[i]);
  u16 A=norm_((u16)(var[0]&var[2])),O=norm_((u16)(var[0]|var[2]));
  nw=0;for(int i=0;i<4;i++)W[nw++]=var[i];W[nw++]=A;W[nw++]=O;
  int unc=0;for(int i=0;i<4;i++)if(tg[i]!=A&&tg[i]!=O)unc|=1<<i;
  dfs(K-2,unc);
  printf("TV=%d K=%d DB=%d EB=%d sols %lld\n",TV,K,DB,EB,sols);for(int i=0;i<=K-2;i++)printf("left %d: %lld\n",i,nodes[i]);
}
