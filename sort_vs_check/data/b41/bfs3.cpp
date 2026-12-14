#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32; typedef vector<u32> S; // sorted gate tables (excluding vars)
static inline u32 nrm(u32 t){return (t&1)?(t^65535):t;}
u32 T[4]; u32 V[4]={43690,52428,61680,65280};
int perm[24][4]; u32 pm[24][16]; // bit perm map for assignments
u32 applyp(int p,u32 t){u32 r=0;for(int a=0;a<16;a++)if(t>>a&1)r|=1u<<pm[p][a];return r;}
static void outs(const vector<u32>&a,vector<u32>&o){o.clear();for(size_t k=1;k<a.size();k++)for(size_t j=0;j<a.size()&&j<k;j++){u32 u=a[j],v=a[k];u32 r[5]={u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v};for(int q=0;q<5;q++){u32 x=nrm(r[q]);if(x)o.push_back(x);}}}
// dist of target set to cap 3: 1 if one step, 2 if two steps, else 3
static int dist(const vector<u32>&a,const vector<u32>&tl){
  vector<u32> o;outs(a,o);for(u32 x:o)for(u32 t:tl)if(x==t)return 1;
  sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
  vector<u32> b=a,o2;
  for(u32 x:o){b.push_back(x);outs(b,o2);for(u32 y:o2)for(u32 t:tl)if(y==t)return 2;b.pop_back();}
  return 3;}
int main(int argc,char**argv){
  int L=atoi(argv[1]); int sym=atoi(argv[2]);
  for(int t=1;t<=4;t++){u32 f=0;for(int a=0;a<16;a++)if(__builtin_popcount(a)>=t)f|=1u<<a;T[t-1]=nrm(f);}
  int p[4]={0,1,2,3},np=0; do{ for(int a=0;a<16;a++){int b=0;for(int i=0;i<4;i++)if(a>>i&1)b|=1<<p[i];pm[np][a]=b;} np++;}while(next_permutation(p,p+4));
  set<S> cur; cur.insert(S());
  for(int d=0;d<L;d++){
    set<S> nxt; int rem=L-d-1;
    for(auto&s:cur){
      vector<u32> all(V,V+4); all.insert(all.end(),s.begin(),s.end());
      int have=0;for(int t=0;t<4;t++)if(binary_search(s.begin(),s.end(),T[t]))have++;
      for(size_t k=1;k<all.size();k++)for(size_t j=0;j<k;j++){
        u32 u=all[j],v=all[k]; u32 r[5]={u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v};
        for(int o=0;o<5;o++){u32 x=nrm(r[o]); if(x==0)continue;
          if(find(all.begin(),all.end(),x)!=all.end())continue;
          bool tx=false;for(int t=0;t<4;t++)if(T[t]==x)tx=true;
          int miss=4-have-(tx?1:0); if(miss>rem)continue;
          if(miss>0){vector<u32> a2=all;a2.push_back(x);vector<u32> tl;for(int t=0;t<4;t++)if(T[t]!=x&&!binary_search(s.begin(),s.end(),T[t]))tl.push_back(T[t]);
            int dd=dist(a2,tl); if(dd+miss-1>rem)continue;}
          S n=s;n.push_back(x);sort(n.begin(),n.end());
          if(sym){S best=n;for(int q=1;q<24;q++){S m;for(u32 y:n)m.push_back(nrm(applyp(q,y)));sort(m.begin(),m.end());if(m<best)best=m;}n=best;}
          nxt.insert(n);}
      }
    }
    cur.swap(nxt);
    printf("depth %d states %zu\n",d+1,cur.size());fflush(stdout);
  }
  int cnt=0;for(auto&s:cur){bool ok=true;for(int t=0;t<4;t++)if(!binary_search(s.begin(),s.end(),T[t]))ok=false;if(ok)cnt++;}
  printf("L=%d solutions(sets)=%d\n",L,cnt);
}
