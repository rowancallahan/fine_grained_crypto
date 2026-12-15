// usage: ./twokill_chunk L D frontier_file K i [cap=7]
// BFS (deduped within chunk) from frontier states with index%K==i to depth L. Prints COMPLETE only at the very end.
#include "twokill_common.h"
int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage: L D file K i [cap]\n");return 2;}
  int L=atoi(argv[1]),D=atoi(argv[2]),Kc=atoi(argv[4]),ci=atoi(argv[5]),cap=argc>6?atoi(argv[6]):7;
  if(Kc<1||ci<0||ci>=Kc||D<1||D>L){fprintf(stderr,"bad args\n");return 2;}
  init();
  FILE*f=fopen(argv[3],"r"); if(!f){perror("frontier");return 2;}
  vector<K> mine; size_t cnt=0; u64 cs=0; char line[512];
  while(fgets(line,sizeof line,f)){
    K k; memset(k.a,0,sizeof k.a); int n=0; char*p=line,*e;
    while(true){unsigned long v=strtoul(p,&e,10); if(e==p)break; if(n>=MX){fprintf(stderr,"bad line\n");return 2;} k.a[n++]=v; p=e;}
    if(n!=D){fprintf(stderr,"line with %d entries, expected D=%d\n",n,D);return 2;}
    cs+=khash(k); if((long)(cnt%Kc)==ci)mine.push_back(k); cnt++;
  }
  fclose(f);
  char hdr[256]; snprintf(hdr,sizeof hdr,"FRONTIER count=%zu checksum=%016llx cap=%d",cnt,(unsigned long long)cs,cap);
  fprintf(stderr,"%s; mine=%zu\n",hdr,mine.size());
  size_t processed=mine.size();
  double t0=omp_get_wtime();
  vector<K> cur=mine; mine.clear(); mine.shrink_to_fit();
  for(int d=D;d<L;d++){cur=expand(cur,d,L,cap); fprintf(stderr,"depth %d states %zu t=%.1f\n",d+1,cur.size(),omp_get_wtime()-t0);}
  sort(cur.begin(),cur.end(),klt);
  vector<string> fam;
  for(auto&k:cur){
    int n=0; while(n<MX&&k.a[n])n++;
    bool ok=(n==L); for(int t=0;t<4;t++){bool h=false;for(int i=0;i<n;i++)if(k.a[i]==T[t])h=true; if(!h)ok=false;}
    if(!ok){fprintf(stderr,"BAD family\n");return 1;}
    if(twoKill(k.a,n)>cap)continue;
    string s="FAMILY tables:"; for(int i=0;i<n;i++)s+=" "+to_string(k.a[i]); fam.push_back(s);
  }
  char fn[256]; snprintf(fn,sizeof fn,"chunk_L%d_%d_of_%d.out",L,ci,Kc);
  FILE*o=fopen(fn,"w"); if(!o){perror("out");return 1;}
  char done[256]; snprintf(done,sizeof done,"CHUNK %d/%d L=%d D=%d states=%zu found=%zu COMPLETE",ci,Kc,L,D,processed,fam.size());
  fprintf(o,"%s\n",hdr); for(auto&s:fam)fprintf(o,"%s\n",s.c_str()); fprintf(o,"%s\n",done);
  if(fclose(o)){perror("close");return 1;}
  printf("%s\n",hdr); for(auto&s:fam)printf("%s\n",s.c_str()); printf("%s\n",done); fprintf(stderr,"time=%.1fs\n",omp_get_wtime()-t0);
}
