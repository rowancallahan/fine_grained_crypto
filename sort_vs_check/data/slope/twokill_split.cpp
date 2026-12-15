// usage: ./twokill_split L D [cap=7]  -> frontier_L{L}_D{D}.txt (+ .meta)
#include "twokill_common.h"
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: L D [cap]\n");return 2;}
  int L=atoi(argv[1]),D=atoi(argv[2]),cap=argc>3?atoi(argv[3]):7;
  if(D<1||D>L){fprintf(stderr,"bad D\n");return 2;}
  init();
  vector<K> cur; {K e; memset(e.a,0,sizeof e.a); cur.push_back(e);}
  double t0=omp_get_wtime();
  for(int d=0;d<D;d++){cur=expand(cur,d,L,cap); fprintf(stderr,"depth %d states %zu t=%.1f\n",d+1,cur.size(),omp_get_wtime()-t0);}
  sort(cur.begin(),cur.end(),klt);
  char fn[256]; snprintf(fn,sizeof fn,"frontier_L%d_D%d.txt",L,D);
  FILE*f=fopen(fn,"w"); if(!f){perror("open");return 1;}
  u64 cs=0;
  for(auto&k:cur){int n=0;while(n<MX&&k.a[n])n++; if(n!=D){fprintf(stderr,"bad size\n");return 1;}
    for(int i=0;i<n;i++)fprintf(f,i?" %u":"%u",k.a[i]); fprintf(f,"\n"); cs+=khash(k);}
  if(fclose(f)){perror("close");return 1;}
  snprintf(fn,sizeof fn,"frontier_L%d_D%d.meta",L,D);
  f=fopen(fn,"w"); fprintf(f,"L=%d D=%d cap=%d count=%zu checksum=%016llx\n",L,D,cap,cur.size(),(unsigned long long)cs); fclose(f);
  printf("FRONTIER L=%d D=%d cap=%d count=%zu checksum=%016llx time=%.1fs\n",L,D,cap,cur.size(),(unsigned long long)cs,omp_get_wtime()-t0);
}
