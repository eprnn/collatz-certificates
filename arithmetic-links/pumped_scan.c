/* Pumped links in plain T: N = M*2^(i+l) + U  ~>  N' = M*2^(i+v+l) + U under the shortcut map T.
   args: lmax imax mbits vmax norm imin_print
   norm=1: only odd heads M and tails with top bit set (each link counted once, i = exact length of the zero block). */
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  if(argc<7){fprintf(stderr,"usage\n");return 2;}
  int lmax=atoi(argv[1]), imax=atoi(argv[2]); long mbits=atol(argv[3]); int vmax=atoi(argv[4]), norm=atoi(argv[5]), ipr=atoi(argv[6]);
  long counts[128]={0}; long starts=0, capped=0;
  for(int l=1;l<=lmax;l++) for(long U=1;U<(1L<<l);U++){
    if(norm && U<(1L<<(l-1))) continue;
    for(int i=1;i<=imax;i++){
      long cnt=0, st=0, cp=0;
      #pragma omp parallel for schedule(dynamic,2048) reduction(+:cnt,st,cp)
      for(long M=1;M<(1L<<mbits);M++){
        if(norm && !(M&1)) continue;
        st++;
        u128 N=((u128)M<<(i+l))+(u128)U, x=N, low=(((u128)1)<<(i+l+1))-1; int K=0;
        while(x!=1){
          if(K>=5000 || (x>>120)){cp++;break;}
          x=(x&1)?(3*x+1)>>1:x>>1; K++;
          if(x>N && (x&low)==(u128)U){
            u128 q=(x-(u128)U)>>(i+l);
            if(q%(u128)M==0){ u128 r=q/(u128)M; if(r>1 && (r&(r-1))==0){ int v=0; while(r>1){r>>=1;v++;}
              if(v<=vmax){ cnt++; if(i>=ipr){
                #pragma omp critical
                printf("LINK i=%d l=%d U=%ld M=%ld v=%d K=%d\n",i,l,U,M,v,K); } } } }
          }
        }
      }
      counts[i]+=cnt; starts+=st; capped+=cp;
    }
  }
  printf("STARTS %ld CAPPED %ld\nCOUNTS", starts, capped);
  for(int i=1;i<=imax;i++) printf(" %d:%ld",i,counts[i]);
  printf("\n"); return 0;
}
