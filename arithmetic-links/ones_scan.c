/* Links of the all-ones family in plain T (shortcut map): N = H*2^c - 1  ~>  H*2^c' - 1 with c' > c.
   This is the family the chain z_k = [[2^k R]](p) needs for carriers N x (well-quasi-order): string X t^c R with val(X)+1 = H.
   args: cmax mbits cpr   (H odd, 1 <= H < 2^mbits; prints every link with c >= cpr) */
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 2;}
  int cmax=atoi(argv[1]); long mbits=atol(argv[2]); int cpr=atoi(argv[3]);
  long counts[128]={0}; long starts=0, capped=0;
  for(int c=1;c<=cmax;c++){
    long cnt=0, st=0, cp=0;
    #pragma omp parallel for schedule(dynamic,2048) reduction(+:cnt,st,cp)
    for(long H=1;H<(1L<<mbits);H+=2){
      u128 N=((u128)H<<c)-1, x=N; int K=0; st++;
      if(N==1) continue;
      while(x!=1){
        if(K>=5000 || (x>>120)){cp++;break;}
        x=(x&1)?(3*x+1)>>1:x>>1; K++;
        if(x>N){ u128 y=x+1; if(y%(u128)H==0){ u128 q=y/(u128)H; if((q&(q-1))==0){ int c2=0; while(q>1){q>>=1;c2++;}
          cnt++; if(c>=cpr){
            #pragma omp critical
            printf("LINK c=%d H=%ld c2=%d K=%d\n",c,H,c2,K); } } } }
      }
    }
    counts[c]+=cnt; starts+=st; capped+=cp;
  }
  printf("STARTS %ld CAPPED %ld\nCOUNTS", starts, capped);
  for(int c=1;c<=cmax;c++) printf(" %d:%ld",c,counts[c]);
  printf("\n"); return 0;
}
