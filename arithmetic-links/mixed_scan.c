/* Fixed-tail links with MIXED tails in plain T (shortcut map).
   A tail of binary and ternary digits is an affine map y -> P*y + c with P = 2^i 3^j, 0 <= c < P.
   Type Z (zeros pumped): N = P*M*2^a + c        ~>  P*M*2^b + c,  b > a   (string X f^a w)
   Type O (ones pumped):  N = P*H*2^a - d, 1<=d<=P ~> P*H*2^b - d, b > a   (string X t^a w, H = val(X)+1)
   Only P with j >= 1 (pure binary tails are in pumped_scan.c). M, H odd, below 2^mbits.
   args: Pmax mbits amax apr      prints every link with a >= apr */
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage\n");return 2;}
  long Pmax=atol(argv[1]); long mbits=atol(argv[2]); int amax=atoi(argv[3]), apr=atoi(argv[4]);
  long counts[2][128]={{0}}; long starts=0, capped=0;
  for(long P=3;P<=Pmax;P++){
    long q=P; int j=0; while(q%3==0){q/=3;j++;} while(q%2==0) q/=2; if(q!=1||j==0) continue;
    for(int type=0;type<2;type++) for(long e=(type?1:0); e<=(type?P:P-1); e++) for(int a=1;a<=amax;a++){
      long cnt=0, st=0, cp=0;
      #pragma omp parallel for schedule(dynamic,1024) reduction(+:cnt,st,cp)
      for(long M=1;M<(1L<<mbits);M+=2){
        u128 PM=(u128)P*(u128)M; u128 N= type ? (PM<<a)-(u128)e : (PM<<a)+(u128)e; u128 x=N; int K=0; st++;
        if(N<=1) continue;
        while(x!=1){
          if(K>=5000 || (x>>120)){cp++;break;}
          x=(x&1)?(3*x+1)>>1:x>>1; K++;
          if(x>N){ u128 y= type ? x+(u128)e : x-(u128)e; if(y%PM==0){ u128 r=y/PM; if((r&(r-1))==0){ int b=0; while(r>1){r>>=1;b++;}
            if(b>a){ cnt++; if(a>=apr){
              #pragma omp critical
              printf("LINK type=%c P=%ld e=%ld a=%d M=%ld b=%d K=%d\n",type?'O':'Z',P,e,a,M,b,K); } } } } }
        }
      }
      counts[type][a]+=cnt; starts+=st; capped+=cp;
    }
  }
  printf("STARTS %ld CAPPED %ld\n", starts, capped);
  for(int type=0;type<2;type++){ printf("COUNTS %c",type?'O':'Z'); for(int a=1;a<=amax;a++) printf(" %d:%ld",a,counts[type][a]); printf("\n"); }
  return 0;
}
