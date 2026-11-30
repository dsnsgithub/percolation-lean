/* Critical polynomial P_B(p) = P(2D wrap) - P(no wrap) for site percolation on an
   m x n torus basis of the square lattice (tri=0) or triangular lattice (tri=1: extra
   (1,1) diagonal).  Counts configurations by number of open sites.
   Usage: critpoly m n tri   -> prints, for each j open sites, (#2D, #0D). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int M,N,T,S; static int par[64], ox[64], oy[64];
static int find(int x,int*dx,int*dy){int sx=0,sy=0;while(par[x]!=x){sx+=ox[x];sy+=oy[x];x=par[x];}*dx=sx;*dy=sy;return x;}
int main(int argc,char**argv){M=atoi(argv[1]);N=atoi(argv[2]);T=atoi(argv[3]);S=M*N;
  long long c2[65]={0},c0[65]={0};
  int nd=T?3:2; int ddx[3]={1,0,1}, ddy[3]={0,1,1};
  int wx[64],wy[64],rk[64];
  for(unsigned long long cfg=0;cfg<(1ULL<<S);cfg++){
    for(int i=0;i<S;i++){par[i]=i;ox[i]=oy[i]=0;rk[i]=0;wx[i]=wy[i]=0;}
    for(int i=0;i<S;i++) if(cfg>>i&1){int x=i%M,y=i/M;
      for(int d=0;d<nd;d++){int X=(x+ddx[d])%M,Y=(y+ddy[d])%N;int j=Y*M+X; if(!(cfg>>j&1))continue;
        int ax,ay,bx,by;int ra=find(i,&ax,&ay),rb=find(j,&bx,&by);
        if(ra==rb){int w1=ax+ddx[d]-bx,w2=ay+ddy[d]-by; if(w1||w2){
            if(rk[ra]==0){rk[ra]=1;wx[ra]=w1;wy[ra]=w2;}
            else if(rk[ra]==1 && (long long)wx[ra]*w2-(long long)wy[ra]*w1!=0) rk[ra]=2;}}
        else{ par[rb]=ra; ox[rb]=ax+ddx[d]-bx; oy[rb]=ay+ddy[d]-by;
          /* merge winding info of rb into ra (translation invariant) */
          if(rk[rb]==2) rk[ra]=2;
          else if(rk[rb]==1){ if(rk[ra]==0){rk[ra]=1;wx[ra]=wx[rb];wy[ra]=wy[rb];}
            else if(rk[ra]==1 && (long long)wx[ra]*wy[rb]-(long long)wy[ra]*wx[rb]!=0) rk[ra]=2;}
        }}}
    int any=0,two=0; for(int i=0;i<S;i++) if((cfg>>i&1)&&par[i]==i){ if(rk[i])any=1; if(rk[i]==2)two=1;}
    int k=__builtin_popcountll(cfg); if(two)c2[k]++; if(!any)c0[k]++;
  }
  for(int k=0;k<=S;k++) printf("%d %lld %lld\n",k,c2[k],c0[k]);
}
