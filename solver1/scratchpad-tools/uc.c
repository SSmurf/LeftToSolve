#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXP 2100
#define MAXN 8
int NP; int sz[MAXP]; int up[MAXP][MAXN], dn[MAXP][MAXN], ord[MAXP][MAXN]; int fpp[MAXP];
// CSP: find monotone k: X->T avoiding forb (forb[x]=-1 none); returns 1 if exists
int gX,gT; const int *gF; int kk[MAXN]; int surjNeed; long long cntSol; int (*cb)(void);
int rec(int t){
  int n=sz[gX];
  if(t==n){ if(surjNeed){int m=0; for(int i=0;i<n;i++) m|=1<<kk[i]; if(m!=(1<<sz[gT])-1) return 0;} return cb?cb():1; }
  int x=ord[gX][t];
  int allow=(1<<sz[gT])-1;
  for(int s=0;s<t;s++){ int y=ord[gX][s];
    if(up[gX][y]>>x&1) allow&=up[gT][kk[y]];   // y<=x  => k(y)<=k(x)
    if(up[gX][x]>>y&1) allow&=dn[gT][kk[y]];   // x<=y  => k(x)<=k(y)
  }
  if(gF && gF[x]>=0) allow&=~(1<<gF[x]);
  while(allow){ int v=__builtin_ctz(allow); allow&=allow-1; kk[x]=v; int r=rec(t+1); if(r) return r; }
  return 0;
}
int exists_avoid(int X,int T,const int*F){ gX=X;gT=T;gF=F;surjNeed=0;cb=0; int save[MAXN]; memcpy(save,kk,sizeof kk); int r=rec(0); memcpy(kk,save,sizeof kk); return r; }
// enumerate surjective monotone maps X->Y, store universal ones
int *ulist[MAXP][MAXP]; int ucount[MAXP][MAXP]; char done[MAXP][MAXP];
int curX,curY; int buf[200000][MAXN]; int nb;
int collect(void){
  // kk is a surjective monotone map; test universality
  int F[MAXN]; memcpy(F,kk,sizeof(int)*sz[curX]);
  int X=gX,T=gT; const int*FF=gF; int sn=surjNeed; int (*c)(void)=cb; int save[MAXN]; memcpy(save,kk,sizeof kk);
  gX=curX; gT=curY; gF=F; surjNeed=0; cb=0;
  int r=rec(0);
  gX=X; gT=T; gF=FF; surjNeed=sn; cb=c; memcpy(kk,save,sizeof kk);
  if(!r){ memcpy(buf[nb],F,sizeof(int)*MAXN); nb++; }
  return 0; // continue enumeration
}
void compute(int X,int Y){
  if(done[X][Y]) return; done[X][Y]=1;
  nb=0; curX=X; curY=Y; gX=X; gT=Y; gF=0; surjNeed=1; cb=collect; rec(0);
  ucount[X][Y]=nb; ulist[X][Y]=malloc(sizeof(int)*MAXN*(nb+1)); memcpy(ulist[X][Y],buf,sizeof(int)*MAXN*nb);
}
int main(int argc,char**argv){
  int maxX=atoi(argv[1]), maxY=atoi(argv[2]), maxZ=atoi(argv[3]);
  FILE*f=fopen("posets.txt","r"); NP=0;
  while(fscanf(f,"%d",&sz[NP])==1){ for(int i=0;i<sz[NP];i++) fscanf(f,"%d",&up[NP][i]); NP++; }
  for(int p=0;p<NP;p++){ int n=sz[p];
    for(int i=0;i<n;i++){dn[p][i]=0; for(int j=0;j<n;j++) if(up[p][j]>>i&1) dn[p][i]|=1<<j;}
    // linear extension: repeatedly pick minimal
    int used=0; for(int t=0;t<n;t++){ for(int i=0;i<n;i++) if(!(used>>i&1) && !((dn[p][i]&~used)&~(1<<i))){ ord[p][t]=i; used|=1<<i; break; } }
    int F[MAXN]; for(int i=0;i<n;i++) F[i]=i;
    fpp[p]=!exists_avoid(p,p,F);
  }
  int nf=0; for(int p=0;p<NP;p++) if(fpp[p]) nf++;
  fprintf(stderr,"posets %d fpp %d\n",NP,nf);
  long long found=0, tested=0;
  for(int X=0;X<NP;X++){ if(sz[X]>maxX) continue;
    for(int Y=0;Y<NP;Y++){ if(!fpp[Y]||sz[Y]<2||sz[Y]>maxY||sz[Y]>sz[X]) continue;
      compute(X,Y); if(!ucount[X][Y]) continue;
      for(int Z=0;Z<NP;Z++){ if(!fpp[Z]||sz[Z]<2||sz[Z]>maxZ||sz[Z]>sz[Y]) continue;
        compute(Y,Z); if(!ucount[Y][Z]) continue;
        for(int a=0;a<ucount[X][Y];a++) for(int b=0;b<ucount[Y][Z];b++){
          int *F=ulist[X][Y]+a*MAXN, *G=ulist[Y][Z]+b*MAXN; int H[MAXN];
          for(int i=0;i<sz[X];i++) H[i]=G[F[i]];
          tested++;
          if(exists_avoid(X,Z,H)){ found++; if(found<=5){
              printf("FOUND X=%d(n%d) Y=%d(n%d) Z=%d(n%d)\n",X,sz[X],Y,sz[Y],Z,sz[Z]);
              printf(" Xup:"); for(int i=0;i<sz[X];i++) printf(" %d",up[X][i]);
              printf("\n Yup:"); for(int i=0;i<sz[Y];i++) printf(" %d",up[Y][i]);
              printf("\n Zup:"); for(int i=0;i<sz[Z];i++) printf(" %d",up[Z][i]);
              printf("\n f:"); for(int i=0;i<sz[X];i++) printf(" %d",F[i]);
              printf("\n g:"); for(int i=0;i<sz[Y];i++) printf(" %d",G[i]);
              gX=X;gT=Z;gF=H;surjNeed=0;cb=0; rec(0);
              printf("\n k:"); for(int i=0;i<sz[X];i++) printf(" %d",kk[i]); printf("\n"); fflush(stdout);} }
        }
      }
    }
    if(X%20==0){fprintf(stderr,"X %d tested %lld found %lld\n",X,tested,found);}
  }
  printf("done tested %lld found %lld\n",tested,found);
}
