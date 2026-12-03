#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define L 796
#define NW 793
int w[L]; unsigned char used[4096]; int best=0;
long long nodes=0, limit;
int cnt[5];
int popc(int m){return __builtin_popcount(m);}
unsigned rng=12345;
unsigned rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
int MODE;
int options(int a,int b,int c,int i){ // number of next moves from state (a,b,c) at window index i
  int base=(1<<a)|(1<<b)|(1<<c), n=0;
  for(int x=0;x<12;x++){int m=base|(1<<x); if(used[m]) continue; if(i==NW-1 && popc(m)!=1) continue; if(i!=NW-1&&popc(m)==1&&cnt[1]==1) continue; n++;}
  return n;
}
int dfs(int pos){
  int i=pos-3;
  if(i==NW) return 1;
  if(++nodes>limit) return -1;
  if(i>best){best=i; }
  int base=(1<<w[pos-3])|(1<<w[pos-2])|(1<<w[pos-1]);
  int cand[12],sc[12],nc=0;
  for(int x=0;x<12;x++){
    int m=base|(1<<x);
    if(used[m]) continue;
    if(i==NW-1 && popc(m)!=1) continue;
    if(i!=NW-1 && popc(m)==1 && cnt[1]==1) continue;
    used[m]=1; cnt[popc(m)]--;
    int o = (i+1<NW)? options(w[pos-2],w[pos-1],x,i+1) : 1;
    used[m]=0; cnt[popc(m)]++;
    if(o==0 && i+1<NW) continue;
    int s;
    if(MODE==0) s=rnd()%1000;
    else if(MODE==1) s=o*1000+rnd()%1000;
    else s=(popc(m))*100000 + o*1000+rnd()%1000; // prefer small supports first then warnsdorff
    cand[nc]=x; sc[nc]=s; nc++;
  }
  for(int a=0;a<nc;a++)for(int b=a+1;b<nc;b++) if(sc[b]<sc[a]){int t=sc[a];sc[a]=sc[b];sc[b]=t;t=cand[a];cand[a]=cand[b];cand[b]=t;}
  for(int k=0;k<nc;k++){
    int x=cand[k]; int m=base|(1<<x);
    w[pos]=x; used[m]=1; cnt[popc(m)]--;
    int r=dfs(pos+1);
    if(r) return r;
    used[m]=0; cnt[popc(m)]++;
  }
  return 0;
}
int main(int argc,char**argv){
  limit=atoll(argv[1]); int tries=atoi(argv[2]); rng=atoi(argv[3]); MODE=atoi(argv[4]);
  for(int t=0;t<tries;t++){
    memset(used,0,sizeof used); cnt[1]=12;cnt[2]=66;cnt[3]=220;cnt[4]=495;
    w[0]=w[1]=w[2]=w[3]=0; used[1]=1; cnt[1]--; nodes=0; best=0;
    int r=dfs(4);
    printf("try %d r=%d best=%d nodes=%lld\n",t,r,best,nodes); fflush(stdout);
    if(r==1){ for(int i=0;i<L;i++) printf("%d,",w[i]); printf("\n"); return 0; }
  }
}
