/* overlap_pt: parallel tempering version of overlap_v4 (R copies at fixed temperatures that trade places).
 * Usage: overlap_pt n T seed seconds R Tlow Thigh sweeps_per_swap
 * Based on overlap_v4: simulated annealing for Erdos #36 (OEIS A393584), AVX2 version, with an optional mirror-symmetric mode.
 * Find X in {0..L-1}, L = 2n, |X| = n, such that M_k = #{(a,b) in X x Y : a-b = k} <= T for every k != 0.
 * With x the indicator of X and C_k = sum x_i x_{i-k}:  M_k = #{a in X, a >= k} - C_k,  M_-k = #{a in X, a <= L-1-k} - C_k.
 * Flipping bit p changes, for each k > 0 at once, both vectors by +-(x[p+k] + x[p-k]) -+ [k <= p] (or [k <= L-1-p]).
 * Usage: overlap_v4 n T seed seconds sym(0/1) moves_per_run(in millions) T0 T1
 * sym=1: x_i = x_{L-1-i} (needs n even). Every hit is recounted from scratch before it is printed. */
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define B 512
static int n,T,L,K,sym,D=1;
static uint8_t xb[3*B+64], rb[3*B+64], stepb[2*B+64];
#define x (xb+B)          /* x[-B..2B) , zero outside 0..L-1 */
#define r (rb+B)          /* r[j] = x[L-1-j] */
static uint8_t A1[2][B] __attribute__((aligned(32))), A2[2][B] __attribute__((aligned(32)));
static uint8_t tab[16] __attribute__((aligned(16)));
static uint64_t s0,s1;
static inline uint64_t rnd(void){ uint64_t a=s0,b=s1; s0=b; a^=a<<23; s1=a^b^(a>>17)^(b>>26); return s1+b; }
static inline uint32_t below(uint32_t m){ return (uint32_t)(((rnd()>>32)*(uint64_t)m)>>32); }
static inline double urand(void){ return (rnd()>>11)*0x1p-53; }
/* flip bit p; U,V in place */
static inline void flip(int p,uint8_t*U,uint8_t*V){
  const uint8_t *f=x+p, *b=r+(L-1-p), *m1=stepb+B-p, *m2=stepb+B-(L-1-p);   /* step[B+j] = 1 for j<=0, so m1[k] = [k<=p] */
  int on=x[p];
  for(int k=0;k<K;k+=32){
    __m256i d=_mm256_add_epi8(_mm256_loadu_si256((void*)(f+k)),_mm256_loadu_si256((void*)(b+k)));
    __m256i a=_mm256_sub_epi8(d,_mm256_loadu_si256((void*)(m1+k)));
    __m256i u=_mm256_load_si256((void*)(U+k));
    _mm256_store_si256((void*)(U+k), on?_mm256_add_epi8(u,a):_mm256_sub_epi8(u,a));
    if(!sym){ __m256i c=_mm256_sub_epi8(d,_mm256_loadu_si256((void*)(m2+k))); __m256i v=_mm256_load_si256((void*)(V+k));
      _mm256_store_si256((void*)(V+k), on?_mm256_add_epi8(v,c):_mm256_sub_epi8(v,c)); }
  }
  x[p]^=1; r[L-1-p]^=1;
}
static inline int energy(const uint8_t*U){
  __m256i t=_mm256_set1_epi8((char)(T-D)), cap=_mm256_set1_epi8(15), tb=_mm256_broadcastsi128_si256(_mm_load_si128((void*)tab)), z=_mm256_setzero_si256(), s=z;
  for(int k=0;k<K;k+=32){
    __m256i u=_mm256_load_si256((void*)(U+k)); if(k==0) u=_mm256_insert_epi8(u,0,0);   /* k = 0 is not a constraint */
    s=_mm256_add_epi64(s,_mm256_sad_epu8(_mm256_shuffle_epi8(tb,_mm256_min_epu8(_mm256_subs_epu8(u,t),cap)),z)); }
  return _mm256_extract_epi64(s,0)+_mm256_extract_epi64(s,1)+_mm256_extract_epi64(s,2)+_mm256_extract_epi64(s,3);
}
static int excess(const uint8_t*U){ int e=0; for(int k=1;k<L;k++) if(U[k]>T) e+=U[k]-T; return e; }
static void full(uint8_t*U,uint8_t*V){
  memset(U,0,B); memset(V,0,B);
  for(int a=0;a<L;a++) if(x[a]) for(int b=0;b<L;b++) if(!x[b]){ if(a>b) U[a-b]++; else V[b-a]++; }
}

typedef struct { uint8_t xb[3*B+64], rb[3*B+64]; uint8_t A1[2][B] __attribute__((aligned(32))), A2[2][B] __attribute__((aligned(32))); int px[B],py[B],cur,E; } Rep;
#define MAXR 32
static Rep R_[MAXR] __attribute__((aligned(64)));
int main(int c,char**v){
  if(c<9){ fprintf(stderr,"n T seed secs R Tlow Thigh movesPerSwap\n"); return 2; }
  n=atoi(v[1]);T=atoi(v[2]); uint64_t sd=strtoull(v[3],0,10); double secs=atof(v[4]); int R=atoi(v[5]); double tl=atof(v[6]),th=atof(v[7]); int mps=atoi(v[8]);
  L=2*n; K=(L+31)&~31; s0=sd*0x9E3779B97F4A7C15ULL+1; s1=sd*0xBF58476D1CE4E5B9ULL+77; for(int i=0;i<50;i++) rnd();
  if(L+64>B||T>120||R>MAXR||R<2){ fprintf(stderr,"bad size\n"); return 2; }
  for(int j=-B;j<B;j++) stepb[B+j]= j<=0;
  { static const uint8_t t0[16]={0,1,5,11,19,29,41,55,71,89,109,131,155,181,209,239}; memcpy(tab,t0,16); }
  double tp[MAXR]; int at[MAXR]; for(int i=0;i<R;i++){ tp[i]=tl*pow(th/tl,(double)i/(R-1)); at[i]=i; }
  for(int q=0;q<R;q++){ Rep*w=&R_[q]; memset(xb,0,sizeof xb); memset(rb,0,sizeof rb);
    for(int i=0;i<n;i++) x[n/2+i]=1;
    for(int e=0;e<n/3;e++){ int a,b; do a=below(L); while(!x[a]); do b=below(L); while(x[b]); x[a]=0;x[b]=1; }
    int nx=0,ny=0; for(int i=0;i<L;i++){ r[L-1-i]=x[i]; if(x[i]) w->px[nx++]=i; else w->py[ny++]=i; }
    full(w->A1[0],w->A2[0]); w->cur=0; w->E=energy(w->A1[0])+energy(w->A2[0]); memcpy(w->xb,xb,sizeof xb); memcpy(w->rb,rb,sizeof rb); }
  double start=clock(); int best=1<<30; long long tot=0,sw=0,sa=0; static uint8_t bx[B]; int found=0;
  while(!found&&(clock()-start)/CLOCKS_PER_SEC<secs){
    for(int i=0;i<R&&!found;i++){ Rep*w=&R_[at[i]]; double t=tp[i]; memcpy(xb,w->xb,sizeof xb); memcpy(rb,w->rb,sizeof rb);
      double ex_[64]; for(int d=0;d<64;d++) ex_[d]=exp(-d/t);
      for(int it=0;it<mps;it++){ int a=below(n),b=below(n),p=w->px[a],q=w->py[b]; uint8_t*U=w->A1[!w->cur],*V=w->A2[!w->cur];
        memcpy(U,w->A1[w->cur],K); memcpy(V,w->A2[w->cur],K); flip(p,U,V); flip(q,U,V);
        int e2=energy(U)+energy(V), d=e2-w->E;
        if(d<=0||(d<64&&urand()<ex_[d])){ w->cur=!w->cur; w->E=e2; w->px[a]=q; w->py[b]=p;
          if(d<0){ int ex=excess(U)+excess(V); if(ex<best){best=ex; memcpy(bx,x,L);} if(!ex){ found=1; tot+=it; break; } } }
        else { x[p]^=1;x[q]^=1;r[L-1-p]^=1;r[L-1-q]^=1; } }
      if(!found){ tot+=mps; memcpy(w->xb,xb,sizeof xb); memcpy(w->rb,rb,sizeof rb); } }
    for(int i=0;i+1<R;i++){ double d=(1/tp[i]-1/tp[i+1])*(R_[at[i]].E-R_[at[i+1]].E); sw++; if(d>=0||urand()<exp(d)){ int h=at[i];at[i]=at[i+1];at[i+1]=h; sa++; } }
  }
  double w=(clock()-start)/CLOCKS_PER_SEC;
  if(found){ full(R_[0].A1[0],R_[0].A2[0]); int m=0,cn=0; for(int k=1;k<L;k++){ if(R_[0].A1[0][k]>m)m=R_[0].A1[0][k]; if(R_[0].A2[0][k]>m)m=R_[0].A2[0][k]; } for(int i=0;i<L;i++) cn+=x[i];
    if(m>T||cn!=n){ printf("BUG m=%d cn=%d\n",m,cn); return 3; } }
  printf("%s n=%d T=%d %s=%d sym=0 secs=%.1f runs=%d Mmoves/s=%.1f swaps=%.2f X=",found?"FOUND":"NOTFOUND",n,T,found?"max":"best_excess",found?T:best,w,R,tot/w/1e6,(double)sa/sw);
  for(int i=0;i<L;i++) if(found?x[i]:bx[i]) printf("%d,",i+1); printf("\n"); return !found; }
