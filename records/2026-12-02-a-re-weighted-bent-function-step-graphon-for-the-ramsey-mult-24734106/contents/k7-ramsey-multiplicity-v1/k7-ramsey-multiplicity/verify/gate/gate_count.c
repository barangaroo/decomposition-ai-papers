/*
 * gate_count.c -- clean-room exact counter for the monochromatic K_7
 * homomorphism density of a Cayley step graphon on F_2^n (written by the
 * gate referee without reading any earlier verifier).
 *
 * Model.  N = 2^n equal blocks indexed by V = F_2^n.  The colour weight
 * between blocks x,y is w(x^y)/D with integer 0 <= w <= D (w(0) is the
 * weight inside a block).  For one colour,
 *
 *   hom(K_7) = sum_{x in V^7} prod_{i<j} w(x_i ^ x_j)/D .
 *
 * Group sequences by their support T (|T| = m) and multiplicity
 * a : T -> Z_{>=1}, sum a = 7.  There are 7!/prod a(v)! sequences per
 * (T,a), and the weight is prod_{uv in T} (w(u^v)/D)^{a(u)a(v)} times
 * prod_v (w(0)/D)^{C(a(v),2)}.  By translation invariance
 *   sum over all T  =  (N/m) * sum over T containing 0.
 * So we enumerate cliques {0} u S (S a set of nonzero vertices, sorted)
 * of the support graph, for every composition a, and record the exponent
 * vector over the fractional weight classes (weight D contributes 1).
 *
 * Output (stdout): one line per (m, exponent vector) with the integer
 * sum of multinomial coefficients 7!/prod a!.  The rational assembly is
 * done in gate_assemble.py with Python integers / Fractions.
 *
 * Input file: "n D" then 2^n integers w(z), z = 0..2^n-1.
 * usage: gate_count <file> <colour: red|blue> <threads>
 *   red uses w = A, blue uses w = D - A.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

#define MAXN 1024
#define WORDS 16
#define MAXK 11

static int n, N, nw;
static long long D;
static long long wt[MAXN];
static int cls[MAXN];          /* -1: weight D (factor 1), -2: weight 0, else class id */
static long long clsval[MAXK];
static int K;
static uint64_t adj[MAXN][WORDS], fadj[MAXN][WORDS];
static uint64_t unitv[MAXN];   /* 1<<(5*cls) or 0 */
static uint64_t loopunit;      /* unit of w(0) if fractional */
static int loopzero;           /* w(0)==0 */
static int loopfull;

/* compositions of 7 into m parts */
static int ncomp[8];
static int comp[8][64][7];
static uint64_t compcoef[8][64];

static uint64_t fact(int k){ uint64_t r=1; for(int i=2;i<=k;i++) r*=i; return r; }

static void gen_comp(void){
    for (int m=1;m<=7;m++){
        ncomp[m]=0;
        /* iterate all tuples a_i>=1 sum 7 */
        int a[7];
        for (int i=0;i<m;i++) a[i]=1;
        /* brute: enumerate via counter in [1..7]^m */
        int tot = 1; for (int i=0;i<m;i++) tot*=7;
        for (int code=0; code<tot; code++){
            int c=code, s=0;
            for (int i=0;i<m;i++){ a[i]=1+c%7; c/=7; s+=a[i]; }
            if (s!=7) continue;
            int id=ncomp[m]++;
            uint64_t den=1;
            for (int i=0;i<m;i++){ comp[m][id][i]=a[i]; den*=fact(a[i]); }
            compcoef[m][id]=fact(7)/den;
        }
    }
}

/* ---- per-thread hash: key = (m<<58) | exponent-vector ---- */
typedef struct { uint64_t *k; uint64_t *v; uint64_t cap, used; } hmap;
static void hinit(hmap *h, uint64_t cap){ h->cap=cap; h->used=0; h->k=calloc(cap,8); h->v=calloc(cap,8); }
static inline void hadd(hmap *h, uint64_t key, uint64_t val){
    uint64_t kk = key+1;  /* 0 marks empty */
    uint64_t i = (kk*0x9E3779B97F4A7C15ULL) & (h->cap-1);
    for(;;){
        if (h->k[i]==kk){ h->v[i]+=val; return; }
        if (h->k[i]==0){ h->k[i]=kk; h->v[i]=val; h->used++;
            if (h->used*10 > h->cap*7){ fprintf(stderr,"hash full\n"); exit(2);} return; }
        i=(i+1)&(h->cap-1);
    }
}

typedef struct { hmap h; int tid; } targ;
static int nthreads;
static volatile int next_v1 = 1;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static inline uint64_t edge_unit(int u, int v){ return unitv[u^v]; }

/* process node: clique c[0..m-1] (c[0]=0), m<=6 general compositions */
static void node_general(hmap *h, const int *c, int m){
    for (int t=0;t<ncomp[m];t++){
        const int *a = comp[m][t];
        if (loopzero){ int bad=0; for(int i=0;i<m;i++) if(a[i]>=2) bad=1; if(bad) continue; }
        uint64_t key=0;
        for (int i=0;i<m;i++){
            if (!loopfull && !loopzero) key += (uint64_t)(a[i]*(a[i]-1)/2) * loopunit;
            for (int j=i+1;j<m;j++) key += (uint64_t)(a[i]*a[j]) * edge_unit(c[i],c[j]);
        }
        hadd(h, ((uint64_t)m<<58) | key, compcoef[m][t]);
    }
}

static void rec(hmap *h, int *c, int k, uint64_t key7, const uint64_t *cand, const uint64_t *fcand){
    /* c[0..k] is a clique, size m=k+1; key7 = exponent vector for a==1 */
    int m=k+1;
    if (m<7) node_general(h,c,m);
    else return;
    if (m==6){
        /* leaves: add one more vertex v in cand */
        uint64_t cnt_full=0;
        for (int w=0; w<nw; w++){
            uint64_t full = cand[w] & fcand[w];
            uint64_t part = cand[w] & ~fcand[w];
            cnt_full += __builtin_popcountll(full);
            while (part){
                int b=__builtin_ctzll(part); part&=part-1;
                int v=w*64+b;
                uint64_t kk=key7;
                for (int i=0;i<6;i++) kk += unitv[c[i]^v];
                hadd(h, (7ULL<<58)|kk, 5040);  /* 7!/1!^7 */
            }
        }
        if (cnt_full) hadd(h, (7ULL<<58)|key7, 5040*cnt_full);
        return;
    }
    uint64_t nc[WORDS], nf[WORDS];
    for (int w=0; w<nw; w++){
        uint64_t x=cand[w];
        while (x){
            int b=__builtin_ctzll(x); x&=x-1;
            int v=w*64+b;
            /* new candidates: in cand, > v, adjacent to v */
            for (int u=0;u<nw;u++){
                uint64_t mask;
                if (u<w) mask=0; else if (u>w) mask=~0ULL; else mask = (b==63)?0:(~0ULL<<(b+1));
                nc[u]=cand[u]&adj[v][u]&mask;
                nf[u]=fcand[u]&fadj[v][u];
            }
            uint64_t kk=key7;
            for (int i=0;i<=k;i++) kk+=unitv[c[i]^v];
            c[k+1]=v;
            rec(h,c,k+1,kk,nc,nf);
        }
    }
}

static void *worker(void *p){
    targ *ta=(targ*)p;
    int c[8]; c[0]=0;
    if (ta->tid==0) node_general(&ta->h,c,1);
    for(;;){
        int v1;
        pthread_mutex_lock(&mu); v1=next_v1++; pthread_mutex_unlock(&mu);
        if (v1>=N) break;
        if (cls[v1]==-2) continue;          /* 0 not adjacent to v1 */
        uint64_t nc[WORDS], nf[WORDS];
        int w1=v1/64, b1=v1%64;
        for (int u=0;u<nw;u++){
            uint64_t mask;
            if (u<w1) mask=0; else if (u>w1) mask=~0ULL; else mask=(b1==63)?0:(~0ULL<<(b1+1));
            nc[u]=adj[0][u]&adj[v1][u]&mask;
            nf[u]=fadj[0][u]&fadj[v1][u];
        }
        c[1]=v1;
        rec(&ta->h,c,1,unitv[v1],nc,nf);
    }
    return NULL;
}

int main(int argc, char **argv){
    if (argc<4){ fprintf(stderr,"usage\n"); return 1; }
    FILE *f=fopen(argv[1],"r"); if(!f){perror("open");return 1;}
    int blue = strcmp(argv[2],"blue")==0;
    nthreads=atoi(argv[3]);
    if (fscanf(f,"%d %lld",&n,&D)!=2) return 1;
    N=1<<n; nw=(N+63)/64;
    for (int z=0;z<N;z++){ long long a; if(fscanf(f,"%lld",&a)!=1){fprintf(stderr,"short\n");return 1;}
        if (a<0||a>D){fprintf(stderr,"range\n");return 1;}
        wt[z]= blue? D-a : a; }
    fclose(f);
    K=0;
    for (int z=0;z<N;z++){
        if (wt[z]==D) cls[z]=-1; else if (wt[z]==0) cls[z]=-2;
        else { int id=-1; for(int k=0;k<K;k++) if(clsval[k]==wt[z]) id=k;
               if(id<0){ if(K>=MAXK){fprintf(stderr,"too many classes\n");return 1;} id=K; clsval[K++]=wt[z]; }
               cls[z]=id; }
        unitv[z] = (cls[z]>=0) ? (1ULL<<(5*cls[z])) : 0;
    }
    loopzero = (wt[0]==0); loopfull=(wt[0]==D); loopunit=unitv[0];
    memset(adj,0,sizeof adj); memset(fadj,0,sizeof fadj);
    for (int u=0;u<N;u++) for (int v=0;v<N;v++){
        if (u==v) continue;
        if (wt[u^v]>0) adj[u][v/64] |= 1ULL<<(v%64);
        if (wt[u^v]==D) fadj[u][v/64] |= 1ULL<<(v%64);
    }
    gen_comp();
    pthread_t th[64]; targ ta[64];
    for (int t=0;t<nthreads;t++){ ta[t].tid=t; hinit(&ta[t].h, 1ULL<<22); pthread_create(&th[t],NULL,worker,&ta[t]); }
    for (int t=0;t<nthreads;t++) pthread_join(th[t],NULL);
    hmap tot; hinit(&tot,1ULL<<23);
    for (int t=0;t<nthreads;t++) for (uint64_t i=0;i<ta[t].h.cap;i++) if (ta[t].h.k[i]) hadd(&tot, ta[t].h.k[i]-1, ta[t].h.v[i]);
    printf("colour %s n %d D %lld K %d loop %lld\n", blue?"blue":"red", n, D, K, wt[0]);
    printf("classes");
    for (int k=0;k<K;k++) printf(" %lld",clsval[k]);
    printf("\n");
    for (uint64_t i=0;i<tot.cap;i++) if (tot.k[i]){
        uint64_t key=tot.k[i]-1; int m=(int)(key>>58);
        printf("term %d", m);
        for (int k=0;k<K;k++) printf(" %d",(int)((key>>(5*k))&31));
        printf(" %llu\n",(unsigned long long)tot.v[i]);
    }
    return 0;
}
