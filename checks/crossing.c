/* Independent-spine book closure with k=2. This is a numerical experiment.
   Compile with cc -std=c11 -O3 checks/crossing.c -lm -o crossing
   Usage: crossing N replicates seed target
   N is the ordinary vertex count. Use target 0 for full closure or a positive
   x for the first time 2m >= x N^(3/2). Output probabilities use total n=N+2.
   Choose exponential labels independently. For any fixed trial probability p
   a missing edge with d common neighbours is eligible iff its label is at most
   -log(1-p) * choose(d+2,2). This coupling is distributionally correct at each
   fixed p. It is not the coupling obtained from one uniform per labelled trial.
   Process the available edges in a queue. Whenever the queue empties increase
   the common hazard to the smallest next activation. */
#ifdef LEAN_C
extern void *calloc(unsigned long long, unsigned long long);
extern void exit(int);
extern double sqrt(double),log(double),exp(double),atof(const char *);
extern int printf(const char *,...),atoi(const char *),fflush(void *);
typedef unsigned long long uint64_t;
#else
#include <stdint.h>
#include <math.h>
#include <stdlib.h>
#include <stdio.h>
#endif

static uint64_t state;
static double uniform(void) {
    uint64_t z=(state += 0x9e3779b97f4a7c15ULL);
    z=(z ^ (z>>30)) * 0xbf58476d1ce4e5b9ULL;
    z=(z ^ (z>>27)) * 0x94d049bb133111ebULL;
    return ((double)((z^(z>>31))>>12)+0.5)*0x1p-52;
}

typedef struct { double mark; int count,pos; } Pair;
static Pair *a;
static int n,*adj,*deg,*heap,*queue,top,head,tail;
static double hazard,ceiling_value,*inv;
static void *arr(int len,int size) {
    void *r=calloc(len,size);
    if(!r) exit(2);
    return r;
}
static inline int id(int u,int v) {
    return u<v ? v*(v-1)/2+u : u*(u-1)/2+v;
}
static inline double key(int e) { return a[e].mark*inv[a[e].count]; }
static inline void place(int i,int e) { heap[i]=e; a[e].pos=i; }
static void up(int i,int e,double y) {
    while(i>1 && key(heap[i/2])>y) {
        place(i,heap[i/2]);i/=2;
    }
    place(i,e);
}
static void remove_item(int i) {
    int e=heap[top--];
    if(i>top) return;
    double y=key(e);
    if(i>1 && y<key(heap[i/2])) { up(i,e,y); return; }
    while(2*i<=top) {
        int j=2*i;
        if(j<top && key(heap[j+1])<key(heap[j])) ++j;
        if(key(heap[j])>=y) break;
        place(i,heap[j]); i=j;
    }
    place(i,e);
}
static inline void relax(int e) {
    Pair *b=&a[e];
    if(b->pos<0) return;
    double y=b->mark*inv[++b->count];
    if(y<=hazard) {
        if(b->pos) remove_item(b->pos);
        b->pos=-1;
        queue[tail++]=e;
    } else if(y<=ceiling_value) {
        int i=b->pos;
        if(!i) i=++top;
        up(i,e,y);
    }
}
#ifndef QUEUE_ONLY
/* After a macroscopic queue forms, recompute codegrees by bit intersections.
   This is still an exact exposure of the same label array. A level can only
   increase after a whole scan produces no new edge. */
static uint64_t *bits;
static int words;
static inline void join_bits(int u,int v) {
    bits[words*u+(v>>6)]|=(uint64_t)1<<(v&63);
    bits[words*v+(u>>6)]|=(uint64_t)1<<(u&63);
}
static int popcount64(uint64_t z) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_popcountll(z);
#else
    int k=0;
    while(z) { z&=z-1; ++k; }
    return k;
#endif
}
static void finish(int pairs,int *peak) {
    for(int i=0;i<n*words;++i) bits[i]=0;
    for(int e=0,v=1;v<n;++v)
        for(int u=0;u<v;++u,++e) if(a[e].pos<0) join_bits(u,v);
    head=tail;
    while(head<pairs) {
        double best=1e100;
        int start=head,chosen=-1,left=0,right=0;
        for(int e=0,v=1;v<n;++v) {
            uint64_t *x=bits+v*words;
            for(int u=0;u<v;++u,++e) {
                if(a[e].pos<0) continue;
                uint64_t *y=bits+u*words;
                int d=0;
                for(int i=0;i<words;++i) d+=popcount64(x[i]&y[i]);
                double h=a[e].mark*inv[d];
                if(h<=hazard) { join_bits(u,v); a[e].pos=-1; ++head; }
                else if(h<best) { best=h; chosen=e; left=u; right=v; }
            }
        }
        if(start==head) {
            if(chosen<0) exit(4);
            *peak=head; hazard=best;
            join_bits(left,right); a[chosen].pos=-1; ++head;
        }
    }
}
#endif
static double draw(int pairs,int target,int *bottleneck) {
    head=tail=top=0;
    hazard=0;
    ceiling_value=0.5/sqrt((double)n);
    for(int i=0;i<n;++i) deg[i]=0;
    for(int e=0;e<pairs;++e) {
        a[e].count=0;
        a[e].pos=0;
        double z=a[e].mark=-log(uniform());
        if(z<=ceiling_value) up(++top,e,z);
    }
    while(tail<target) {
        if(head==tail) {
            if(top==0) {
                /* Exact fallback if all remaining keys exceed the heap horizon. */
                ceiling_value=1e100;
                for(int e=0;e<pairs;++e) if(a[e].pos==0) up(++top,e,key(e));
                if(!top) exit(3);
            }
            int e=heap[1];
            hazard=key(e); *bottleneck=head;
            remove_item(1); a[e].pos=-1; queue[tail++]=e;
        }
#ifndef QUEUE_ONLY
        if(target==pairs && n>=128 && tail>0.72*n*sqrt(n) && tail-head>0.12*n*sqrt(n)) {
            finish(pairs,bottleneck);
            break;
        }
#endif
        int e=queue[head++];
        int v=(int)((1+sqrt(1+8.0*e))*0.5);
        int u=e-v*(v-1)/2;
        for(int i=0;i<deg[u];++i) relax(id(v,adj[u*n+i]));
        for(int i=0;i<deg[v];++i) relax(id(u,adj[v*n+i]));
        adj[u*n+deg[u]++]=v; adj[v*n+deg[v]++]=u;
    }
    return 1-exp(-hazard);
}

int main(int argc,char **argv) {
    if(argc!=5) return 1;
    n=atoi(argv[1]); int reps=atoi(argv[2]);
    state=(uint64_t)atoi(argv[3]); double x=atof(argv[4]);
    if(n<2 || n>32000 || x<0 || reps<1) return 1;
    int m=n*(n-1)/2;
    double s=sqrt(n), level=x*n*s/2;
    int target=(x>0 && level<m)? (int)level+((int)level<level):m;
#ifndef QUEUE_ONLY
    words=(n+63)/64; bits=arr(n*words,sizeof(uint64_t));
#endif
    a=arr(m,sizeof(Pair)); adj=arr(n*n,sizeof(int)); deg=arr(n,sizeof(int));
    heap=arr(m+1,sizeof(int)); queue=arr(m,sizeof(int)); inv=arr(n,sizeof(double));
    for(int i=0;i<n;++i) inv[i]=2.0/((i+1.0)*(i+2.0));
    printf("N,target,rep,p,peak_x,processed\n");
    for(int j=0;j<reps;++j) {
        int peak=0;
        double p=draw(m,target,&peak);
        printf("%d,%d,%d,%.16g,%.12g,%d\n",n,target,j,p,2*peak/(n*s),head);
        if(j%20==0) fflush(0);
    }
    return 0;
}
