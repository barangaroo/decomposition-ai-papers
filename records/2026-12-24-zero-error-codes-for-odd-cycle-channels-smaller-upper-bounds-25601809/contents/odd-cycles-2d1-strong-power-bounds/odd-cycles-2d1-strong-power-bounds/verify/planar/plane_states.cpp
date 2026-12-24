#include <vector>
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <random>

// Use 16 bytes for a planar profile. Byte zero records the number of sites.
// Bytes 1..12 are unordered pair counts in lexicographic folded distance order.
using Hist=unsigned char __attribute__((vector_size(16)));
std::vector<int> masks,successors[76];
int transform[76][18],row_type[76],value[76],cell[9],pair_id[5][5];
Hist pair_hist[5][76][76],self_hist[76];
unsigned long long written=0,leaves=0;
int sample=1;
int rotate(int x,int k){return ((x<<k)|(x>>(9-k)))&511;}
int dist(int i,int j){int delta=abs(i-j);return std::min(delta,9-delta);}
void extend(int k,int stab,Hist hist){
    if(k==9){
        ++leaves;
        for(int start=0;start<9;start++)for(int sign:{1,8}){
            if(!start&&sign==1)continue;
            for(int i=0;i<9;i++){
                const int a=row_type[cell[(start+sign*i)%9]],b=row_type[cell[i]];
                if(a>b)return;
                if(a<b)break;
            }
        }
        if(sample==1||written%13==0)fwrite(&hist,sizeof(hist),1,stdout);
        ++written;return;
    }
    for(int v:successors[cell[k-1]]){
        if(row_type[v]>row_type[cell[0]])continue;
        if(k==8 && !std::binary_search(successors[cell[0]].begin(),successors[cell[0]].end(),v))continue;
        int sub=0; bool ok=true;
        for(int s=0;s<18;s++)if(stab>>s&1){
            if(transform[v][s]<v){ok=false;break;}
            if(transform[v][s]==v)sub|=1<<s;
        }
        if(!ok)continue;
        Hist next=hist+self_hist[v];
        for(int i=0;i<k;i++)next+=pair_hist[dist(k,i)][cell[i]][v];
        cell[k]=v;extend(k+1,sub,next);
    }
}
int main(int argc,char**argv){
    if(argc==2)sample=atoi(argv[1]);
    int ix=0;
    for(int a=0;a<5;a++)for(int b=a;b<5;b++)if(b>=2)pair_id[a][b]=pair_id[b][a]=++ix;
    int lookup[512]{};
    for(int m=0;m<512;m++)if(!(rotate(m,1)&m)){lookup[m]=masks.size();masks.push_back(m);}
    for(int v=0;v<76;v++){
        int a=masks[v],r=0;
        for(int i=0;i<9;i++)if(a>>i&1)r|=1<<((9-i)%9);
        for(int s=0;s<9;s++){transform[v][s]=lookup[rotate(a,s)];transform[v][s+9]=lookup[rotate(r,s)];}
        row_type[v]=*std::min_element(transform[v],transform[v]+18)+100*__builtin_popcount(a);
        self_hist[v][0]=__builtin_popcount(a);
        for(int i=0;i<9;i++)if(a>>i&1)for(int j=0;j<i;j++)if(a>>j&1)
            self_hist[v][pair_id[0][dist(i,j)]]++;
        for(int u=0;u<76;u++){
            const int b=masks[u];
            if(!(b&(a|rotate(a,1)|rotate(a,8))))successors[v].push_back(u);
            for(int i=0;i<9;i++)if(a>>i&1)for(int j=0;j<9;j++)if(b>>j&1)
                for(int delta=1;delta<=4;delta++)pair_hist[delta][v][u][pair_id[delta][dist(i,j)]]++;
        }
    }
    for(int v=0;v<76;v++){
        if(*std::min_element(transform[v],transform[v]+18)!=v)continue;
        int stab=0;for(int s=0;s<18;s++)if(transform[v][s]==v)stab|=1<<s;
        cell[0]=v;extend(1,stab,self_hist[v]);
        fprintf(stderr,"first %d leaves %llu emitted reps %llu\n",v,leaves,written);
    }
}
