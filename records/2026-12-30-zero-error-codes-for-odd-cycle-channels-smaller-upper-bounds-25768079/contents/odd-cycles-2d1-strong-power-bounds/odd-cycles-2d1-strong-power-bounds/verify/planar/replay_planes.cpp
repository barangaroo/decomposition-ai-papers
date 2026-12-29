// Check one or more integer plane inequalities without generating a profile file.
// Input consists of one 13-integer functional per line, ending at EOF.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <vector>
using LL=long long;
using Form=std::array<LL,13>;
using Charges=std::array<LL,2>;
std::array<int,9> sizes,rows;
std::vector<int> valid[5],compatible[512][5];
Charges unary[512],binary[5][512][512],min_nonempty;
int pair_id[5][5],num_forms;
LL hit,leaves,total;
int distance(int a,int b){return std::min(std::abs(a-b),9-std::abs(a-b));}
int shift(int m){return (m*2)%511;}
void choose_rows(int k,Charges score){
    if(k==9){
        ++hit;
        for(int l=0;l<num_forms;l++){
            min_nonempty[l]=std::min(min_nonempty[l],score[l]);
            if(score[l]<0){std::cerr<<"negative local certificate\n";std::exit(1);}
        }return;
    }
    for(int b:compatible[rows[k-1]][sizes[k]]){
        if(k==8&&(rows[0]&(b|shift(b)|(b*256)%511)))continue;
        Charges charge=unary[b];
        for(int i=0;i<k;i++){
            const auto &d=binary[distance(k,i)][b][rows[i]];
            charge[0]+=d[0];charge[1]+=d[1];
        }
        rows[k]=b;choose_rows(k+1,{score[0]+charge[0],score[1]+charge[1]});
    }
}
void choose_sizes(int k){
    if(k==9){
        if(sizes[8]+sizes[0]>4)return;
        if(!sizes[0])return;
        std::set<std::array<int,9>> orbit;
        for(int s=0;s<9;s++)for(int sign:{1,8}){
            std::array<int,9> other{};
            for(int i=0;i<9;i++)other[i]=sizes[(s+sign*i)%9];
            if(other>sizes)return;
            orbit.insert(other);
        }
        hit=0;
        for(int m:valid[sizes[0]])if(m&1){
            rows[0]=m;choose_rows(1,unary[m]);
        }
        LL weighted=hit*9*orbit.size();
        if(weighted%sizes[0])std::abort();
        total+=weighted/sizes[0];leaves+=hit;
    }else{
        for(int a=0;a<=4;a++){
            if(k && (a>sizes[0] || sizes[k-1]+a>4))continue;
            sizes[k]=a;choose_sizes(k+1);
        }
    }
}
int main(){
    std::vector<Form> forms;
    Form x{};
    while(std::cin>>x[0]){
        for(int i=1;i<13;i++)if(!(std::cin>>x[i]))return 2;
        forms.push_back(x);
    }
    num_forms=forms.size();
    if(num_forms<1||num_forms>2)return 2;
    for(auto &f:forms)for(LL a:f)if(a < -1000000000000000LL || a>1000000000000000LL)return 2;
    min_nonempty.fill(std::numeric_limits<LL>::max());
    int cnt=0;for(int i=0;i<5;i++)for(int j=i;j<5;j++)if(j>=2)pair_id[i][j]=pair_id[j][i]=++cnt;
    for(int m=0;m<511;m++)if(!(m&shift(m)))valid[__builtin_popcount(m)].push_back(m);
    for(int a=0;a<511;a++)if(!(a&shift(a))){
        for(int k=0;k<=4;k++)for(int b:valid[k])if(!(b&(a|shift(a)|(a*256)%511)))compatible[a][k].push_back(b);
        for(int l=0;l<num_forms;l++){
            const auto &f=forms[l];
            unary[a][l]=__builtin_popcount(a)*f[0];
            for(int i=0;i<9;i++)if(a>>i&1)for(int j=0;j<i;j++)if(a>>j&1)
                unary[a][l]+=f[pair_id[0][distance(i,j)]];
            for(int s=1;s<=4;s++)for(int k=0;k<=4;k++)for(int b:valid[k])
                for(int i=0;i<9;i++)if(a>>i&1)for(int j=0;j<9;j++)if(b>>j&1 && (distance(i,j)>=2 || s>=2))
                    binary[s][a][b][l]+=f[pair_id[s][distance(i,j)]];
        }
    }
    choose_sizes(0);
    // Independent count: trace(T^9), with T the 76 by 76 row-compatibility matrix of the
    // independent subsets of C_9 (rows a, b compatible when b avoids a and its two rotations).
    // Closed walks of length 9 are the labelled independent sets of C_9 x C_9, including the empty set.
    std::vector<int> rowsets;
    for(int m=0;m<511;m++)if(!(m&shift(m)))rowsets.push_back(m);
    const int R=rowsets.size();
    if(R!=76)return 1;
    std::vector<unsigned long long> T(R*R),P(R*R),Q(R*R);
    for(int i=0;i<R;i++)for(int j=0;j<R;j++){
        int a=rowsets[i],b=rowsets[j];
        T[i*R+j]=!(b&(a|shift(a)|(a*256)%511));
        P[i*R+j]=(i==j);
    }
    for(int step=0;step<9;step++){
        for(int i=0;i<R;i++)for(int j=0;j<R;j++){
            unsigned __int128 acc=0;
            for(int l=0;l<R;l++)acc+=(unsigned __int128)P[i*R+l]*T[l*R+j];
            if(acc>>63){std::cerr<<"overflow\n";return 1;}
            Q[i*R+j]=(unsigned long long)acc;
        }
        P.swap(Q);
    }
    unsigned long long trace=0;for(int i=0;i<R;i++)trace+=P[i*R+i];
    std::cout<<"trace of the ninth power of the row-compatibility matrix "<<trace<<"\n";
    if((unsigned long long)(total+1)!=trace){std::cerr<<"census does not match trace\n";return 1;}
    std::cout<<"labeled independent sets "<<total+1<<", checked representatives "<<leaves<<"\n";
    for(int l=0;l<num_forms;l++)std::cout<<"minimum nonempty exact slack "<<min_nonempty[l]<<"\n";
}
