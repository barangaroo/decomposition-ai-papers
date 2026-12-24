// Plane-triple reconstruction in the scaled gaps. Work in a 2^-28 grid
// directly in the four horizontal coordinates and the fourth-axis height.
#include "../lib/ridges.cpp"

extern "C" int central_b(int part,int count,const int64_t *rows,int64_t *data) {
    if(part<0 || part>1)return -1;
    std::vector<Point> points;
    int n=clip(count,rows,points);
    if(n<=0)return n;
    struct Image{L lo[5],hi[5];};
    std::vector<Image> images(n);
    for(int i=0;i<n;i++){
        auto &p=points[i];
        I top=3*p.p[0]+2*p.p[1]+p.p[2];
        for(int k=0;k<5;k++){
            I z=64*(k==4?4*p.p[3]:top);
            if(k<3)top-=4*p.p[k];
            L a=down(z,p.d), b=-down(-z,p.d);
            if(a<-(3LL<<27) || b>(3LL<<27) || b<a || b>a+1)return -8;
            images[i].lo[k]=a; images[i].hi[k]=b;
        }
    }
    L worst=-1;
    int left=0,right=0;
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        L d2=0;
        for(int k=0;k<5;k++){
            int h=(k==4 || k<part)?k:(3+part-k);
            L diff=std::max(images[j].hi[k]-images[i].lo[h],images[i].hi[h]-images[j].lo[k]);
            d2+=diff*diff;
        }
        if(d2>worst){worst=d2;left=i;right=j;}
    }
    data[0]=worst;
    for(int k=0;k<4;k++){
        data[1+k]=down(64*points[left].p[k],points[left].d);
        data[5+k]=down(64*points[right].p[k],points[right].d);
    }
    return n;
}
