// Exhaustive exact verifier for the finite conjectures in OEIS A338421,
// A338422 and A338423 (Lars Blomberg), n=3,...,642.
// g++ -std=c++17 -O3 SquareRays.cpp -o SquareRays && ./SquareRays > counts.csv
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Int = int64_t;
struct Ray { int origin, angle, stop; }; // stop=-1 means unbounded
struct Group { int representative, multiplicity, next; };

static void check(bool ok) {
    if (!ok) throw runtime_error("verification failed");
}
int mod(int k, int l) { k %= l; return k < 0 ? k+l : k; }
int sign_sin(int k, int l) {
    k = mod(k,l);
    if (k==0 || k==l/2) return 0;
    return k<l/2 ? 1 : -1;
}
// sign of sin(b-B)-sin(b-A), using twice the angle resolution.
int numerator(int A,int B,int b,int l) {
    return sign_sin(A-B,2*l)*sign_sin(2*b-A-B+l/2,2*l);
}
bool interior(Ray x, Ray y, int d, int l) {
    if (numerator(x.origin,y.origin,y.angle,l)!=d) return false;
    return x.stop<0 || numerator(x.stop,y.origin,y.angle,l)==-d;
}
bool prime(int p) {
    for (int k=2;k<=p/k;k++) if (p%k==0) return false;
    return p>1;
}
int power(Int z,int e,int p) {
    Int r=1;
    while(e) { if(e&1) r=r*z%p; z=z*z%p; e/=2; }
    return int(r);
}
// Möbius function, used only on divisors of l.
int mu(int m) {
    int r=1;
    for(int k=2;k<=m;k++) if(m%k==0) {
        r=-r; m/=k; if(m%k==0) return 0;
    }
    return r;
}
struct Exact {
    int l, p;
    vector<int> s, inv, ram;
    explicit Exact(int l): l(l), s(l), inv(l), ram(l) {
        // Finite-field image of a primitive l-th root. Distinct images
        // prove distinct positions. Equal images trigger an exact test.
        for(p=1;;) {
            p+=l; check(p<1000000);
            if (p>10000 && prime(p)) break;
        }
        vector<int> z(l+1);
        z[0]=1;
        for (int k=2;;k++) {
            check(k<p);
            int w=power(k,(p-1)/l,p), j=1;
            for(;j<=l;j++) {
                z[j]=int(Int(z[j-1])*w%p);
                if (z[j]==1) break;
            }
            if (j==l) break;
        }
        for(int j=0;j<l;j++) {
            s[j]=mod(z[j]-z[l-j],p);
            check((s[j]==0)==(j==0 || j==l/2));
            if (s[j]) inv[j]=power(s[j],p-2,p);
        }
        // Ramanujan sum c_l(k) = sum_{d | gcd(l,k)} d mu(l/d).
        for(int d=1;d<=l;d++) if(l%d==0) {
            int v=d*mu(l/d);
            for(int j=0;j<l;j+=d) ram[j]+=v;
        }
    }
    int image(Ray x,Ray y) const {
        int a=y.angle;
        int v=s[mod(a-y.origin,l)]-s[mod(a-x.origin,l)];
        return int(Int(v+p)*inv[mod(a-x.angle,l)]%p);
    }
    bool equal(Ray x,Ray y,Ray z) const {
        // Cross-multiplied equality in the cyclotomic field.
        // S(k)=Z^k-Z^(-k). Expand four products S(u)S(v).
        int e[16], c[16], m=0;
        auto add=[&](int u,int v,int b) {
            for(int i:{-1,1}) for(int j:{-1,1}) {
                e[m]=mod(i*u+j*v,l); c[m++]=b*i*j;
            }
        };
        add(y.angle-y.origin,z.angle-x.angle, 1);
        add(y.angle-x.origin,z.angle-x.angle,-1);
        add(z.angle-z.origin,y.angle-x.angle,-1);
        add(z.angle-x.origin,y.angle-x.angle, 1);
        // Sum of absolute squares over all primitive roots, exactly.
        Int trace=0;
        for(int i=0;i<m;i++) for(int j=0;j<m;j++)
            trace+=c[i]*c[j]*ram[mod(e[i]-e[j],l)];
        check(trace>=0);
        return trace==0;
    }
};

using Counts=array<int,3>; // regions, vertices, edges
Counts count_all(int n) {
    int l=lcm(8,n);
    Exact ex(l);
    vector<Ray> rays;
    for(int A=0;A<l;A+=l/4) for(int k=0;k<n;k++) {
        int a=(A+k*(l/n))%l, stop=-1;
        for(int B=0;B<l;B+=l/4) if(B!=A) {
            // B-A, as a vector, points at angle (A+B)/2 +/- pi/2.
            int direction=mod((A+B)/2+(B>A? l/4 : -l/4),l);
            if (a==direction) stop=B;
        }
        if (stop<0 || A<stop) rays.push_back({A,a,stop});
        else check(n%2==0);
    }
    int V12=48,E=int(rays.size());
    // Close the picture with one outer polygon vertex per unbounded ray.
    for(Ray x:rays) if(x.stop<0) { V12+=12; E++; }
    vector<int> head(ex.p,-1), used;
    vector<Group> groups;
    for(Ray x:rays) {
        for(int j=0;j<int(rays.size());j++) {
            Ray y=rays[j];
            if(x.origin==y.origin) continue;
            int d=sign_sin(y.angle-x.angle,l);
            if(!d || !interior(x,y,d,l) || !interior(y,x,-d,l)) continue;
            int h=ex.image(x,y), i=head[h];
            while(i>=0 && !ex.equal(x,y,rays[groups[i].representative]))
                i=groups[i].next;
            if (i>=0) groups[i].multiplicity++;
            else {
                if(head[h]<0) used.push_back(h);
                groups.push_back({j,2,head[h]});
                head[h]=int(groups.size())-1;
            }
        }
        for(auto g:groups) {
            check(g.multiplicity>=2 && g.multiplicity<=4);
            V12+=12/g.multiplicity; E++;
        }
        for(int h:used) head[h]=-1;
        groups.clear(); used.clear();
    }
    check(V12%12==0);
    int V=V12/12;
    return {E-V+1,V,E};
}
// Coefficients of twice each conjectural count, taken from the OEIS tables.
Counts expected(int n) {
    int q=3*n*n;
    auto half=[](int f,int v,int e)->Counts {
        check(f%2==0 && v%2==0 && e%2==0);
        return {f/2,v/2,e/2};
    };
    if(n%4==2) return half(q-4*n+4,q-6*n+18,2*(q-5*n+10));
    switch(n%8) {
        case 1:return half(q+7*n-8,q+6*n+7,2*q+13*n-3);
        case 3:return half(q+7*n-6,q+6*n+3,2*q+13*n-5);
        case 4:return half(q-8*n+16,q-10*n+34,2*(q-9*n+24));
        case 5:return half(q+7*n+4,q+6*n+23,2*q+13*n+25);
        case 7:return half(q+7*n-10,q+6*n+3,2*q+13*n-9);
    }
    int f=q-31*n,v=q-39*n,e=q-35*n;
    switch(n%48) {
        case 0:return half(f-32,v-110,2*(e-72));
        case 8:case 40:return half(f+128,v+194,2*(e+160));
        case 16:case 32:return half(f+144,v+226,2*(e+184));
        case 24:return half(f+80,v+114,2*(e+96));
    }
    throw runtime_error("missing residue");
}
int main(int argc,char**argv) {
    int limit=argc>1 ? atoi(argv[1]) : 642;
    check(3<=limit && limit<=10000);
    cout<<"n,A338421,A338422,A338423\n";
    for(int n=3;n<=limit;n++) {
        auto c=count_all(n);
        cout<<n<<','<<c[0]<<','<<c[1]<<','<<c[2]<<'\n';
        if(c!=expected(n)) {
            cerr<<"Mismatch at n="<<n<<"\n";return 1;
        }
    }
    cerr<<"Verified every n from 3 through "<<limit<<".\n";
}
