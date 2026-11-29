#include <algorithm>
#include <cmath>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U = std::uint64_t;
struct Prime {unsigned p, inverse;};

U powmod(U a,U e,U p) {
    U r=1;
    while(e) { if(e%2)r=r*a%p; a=a*a%p; e/=2; }
    return r;
}
unsigned carries(U n,U p) {
    unsigned c=0,total=0;
    while(n) {
        const U digit=n%p;
        c=(digit >= p-digit-c);
        total+=c;
        n/=p;
    }
    return total;
}
unsigned valuation(U n,U p) {
    unsigned e=0; while(n%p==0) { ++e;n/=p; } return e;
}
U isqrt(U n) {
    U v=std::sqrt(static_cast<long double>(n));
    while(v+1<=n/(v+1)) ++v;
    while(v && v>n/v) --v;
    return v;
}
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    const unsigned k=std::stoul(argv[1]), m=k+1;
    const U start=std::stoull(argv[2]), end=std::stoull(argv[3]);
    if(k<5 || k>12 || !start || end<=start) return 2;
    U fact=1; for(unsigned j=1;j<=m;++j)fact*=j;
    if(end-1>std::numeric_limits<U>::max()/fact) return 2;
    const U limit=isqrt(fact*(end-1)-1);
    std::vector<bool> sieve(limit+1,true);
    std::vector<Prime> primes;
    for(U p=2;p<=limit;++p) if(sieve[p]) {
        primes.push_back({unsigned(p),unsigned(p>m ? powmod(fact%p,p-2,p) : 0)});
        if(p<=limit/p) for(U j=p*p;j<=limit;j+=p)sieve[j]=false;
    }
    const U block=std::stoull(argv[4]);
    if(block<4096 || block>33554432) return 2;
    auto scan_start=std::chrono::steady_clock::now();
    std::vector<unsigned char> good(block);
    std::vector<U> rest(block);
    for(U base=start;base<end;base+=block) {
        unsigned count=std::min<U>(block,end-base);
        std::fill_n(good.begin(),count,1);
        // By PrefixWitness.small_iff and excluded_iff, these are the only
        // forbidden congruences on t among primes at most m.
        for(auto prime:primes) {
            U p=prime.p;
            if(p>m) break;
            if(2*p<=m) continue;
            U forbidden=powmod((fact/p)%p,p-2,p);
            for(U h=(forbidden+p-base%p)%p;h<count;h+=p) good[h]=0;
        }
        for(unsigned j=1;j<=m;++j) {
            U coeff=fact/j;
            U roof=isqrt(coeff*(base+count-1)-1);
            for(unsigned h=0;h<count;++h) if(good[h])rest[h]=coeff*(base+h)-1;
            for(auto [p,inv]:primes) {
                if(p>roof)break;
                U root;
                if(p>m) root=U(j)*inv%p;
                else if(coeff%p) root=powmod(coeff%p,p-2,p);
                else continue;
                for(U h=(root+p-base%p)%p;h<count;h+=p) if(good[h]) {
                    U x=rest[h]/p;
                    unsigned e=1;
                    while(x%p==0) {x/=p;++e;}
                    rest[h]=x;
                    if(p>m && carries(fact*(base+h)-1,p)<e)good[h]=0;
                }
            }
            bool any=false;
            for(unsigned h=0;h<count;++h) if(good[h]) {
                U r=rest[h];
                if(r>m && !carries(fact*(base+h)-1,r)) good[h]=0;
                else any=true;
            }
            if(!any)break;
        }
        for(unsigned h=0;h<count;++h) if(good[h]) {
            U n=fact*(base+h)-1;
            bool ok=true;
            for(auto [p,inv]:primes) {
                if(p>m)break;
                unsigned need=0;
                for(unsigned j=0;j<=k;++j)need+=valuation(n-j,p);
                if(need>valuation(n+1,p)) {ok=false;break;}
            }
            if(ok) {std::cout<<"k="<<k<<" n="<<n<<" t="<<base+h<<std::endl;return 0;}
        }
        if((base-start)/block%32==31) std::cerr<<"checked through t="<<base+count-1<<std::endl;
    }
    std::cerr<<"scan seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-scan_start).count()<<"\n";
    std::cout<<"No witness for k="<<k<<" in ["<<start<<","<<end<<")\n";
}
