#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Nat = std::uint64_t;
struct PrimeRoot { std::uint32_t prime, inverse; };

Nat rootFloor(Nat n) {
    Nat low=0, high=std::uint64_t(1)<<32;
    while(high-low>1) {
        Nat mid=low+(high-low)/2;
        if(mid<=n/mid) low=mid; else high=mid;
    }
    return low;
}
Nat inversePrime(Nat a, Nat p) {
    std::int64_t r=p, next=a%p, c=0, nextc=1;
    while(next) {
        std::int64_t q=r/next;
        std::int64_t remainder=r-q*next, coeff=c-q*nextc;
        r=next;next=remainder;c=nextc;nextc=coeff;
    }
    if(r!=1) throw std::logic_error("noninvertible progression");
    if(c<0) c+=p;
    return static_cast<Nat>(c);
}
unsigned middleVal(Nat n, Nat p) {
    using Wide = __uint128_t;
    Wide upper=2*static_cast<Wide>(n);
    Nat lower=n;
    unsigned v=0;
    while(upper>=p) {upper/=p;lower/=p;v+=static_cast<unsigned>(upper-2*static_cast<Wide>(lower));}
    return v;
}
unsigned val(Nat n,Nat p) {
    unsigned v=0;
    while(n%p==0) {n/=p;++v;}
    return v;
}
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    const unsigned k=std::stoul(argv[1]), w=k+1;
    const Nat begin=std::stoull(argv[2]), end=std::stoull(argv[3]);
    if(begin==0 || begin>=end || k<5 || k>12) return 2;
    Nat widthFactorial=1; for(unsigned j=1;j<=w;++j) widthFactorial*=j;
    if(end-1>std::numeric_limits<Nat>::max()/widthFactorial) return 2;
    Nat largestEndpoint=widthFactorial*(end-1)-1;
    Nat top=rootFloor(largestEndpoint);
    std::vector<bool> composite(top/2+1,false);
    std::vector<PrimeRoot> primes;
    std::vector<unsigned> small={2};
    for(Nat p=3;p<=top;p+=2) if(!composite[p/2]) {
        if(p<=w) small.push_back(p);
        else primes.push_back({static_cast<std::uint32_t>(p),static_cast<std::uint32_t>(inversePrime(widthFactorial,p))});
        if(p<=top/p) for(Nat q=p*p;q<=top;q+=2*p) composite[q/2]=true;
    }
    constexpr unsigned chunk=33554432;
    std::vector<unsigned char> possible(chunk);
    std::vector<Nat> rest(chunk);
    for(Nat start=begin;start<end;start+=chunk) {
        const unsigned width=std::min<Nat>(end-start,chunk);
        std::fill_n(possible.begin(),width,1);
        for(unsigned j=w;j>0;--j) {
            Nat ceiling=rootFloor(widthFactorial*(start+width-1)-j);
            for(unsigned x=0;x<width;++x) if(possible[x]) {
                Nat z=widthFactorial*(start+x)-j;
                for(unsigned p:small) while(z%p==0) z/=p;
                rest[x]=z;
            }
            for(const PrimeRoot entry:primes) {
                Nat p=entry.prime;
                if(p>ceiling) break;
                Nat r=(j*Nat(entry.inverse))%p, startMod=start%p;
                Nat first=r>=startMod ? r-startMod : p-(startMod-r);
                for(Nat x=first;x<width;x+=p) if(possible[x]) {
                    unsigned needed=0;
                    while(rest[x]%p==0) {rest[x]/=p;++needed;}
                    if(!needed) throw std::logic_error("prime root mismatch");
                    if(needed>middleVal(widthFactorial*(start+x)-1,p)) possible[x]=0;
                }
            }
            bool any=false;
            for(unsigned x=0;x<width;++x) if(possible[x]) {
                if(rest[x]!=1 && middleVal(widthFactorial*(start+x)-1,rest[x])==0)
                    possible[x]=0;
                else any=true;
            }
            if(!any) break;
        }
        for(unsigned x=0;x<width;++x) if(possible[x]) {
            Nat t=start+x,n=widthFactorial*t-1;
            bool ok=true;
            for(unsigned p:small) {
                unsigned need=0;
                for(unsigned i=0;i<w;++i) need+=val(n-i,p);
                if(need>val(n+1,p)) {ok=false;break;}
            }
            if(ok) {std::cout<<"k="<<k<<" n="<<n<<" t="<<t<<std::endl;return 0;}
        }
        if((start-begin)/chunk%16==15) std::cerr<<"verified through t="<<start+width-1<<std::endl;
    }
    std::cout<<"No witness for k="<<k<<" in ["<<begin<<","<<end<<")\n";
}
