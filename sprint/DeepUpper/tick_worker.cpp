// Standalone integer evaluator for a dense head on repeated symbols.
// The stream contains base-G polynomials, multiplicities and value constants.
// The worker sees no labels, field polynomial roots or intended decisions.
// g++ -std=c++17 -O2 tick_worker.cpp -lgmpxx -lgmp -o /tmp/match3-ticks
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using N = unsigned long;
using namespace std;

struct Grid {
    Z G, S, T;
    N bits;
    map<N,Z> powers;
    Grid(Z base,N depth): G(base) {
        Z below=power(depth)-1;
        N L=(mpz_sizeinbase(below.get_mpz_t(),2)+95)/96;
        bits=192*L;
        S=Z(1)<<bits; T=Z(1)<<(bits/2);
        assert(T>=power(depth) && (T>>96)<power(depth));
    }
    const Z& power(N exponent){
        auto it=powers.find(exponent);
        if(it!=powers.end()) return it->second;
        Z v;
        mpz_pow_ui(v.get_mpz_t(),G.get_mpz_t(),exponent);
        return powers.emplace(exponent,move(v)).first->second;
    }
    // Read a sparse list (base depth, nonnegative integer coefficient).
    // Return floor(T * sum a_i/G^i).
    Z feature(){
        N length=0;
        cin>>length;
        if(!cin) throw runtime_error("missing polynomial");
        vector<pair<N,Z>> terms(length);
        N d=0;
        for(auto& [k,a]:terms){
            cin>>k>>a; assert(a>=0);
            d=max(k,d);
        }
        Z sum=0;
        for(const auto& [k,a]:terms) sum+=a*power(d-k);
        Z f=(sum*T)/power(d);
        assert(0<=f && f<=T);
        return f;
    }
    // Read sum a_i*G^i/den + shift in exact integer ticks.
    Z multiplier(){
        N length; cin>>length; Z x=0;
        for(N i=0;i<length;i++){
            N k; Z a; cin>>k>>a; x+=a*power(k);
        }
        Z den,shift; cin>>den>>shift;
        assert(den>0 && x%den==0); x=x/den+shift;
        assert(abs(x)<S); return x;
    }
    Z exp_ticks(const Z& a)const{
        // For 0<=a/S<1/2, the downward error in each positive
        // fixed-point term is <2 guard units by induction. At the stop
        // the remaining alternating tail has absolute value <3 units.
        if(a==0) return S;
        assert(a>0 && 2*a<S);
        for(N guard=64;guard<=4096;guard*=2){
            Z term=S<<guard, tot=term;
            for(N k=1;k<=2048;k++){
                term=((term*a)>>bits)/k;
                if(k%2==1) tot-=term; else tot+=term;
                if(term<2) {
                    Z err=2*k+4, lo=(tot-err)>>guard, hi=(tot+err)>>guard;
                    if(lo==hi) return lo;
                    break;
                }
            }
        }
        throw runtime_error("exponential floor still ambiguous");
    }
    void head(){
        N d,m; cin>>d>>m;
        assert(d>0 && m>0);
        Z q=feature();
        vector<Z> e(d),a(d);
        vector<N> c(d);
        Z den=0;
        for(N j=0;j<d;j++){
            cin>>c[j]; assert(c[j]>0);
            Z k=feature();
            e[j]=exp_ticks(q*k);
            den+=c[j]*e[j];
        }
        assert(den>0);
        for(N j=0;j<d;j++) a[j]=(S*e[j])/den;
        cout<<bits;
        for(N o=0;o<m;o++){
            Z v=multiplier(), y=0;
            for(N j=0;j<d;j++){
                // GMP's mpz_fdiv_q_2exp rounds negative values down.
                Z prod=a[j]*v, part;
                mpz_fdiv_q_2exp(part.get_mpz_t(),prod.get_mpz_t(),bits);
                y+=c[j]*part;
            }
            // Centering at a known value is invertible, and shortens I/O.
            cout<<" "<<(y-v);
        }
        cout<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string op;
    while(cin>>op){
        if(op!="grid") return 2;
        Z base; N depth; cin>>base>>depth;
        Grid g(base,depth);
        while(cin>>op && op=="head") g.head();
        if(op!="end") return 3;
    }
}

