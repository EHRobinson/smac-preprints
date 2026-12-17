// Exact enumeration of minimal independent vertex-edge dominating sets.
// Build: clang++ -O3 -std=c++17 vecheck.cpp -o vecheck
// Input: one graph per line: n m u0 v0 ... u(m-1) v(m-1), vertices 0,...,n-1.
// Default: complete enumeration, exact minimum/maximum. --witness stops after
// two different sizes; such results are certificates, NOT exact extrema.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using U=__uint128_t;
int pc(U a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll((uint64_t)(a>>64));}
int first(U a){return (uint64_t)a ? __builtin_ctzll((uint64_t)a):64+__builtin_ctzll((uint64_t)(a>>64));}
U bit(int a){return U(1)<<a;}
struct Solver {
 int n; std::vector<U> adj, cover; std::vector<std::pair<int,int>> edges;
 int lo=999,hi=-1; U loset=0,hiset=0; uint64_t nodes=0,count=0,limit=0;
 bool witness=false,stopped=false; std::vector<uint64_t> hist;
 Solver(int n_,const std::vector<std::pair<int,int>>& es):n(n_),adj(n_),edges(es),hist(n_+1){
  if(n<0||n>128) throw std::runtime_error("n must be 0..128");
  for(auto [a,b]:es){if(a<0||b<0||a>=n||b>=n||a==b||(adj[a]&bit(b)))throw std::runtime_error("not a simple graph"); adj[a]|=bit(b);adj[b]|=bit(a);}
  for(auto [a,b]:es)cover.push_back(adj[a]|adj[b]|bit(a)|bit(b));
 }
 void dfs(U chosen,U avail){
  if(stopped)return;
  if(limit && nodes>=limit){stopped=true;return;} ++nodes;
  U private_vertices=0, branch=0; int best=999;
  for(U c:cover){U hit=c&chosen;
   if(!hit){U options=c&avail;int k=pc(options);if(!k)return;if(k<best){best=k;branch=options;}}
   else if(!(hit&(hit-1)))private_vertices|=hit;
  }
  // Adding vertices can only destroy existing private edges.
  if(private_vertices!=chosen)return;
  if(best==999){int k=pc(chosen);++count;++hist[k];if(k<lo){lo=k;loset=chosen;}if(k>hi){hi=k;hiset=chosen;}
   if(witness && lo<hi)stopped=true; return;}
  // Partition extensions by their first chosen member of branch.
  while(branch&&!stopped){int v=first(branch);U b=bit(v);branch^=b;avail&=~b;
   dfs(chosen|b,avail&~adj[v]);}
 }
 void run(){dfs(0,n==128?~U(0):(bit(n)-1));}
 bool valid(U s)const{
  for(int v=0;v<n;++v)if((s&bit(v))&&(s&adj[v]))return false;
  U priv=0;for(U c:cover){U t=c&s;if(!t)return false;if(!(t&(t-1)))priv|=t;}return priv==s;
 }
};
void printset(U s){std::cout<<'[';bool sep=false;while(s){int v=first(s);s^=bit(v);if(sep)std::cout<<',';sep=true;std::cout<<v;}std::cout<<']';}
int girth(const Solver& s){int ans=999;for(int r=0;r<s.n;++r){std::vector<int>d(s.n,-1),p(s.n,-1),q={r};d[r]=0;for(size_t j=0;j<q.size();++j){int u=q[j];U ns=s.adj[u];while(ns){int v=first(ns);ns&=ns-1;if(d[v]<0){d[v]=d[u]+1;p[v]=u;q.push_back(v);}else if(p[u]!=v)ans=std::min(ans,d[u]+d[v]+1);}}}return ans==999?0:ans;}
bool bipartite(const Solver&s){std::vector<int>c(s.n,-1);for(int r=0;r<s.n;++r)if(c[r]<0){c[r]=0;std::vector<int>q={r};for(size_t j=0;j<q.size();++j){int u=q[j];U ns=s.adj[u];while(ns){int v=first(ns);ns&=ns-1;if(c[v]<0){c[v]=1-c[u];q.push_back(v);}else if(c[u]==c[v])return false;}}}return true;}
void selftest(){uint64_t graphs=0;for(int n=0;n<=6;++n){std::vector<std::pair<int,int>>pairs;for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)pairs.emplace_back(i,j);
 for(uint64_t g=0;g<(1ULL<<pairs.size());++g){std::vector<std::pair<int,int>>es;for(size_t i=0;i<pairs.size();++i)if(g&(1ULL<<i))es.push_back(pairs[i]);Solver s(n,es);s.run();std::vector<uint64_t>h(n+1);for(U a=0;a<bit(n);++a)if(s.valid(a))++h[pc(a)];if(h!=s.hist)throw std::runtime_error("selftest failed");++graphs;}}
 std::cout<<"{\"selftest_graphs\":"<<graphs<<",\"max_n\":6,\"result\":\"PASS: complete histogram agrees with subset enumeration\"}\n";
}
int main(int argc,char**argv){bool wit=false;uint64_t lim=0;for(int i=1;i<argc;++i){std::string a=argv[i];if(a=="--witness")wit=true;else if(a=="--limit"&&i+1<argc)lim=std::stoull(argv[++i]);else if(a=="--selftest"){selftest();return 0;}else throw std::runtime_error("bad argument");}
 std::string line;while(std::getline(std::cin,line)){if(line.empty()||line[0]=='#')continue;std::istringstream in(line);int n,m;if(!(in>>n>>m))throw std::runtime_error("bad graph header");std::vector<std::pair<int,int>>es;for(int i=0;i<m;++i){int a,b;if(!(in>>a>>b))throw std::runtime_error("short edge list");es.emplace_back(a,b);}Solver s(n,es);s.witness=wit;s.limit=lim;auto t=std::chrono::steady_clock::now();s.run();double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();int delta=n?128:0;for(U a:s.adj)delta=std::min(delta,pc(a));
 std::cout<<"{\"n\":"<<n<<",\"m\":"<<m<<",\"girth\":"<<girth(s)<<",\"delta\":"<<delta<<",\"bipartite\":"<<(bipartite(s)?"true":"false")<<",\"complete\":"<<(!s.stopped?"true":"false")<<",\"min_found\":"<<(s.lo==999?-1:s.lo)<<",\"max_found\":"<<s.hi<<",\"min_set\":";printset(s.loset);std::cout<<",\"max_set\":";printset(s.hiset);std::cout<<",\"count\":"<<s.count<<",\"nodes\":"<<s.nodes<<",\"seconds\":"<<sec<<",\"histogram\":{";bool sep=false;for(int i=0;i<=n;++i)if(s.hist[i]){if(sep)std::cout<<',';sep=true;std::cout<<'"'<<i<<"\":"<<s.hist[i];}std::cout<<"}}"<<std::endl;
 }
}
