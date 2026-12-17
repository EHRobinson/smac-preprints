// Independent exact checker. No graph or solver libraries.
// Enumerates ALL independent subsets, with no domination/private-edge pruning.
// Input: one graph per line: name n m u0 v0 ...; vertices are 0,...,n-1.
// Output: JSON lines with complete histograms and one witness for each size.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using U = uint64_t;
using Hist = std::map<int,U>;
struct Graph {
  int n;
  std::vector<U> adj, cover;
  std::vector<std::pair<int,int>> edges;
  explicit Graph(int n):n(n),adj(n) { assert(n>=0 && n<63); }
  void edge(int u,int v) {
    assert(u>=0 && v>=0 && u<n && v<n && u!=v);
    assert(!(adj[u] & (U(1)<<v)));
    adj[u]|=U(1)<<v; adj[v]|=U(1)<<u; edges.emplace_back(u,v);
  }
  void prepare() {
    for(auto [u,v]:edges) cover.push_back(adj[u]|adj[v]|(U(1)<<u)|(U(1)<<v));
  }
  bool independent(U s) const {
    for(int v=0;v<n;v++) if((s>>v&1) && (adj[v]&s)) return false;
    return true;
  }
  // Literal definition, used for verification: every edge has an endpoint
  // equal or adjacent to a selected vertex. Deliberately no cover masks.
  bool literal_dom(U s) const {
    for(auto [a,b]:edges) {
      bool found=false;
      for(int v=0;v<n;v++) if(s>>v&1)
        if(v==a || v==b || (adj[v]>>a&1) || (adj[v]>>b&1)) {found=true;break;}
      if(!found) return false;
    }
    return true;
  }
  bool literal_min(U s) const {
    if(!independent(s) || !literal_dom(s)) return false;
    for(int v=0;v<n;v++) if((s>>v&1) && literal_dom(s^(U(1)<<v))) return false;
    return true;
  }
};
struct Result {
  Hist hist;
  std::map<int,U> witnesses;
  std::vector<U> efficient;
  U subsets=0;
};
Result exact(const Graph& g) {
  Result r;
  U all=(U(1)<<g.n)-1;
  std::function<void(U,U)> rec = [&](U available,U selected) {
    if(available) {
      int v=__builtin_ctzll(available);
      U rest=available & ~(U(1)<<v);
      rec(rest,selected);
      rec(rest & ~g.adj[v],selected | (U(1)<<v));
      return;
    }
    r.subsets++;
    U priv=0;
    bool dominates=true;
    for(U c:g.cover) {
      U hit=c&selected;
      if(!hit) {dominates=false;break;}
      if(!(hit&(hit-1))) priv|=hit;
    }
    if(dominates && priv==selected) {
      int k=__builtin_popcountll(selected);
      r.hist[k]++;
      r.witnesses.emplace(k,selected);
    }
    U covered=0;
    for(U t=selected;t;t&=t-1) {
      int v=__builtin_ctzll(t);
      U closed=g.adj[v]|(U(1)<<v);
      if(covered&closed) return;
      covered|=closed;
    }
    if(covered==all) r.efficient.push_back(selected);
  };
  rec(all,0);
  for(auto [k,s]:r.witnesses) assert(g.literal_min(s));
  return r;
}
void selftest() {
  U total=0,sets=0;
  for(int n=0;n<=6;n++) {
    std::vector<std::pair<int,int>> pairs;
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) pairs.emplace_back(u,v);
    for(U e=0;e<(U(1)<<pairs.size());e++) {
      Graph g(n);
      for(size_t i=0;i<pairs.size();i++) if(e>>i&1) g.edge(pairs[i].first,pairs[i].second);
      g.prepare();
      auto r=exact(g);
      Hist slow;
      for(U s=0;s<(U(1)<<n);s++) if(g.literal_min(s)) slow[__builtin_popcountll(s)]++;
      assert(r.hist==slow);
      total++; sets+=r.subsets;
    }
  }
  std::cout<<"{\"selftest_graphs\":"<<total<<",\"independent_subsets\":"<<sets<<",\"passed\":true}\n";
}
int main(int argc,char**argv) {
  if(argc==2 && std::string(argv[1])=="--selftest") {selftest();return 0;}
  std::string name;
  int n,m;
  while(std::cin>>name>>n>>m) {
    Graph g(n);
    for(int i=0,u,v;i<m;i++) {std::cin>>u>>v;g.edge(u,v);}
    g.prepare();
    auto r=exact(g);
    std::cout<<"{\"name\":\""<<name<<"\",\"n\":"<<n<<",\"m\":"<<m<<",\"complete\":true,\"independent_subsets\":"<<r.subsets<<",\"histogram\":{";
    bool first=true;
    for(auto [k,c]:r.hist) {if(!first) std::cout<<",";first=false;std::cout<<"\""<<k<<"\":"<<c;}
    std::cout<<"},\"witnesses\":{";first=true;
    for(auto [k,s]:r.witnesses) {if(!first) std::cout<<",";first=false;std::cout<<"\""<<k<<"\":[";bool fv=true;for(int v=0;v<n;v++) if(s>>v&1) {if(!fv)std::cout<<",";fv=false;std::cout<<v;}std::cout<<"]";}
    std::cout<<"},\"efficient_sets\":[";first=true;
    for(U s:r.efficient) {if(!first)std::cout<<",";first=false;std::cout<<s;}
    std::cout<<"]}\n"<<std::flush;
  }
}
