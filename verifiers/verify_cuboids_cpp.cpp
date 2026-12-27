// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Standalone zero-dependency C++17 exact integer verifier for congruent cuboid contact graphs:
//   - Verifies exact dimensions, pairwise interior disjointness, exact edge counts,
//     clique numbers, proper 6-colorings, and full single-vertex-deletion 5-colorability
//     (142/142 + 119/119 = 261 deletions via exact DSATUR coloring & edge validation) of the
//     142-cuboid [4,2,1] and 119-cuboid [3,3,1] mode-1 witnesses; generates canonical pure
//     zero-symmetry-breaking k=5 DIMACS CNFs with exact SHA-256 digests.
//   - Constructs all 8 inherited-graph obstruction graphs from first-principles integer geometry,
//     verifies every K_4 clique edge explicitly where clique symmetry breaking is used, and
//     generates canonical DIMACS CNFs with exact SHA-256 digests.
//   - Exhaustively verifies on finite test boxes: non-congruent 2-adic uniformity (r=0,1,2, all (dx,dy,dz) in {2^r, 3*2^r}^3),
//     mode-3 24-coloring on [3,25,2] and [6,2,4], infinite-family King-graph 8-coloring for
//     CC_2([2,1,c]) (c=1..5), FCC-3 8-fold 54-coloring for CC_1([2,2,2]) over [-2..3]^3, and
//     all 7 closed-form CC_1([a,b,1]) upper-bound coloring regimes.
//   - Zero floats, zero bare asserts; empty stderr on success.

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace {

[[noreturn]] void fail(const std::string& msg) {
  std::cerr << "CPP_VERIFY_ERROR: " << msg << "\n";
  std::exit(1);
}

void require(bool cond, const std::string& msg) {
  if (!cond) fail(msg);
}

// Standalone RFC 6234 SHA-256 (zero external dependencies)
class Sha256 {
 public:
  Sha256() { reset(); }
  void reset() {
    state_ = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
              0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
    bitlen_ = 0;
    buflen_ = 0;
  }
  void update(const uint8_t* data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
      buf_[buflen_++] = data[i];
      if (buflen_ == 64) {
        transform(buf_.data());
        bitlen_ += 512;
        buflen_ = 0;
      }
    }
  }
  void update(const std::string& s) {
    update(reinterpret_cast<const uint8_t*>(s.data()), s.size());
  }
  std::string hexdigest() {
    uint64_t total_bits = bitlen_ + static_cast<uint64_t>(buflen_) * 8u;
    buf_[buflen_++] = 0x80u;
    if (buflen_ > 56) {
      while (buflen_ < 64) buf_[buflen_++] = 0;
      transform(buf_.data());
      buflen_ = 0;
    }
    while (buflen_ < 56) buf_[buflen_++] = 0;
    for (int i = 7; i >= 0; --i) {
      buf_[buflen_++] = static_cast<uint8_t>((total_bits >> (i * 8)) & 0xffu);
    }
    transform(buf_.data());
    std::ostringstream oss;
    oss << std::hex << std::setfill('0');
    for (uint32_t w : state_) oss << std::setw(8) << w;
    return oss.str();
  }

 private:
  static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
  void transform(const uint8_t* block) {
    static constexpr uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
      w[i] = (static_cast<uint32_t>(block[4 * i]) << 24) |
             (static_cast<uint32_t>(block[4 * i + 1]) << 16) |
             (static_cast<uint32_t>(block[4 * i + 2]) << 8) |
             static_cast<uint32_t>(block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
      uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
      uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state_[0], b = state_[1], c = state_[2], d = state_[3];
    uint32_t e = state_[4], f = state_[5], g = state_[6], h = state_[7];
    for (int i = 0; i < 64; ++i) {
      uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t temp1 = h + S1 + ch + K[i] + w[i];
      uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t temp2 = S0 + maj;
      h = g; g = f; f = e; e = d + temp1;
      d = c; c = b; b = a; a = temp1 + temp2;
    }
    state_[0] += a; state_[1] += b; state_[2] += c; state_[3] += d;
    state_[4] += e; state_[5] += f; state_[6] += g; state_[7] += h;
  }
  std::array<uint32_t, 8> state_{};
  std::array<uint8_t, 64> buf_{};
  uint64_t bitlen_ = 0;
  size_t buflen_ = 0;
};

struct Box {
  int64_t x, y, z;
  int64_t dx, dy, dz;
  int color;  // 1..6 for colored witness, 0 for uncolored
};

inline int64_t ediv(int64_t a, int64_t b) {
  int64_t q = a / b;
  int64_t r = a % b;
  if (r < 0) --q;
  return q;
}

inline int64_t emod(int64_t a, int64_t b) {
  int64_t r = a % b;
  if (r < 0) r += b;
  return r;
}

inline bool overlap1d(int64_t a, int64_t da, int64_t b, int64_t db) {
  return (static_cast<__int128>(a) < static_cast<__int128>(b) + static_cast<__int128>(db)) &&
         (static_cast<__int128>(b) < static_cast<__int128>(a) + static_cast<__int128>(da));
}

inline bool touch1d(int64_t a, int64_t da, int64_t b, int64_t db) {
  return (static_cast<__int128>(a) + static_cast<__int128>(da) == static_cast<__int128>(b)) ||
         (static_cast<__int128>(b) + static_cast<__int128>(db) == static_cast<__int128>(a));
}

inline bool interior_overlap(const Box& a, const Box& b) {
  return overlap1d(a.x, a.dx, b.x, b.dx) &&
         overlap1d(a.y, a.dy, b.y, b.dy) &&
         overlap1d(a.z, a.dz, b.z, b.dz);
}

inline bool boxes_touch(const Box& a, const Box& b) {
  bool ox = overlap1d(a.x, a.dx, b.x, b.dx);
  bool oy = overlap1d(a.y, a.dy, b.y, b.dy);
  bool oz = overlap1d(a.z, a.dz, b.z, b.dz);
  bool tx = touch1d(a.x, a.dx, b.x, b.dx);
  bool ty = touch1d(a.y, a.dy, b.y, b.dy);
  bool tz = touch1d(a.z, a.dz, b.z, b.dz);
  return (tx && oy && oz) || (ox && ty && oz) || (ox && oy && tz);
}

std::vector<Box> load_colored_witness(const std::string& path) {
  std::ifstream ifs(path);
  require(static_cast<bool>(ifs), "Cannot open witness file: " + path);
  std::vector<Box> res;
  std::string line;
  int line_no = 0;
  while (std::getline(ifs, line)) {
    ++line_no;
    size_t i = 0;
    while (i < line.size() && std::isspace(static_cast<unsigned char>(line[i]))) ++i;
    if (i == line.size()) continue;
    std::istringstream iss(line);
    int64_t x1, x2, y1, y2, z1, z2;
    int col;
    std::string extra;
    require(static_cast<bool>(iss >> x1 >> x2 >> y1 >> y2 >> z1 >> z2 >> col) && !(iss >> extra),
            "Malformed witness line " + std::to_string(line_no) + " in " + path);
    require(x2 > x1 && y2 > y1 && z2 > z1, "Non-positive box dimensions on line " + std::to_string(line_no));
    auto safe_diff = [&](int64_t lo, int64_t hi) -> int64_t {
      __int128 d = static_cast<__int128>(hi) - static_cast<__int128>(lo);
      require(d > 0 && d <= static_cast<__int128>(std::numeric_limits<int64_t>::max()),
              "DIMENSION_OVERFLOW on line " + std::to_string(line_no));
      return static_cast<int64_t>(d);
    };
    res.push_back(Box{x1, y1, z1, safe_diff(x1, x2), safe_diff(y1, y2), safe_diff(z1, z2), col});
  }
  require(!res.empty(), "Empty witness file: " + path);
  return res;
}

struct WitnessReport {
  std::string name;
  int64_t a, b, c;
  int vertices;
  int edges;
  int max_clique;
  int k_unsat;
  int cnf_vars;
  int cnf_clauses;
  std::string cnf_sha256;
  bool pure_cnf;
  int vertex_critical_deletions_verified;
};

int popcount5(uint8_t mask) {
  int c = 0;
  for (int i = 0; i < 5; ++i) {
    if (mask & (static_cast<uint8_t>(1u) << i)) ++c;
  }
  return c;
}

enum class ColorStatus { SAT, UNSAT, INCONCLUSIVE };

ColorStatus dsatur_5col_dfs(
    int n,
    const std::vector<std::vector<int>>& adj,
    std::vector<int>& col,
    std::vector<uint8_t>& used,
    int colored,
    int& nodes,
    int node_limit) {
  if (colored == n) return ColorStatus::SAT;
  if (++nodes > node_limit) return ColorStatus::INCONCLUSIVE;
  int best = -1;
  int best_sat = -1;
  int best_deg = -1;
  for (int v = 0; v < n; ++v) {
    if (col[v] != -1) continue;
    int s = popcount5(used[v]);
    if (s == 5) return ColorStatus::UNSAT;
    int d = static_cast<int>(adj[v].size());
    if (s > best_sat || (s == best_sat && d > best_deg)) {
      best = v;
      best_sat = s;
      best_deg = d;
    }
  }
  uint8_t forbid = used[best];
  bool saw_inconclusive = false;
  for (int c = 0; c < 5; ++c) {
    if (forbid & (static_cast<uint8_t>(1u) << c)) continue;
    col[best] = c;
    std::vector<int> touched;
    bool dead = false;
    for (int u : adj[best]) {
      if (col[u] == -1 && !(used[u] & (static_cast<uint8_t>(1u) << c))) {
        used[u] |= static_cast<uint8_t>(1u << c);
        touched.push_back(u);
        if (popcount5(used[u]) == 5) {
          dead = true;
          break;
        }
      }
    }
    if (!dead) {
      ColorStatus st = dsatur_5col_dfs(n, adj, col, used, colored + 1, nodes, node_limit);
      if (st == ColorStatus::SAT) return ColorStatus::SAT;
      if (st == ColorStatus::INCONCLUSIVE) saw_inconclusive = true;
    }
    for (int u : touched) {
      used[u] &= static_cast<uint8_t>(~(1u << c));
    }
    col[best] = -1;
    if (saw_inconclusive) return ColorStatus::INCONCLUSIVE;
  }
  return saw_inconclusive ? ColorStatus::INCONCLUSIVE : ColorStatus::UNSAT;
}

int verify_vertex_criticality_cpp(
    const std::string& name,
    int n,
    const std::vector<std::pair<int, int>>& edges,
    const std::string& tamper) {
  int verified = 0;
  for (int drop_v = 0; drop_v < n; ++drop_v) {
    std::vector<int> idx_map(n, -1);
    int cur = 0;
    for (int i = 0; i < n; ++i) {
      if (i != drop_v) idx_map[i] = cur++;
    }
    int sub_n = n - 1;
    std::vector<std::vector<int>> sub_adj(sub_n);
    std::vector<std::pair<int, int>> sub_edges;
    for (const auto& e : edges) {
      if (e.first != drop_v && e.second != drop_v) {
        int u = idx_map[e.first];
        int v = idx_map[e.second];
        sub_edges.emplace_back(u, v);
        sub_adj[u].push_back(v);
        sub_adj[v].push_back(u);
      }
    }
    std::vector<int> col(sub_n, -1);
    std::vector<uint8_t> used(sub_n, 0);
    int nodes = 0;
    ColorStatus st = dsatur_5col_dfs(sub_n, sub_adj, col, used, 0, nodes, 500000);
    if (st == ColorStatus::INCONCLUSIVE) {
      fail("CRITICALITY_INCONCLUSIVE in " + name + ": node budget exhausted for G - " + std::to_string(drop_v));
    }
    require(st == ColorStatus::SAT,
            "CRITICALITY_UNSAT in " + name + ": G - " + std::to_string(drop_v) + " exhaustively proved not 5-colorable");
    if (tamper == "corrupt_critical_model" && name == "witness_4_2_1_m1_142" && drop_v == 0) {
      require(!sub_edges.empty(), "Expected non-empty sub_edges");
      col[sub_edges[0].second] = col[sub_edges[0].first];
    }
    for (int u = 0; u < sub_n; ++u) {
      require(col[u] >= 0 && col[u] < 5,
              "CRITICALITY_MODEL_FAIL: color out of range in " + name + " - " + std::to_string(drop_v));
    }
    for (const auto& e : sub_edges) {
      require(col[e.first] != col[e.second],
              "CRITICALITY_MODEL_CONFLICT in " + name + " - " + std::to_string(drop_v) +
              " on edge (" + std::to_string(e.first) + "," + std::to_string(e.second) + ")");
    }
    ++verified;
  }
  return verified;
}

int max_clique_dfs(
    const std::vector<std::vector<uint8_t>>& has,
    const std::vector<int>& cands,
    int depth,
    int best) {
  if (depth + static_cast<int>(cands.size()) <= best) return best;
  if (cands.empty()) return std::max(best, depth);
  int cur_best = best;
  for (size_t i = 0; i < cands.size(); ++i) {
    int v = cands[i];
    std::vector<int> next_cands;
    next_cands.reserve(cands.size() - i);
    for (size_t j = i + 1; j < cands.size(); ++j) {
      if (has[v][cands[j]]) next_cands.push_back(cands[j]);
    }
    cur_best = max_clique_dfs(has, next_cands, depth + 1, cur_best);
  }
  return cur_best;
}

int compute_exact_max_clique(int n, const std::vector<std::vector<int>>& adj) {
  std::vector<std::vector<uint8_t>> has(n, std::vector<uint8_t>(n, 0));
  for (int u = 0; u < n; ++u)
    for (int v : adj[u]) has[u][v] = 1;
  int best = (n > 0) ? 1 : 0;
  for (int u = 0; u < n; ++u) {
    std::vector<int> cands;
    for (int v : adj[u]) {
      if (v > u) cands.push_back(v);
    }
    best = max_clique_dfs(has, cands, 1, best);
  }
  return best;
}

std::string build_coloring_cnf(
    int n,
    const std::vector<std::pair<int, int>>& edges,
    int k,
    const std::vector<int>& clique,
    int& out_vars,
    int& out_clauses) {
  out_vars = n * k;
  out_clauses = static_cast<int>(clique.size()) + n + static_cast<int>(edges.size()) * k;
  std::ostringstream oss;
  oss << "p cnf " << out_vars << " " << out_clauses << "\n";
  for (size_t ci = 0; ci < clique.size(); ++ci) {
    oss << (clique[ci] * k + static_cast<int>(ci) + 1) << " 0\n";
  }
  for (int u = 0; u < n; ++u) {
    for (int col = 0; col < k; ++col) {
      if (col > 0) oss << " ";
      oss << (u * k + col + 1);
    }
    oss << " 0\n";
  }
  for (const auto& e : edges) {
    for (int col = 0; col < k; ++col) {
      oss << "-" << (e.first * k + col + 1) << " -" << (e.second * k + col + 1) << " 0\n";
    }
  }
  return oss.str();
}

WitnessReport verify_witness(
    const std::string& name,
    const std::string& path,
    int64_t exp_a,
    int64_t exp_b,
    int64_t exp_c,
    int exp_v,
    int exp_e,
    const std::string& tamper,
    const std::string& emit_dir) {
  std::vector<Box> boxes = load_colored_witness(path);
  require(static_cast<int>(boxes.size()) == exp_v,
          name + ": unexpected vertex count " + std::to_string(boxes.size()));

  if (name == "witness_4_2_1_m1_142") {
    if (tamper == "overlap_box") {
      boxes[1].x = boxes[0].x;
      boxes[1].y = boxes[0].y;
      boxes[1].z = boxes[0].z;
    } else if (tamper == "wrong_dims") {
      boxes[0].dx = exp_a + 1;
    } else if (tamper == "rotate_mode1") {
      std::swap(boxes[0].dx, boxes[0].dy);
    } else if (tamper == "bad_color_range") {
      boxes[0].color = 7;
    }
  }

  for (size_t i = 0; i < boxes.size(); ++i) {
    require(boxes[i].dx == exp_a && boxes[i].dy == exp_b && boxes[i].dz == exp_c,
            "ILLEGAL_DIMENSIONS in " + name + " at cuboid " + std::to_string(i));
    require(boxes[i].color >= 1 && boxes[i].color <= 6,
            "COLOR_OUT_OF_RANGE in " + name + " at cuboid " + std::to_string(i));
  }

  int n = static_cast<int>(boxes.size());
  std::vector<std::pair<int, int>> edges;
  std::vector<std::vector<int>> adj(n);
  for (int i = 0; i < n; ++i) {
    for (int j = i + 1; j < n; ++j) {
      require(!interior_overlap(boxes[i], boxes[j]),
              "INTERIOR_OVERLAP in " + name + " between " + std::to_string(i) + " and " + std::to_string(j));
      if (boxes_touch(boxes[i], boxes[j])) {
        edges.emplace_back(i, j);
        adj[i].push_back(j);
        adj[j].push_back(i);
      }
    }
  }

  if (name == "witness_4_2_1_m1_142" && tamper == "bad_6color") {
    require(!edges.empty(), "Expected non-empty edges");
    boxes[edges[0].second].color = boxes[edges[0].first].color;
  }

  for (const auto& e : edges) {
    require(boxes[e.first].color != boxes[e.second].color,
            "INVALID_6_COLORING in " + name + " on edge (" +
            std::to_string(e.first) + "," + std::to_string(e.second) + ")");
  }

  require(static_cast<int>(edges.size()) == exp_e,
          name + ": edge count mismatch " + std::to_string(edges.size()) + " != " + std::to_string(exp_e));

  int max_clq = compute_exact_max_clique(n, adj);
  require(max_clq == 4, name + ": unexpected exact clique number " + std::to_string(max_clq));
  int cnf_vars = 0, cnf_clauses = 0;
  std::string cnf = build_coloring_cnf(n, edges, 5, {}, cnf_vars, cnf_clauses);
  Sha256 h;
  h.update(cnf);
  std::string digest = h.hexdigest();

  if (!emit_dir.empty()) {
    std::ofstream ofs(emit_dir + "/" + name + "_pure_k5.cnf", std::ios::binary);
    require(static_cast<bool>(ofs), "Cannot write emitted CNF for " + name);
    ofs << cnf;
  }

  int crit_verified = verify_vertex_criticality_cpp(name, n, edges, tamper);
  return WitnessReport{name, exp_a, exp_b, exp_c, n, static_cast<int>(edges.size()),
                       max_clq, 5, cnf_vars, cnf_clauses, digest, true, crit_verified};
}

struct ObstructionSpec {
  std::string name;
  int64_t a, b, c;
  int mode;
  int Bx, By, Bz;
  int k_unsat;
  bool use_clique;
};

struct ObstructionReport {
  std::string name;
  int64_t a, b, c;
  int mode;
  int Bx, By, Bz;
  int vertices;
  int edges;
  int k_unsat;
  bool pure_cnf;
  int clique_size;
  std::vector<int> clique_verts;
  int cnf_vars;
  int cnf_clauses;
  std::string cnf_sha256;
};

std::vector<int> find_deterministic_clique(int n, const std::vector<std::set<int>>& adj, int max_sz) {
  std::vector<int> best_clq;
  int step = std::max(1, n / 15);
  for (int st = 0; st < n; st += step) {
    std::vector<int> clq = {st};
    while (static_cast<int>(clq.size()) < max_sz) {
      int best_v = -1;
      size_t best_deg = 0;
      for (int v = 0; v < n; ++v) {
        if (std::find(clq.begin(), clq.end(), v) != clq.end()) continue;
        bool ok = true;
        for (int w : clq) {
          if (adj[w].find(v) == adj[w].end()) {
            ok = false;
            break;
          }
        }
        if (ok) {
          if (best_v == -1 || adj[v].size() > best_deg) {
            best_v = v;
            best_deg = adj[v].size();
          }
        }
      }
      if (best_v == -1) break;
      clq.push_back(best_v);
    }
    if (clq.size() > best_clq.size()) best_clq = clq;
  }
  return best_clq;
}

ObstructionReport verify_obstruction(
    const ObstructionSpec& sp,
    const std::string& tamper,
    const std::string& emit_dir) {
  std::vector<std::tuple<int64_t, int64_t, int64_t>> orients;
  if (sp.mode == 1) {
    orients.emplace_back(sp.a, sp.b, sp.c);
  } else {
    std::set<std::tuple<int64_t, int64_t, int64_t>> os;
    os.emplace(sp.a, sp.b, sp.c);
    os.emplace(sp.b, sp.a, sp.c);
    orients.assign(os.begin(), os.end());
  }

  std::vector<Box> verts;
  for (int x = 0; x < sp.Bx; ++x)
    for (int y = 0; y < sp.By; ++y)
      for (int z = 0; z < sp.Bz; ++z)
        for (const auto& o : orients)
          verts.push_back(Box{x, y, z, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});

  int n = static_cast<int>(verts.size());
  std::vector<std::set<int>> adj(n);
  std::vector<std::pair<int, int>> edges;
  for (int i = 0; i < n; ++i) {
    for (int j = i + 1; j < n; ++j) {
      if (boxes_touch(verts[i], verts[j])) {
        adj[i].insert(j);
        adj[j].insert(i);
        edges.emplace_back(i, j);
      }
    }
  }

  std::vector<int> clq;
  if (sp.use_clique) {
    clq = find_deterministic_clique(n, adj, sp.k_unsat);
    if (sp.name == "OBS_CC1_331_6x6x2_k6" && tamper == "bad_clique") {
      // Replace last clique vertex with a non-neighbor of clq[0]
      for (int cand = 0; cand < n; ++cand) {
        if (cand != clq[0] && adj[clq[0]].find(cand) == adj[clq[0]].end()) {
          clq.back() = cand;
          break;
        }
      }
    }
    require(static_cast<int>(clq.size()) >= 2 && static_cast<int>(clq.size()) <= sp.k_unsat,
            "INVALID_CLIQUE size in " + sp.name);
    for (size_t i = 0; i < clq.size(); ++i) {
      for (size_t j = i + 1; j < clq.size(); ++j) {
        require(clq[i] != clq[j] && adj[clq[i]].find(clq[j]) != adj[clq[i]].end(),
                "INVALID_CLIQUE missing edge in " + sp.name);
      }
    }
  }

  int cnf_vars = 0, cnf_clauses = 0;
  std::string cnf = build_coloring_cnf(n, edges, sp.k_unsat, clq, cnf_vars, cnf_clauses);
  Sha256 h;
  h.update(cnf);
  std::string digest = h.hexdigest();

  if (!emit_dir.empty()) {
    std::ofstream ofs(emit_dir + "/" + sp.name + ".cnf", std::ios::binary);
    require(static_cast<bool>(ofs), "Cannot write emitted CNF for " + sp.name);
    ofs << cnf;
  }

  return ObstructionReport{
      sp.name, sp.a, sp.b, sp.c, sp.mode, sp.Bx, sp.By, sp.Bz,
      n, static_cast<int>(edges.size()), sp.k_unsat, !sp.use_clique,
      static_cast<int>(clq.size()), clq, cnf_vars, cnf_clauses, digest};
}

// Analytical coloring finite-box stress verification
int64_t verify_analytical_boxes(const std::string& tamper) {
  int64_t checked_edges = 0;

  // 1. Non-congruent 2-adic uniformity (r=0: {1,3}, r=1: {2,6}, r=2: {4,12})
  for (int r = 0; r <= 2; ++r) {
    int64_t d = int64_t(1) << r;
    std::vector<int64_t> sides = {d, 3 * d};
    std::vector<Box> boxes;
    for (int64_t x = -2 * d; x <= 2 * d; x += d / (r == 0 ? 1 : 2)) {
      for (int64_t y = -d; y <= d; y += d) {
        for (int64_t z = -d; z <= d; z += d) {
          for (int64_t dx : sides)
            for (int64_t dy : sides)
              for (int64_t dz : sides)
                boxes.push_back(Box{x, y, z, dx, dy, dz, 0});
        }
      }
    }
    auto col_fn = [&](const Box& b) -> int {
      int bx = static_cast<int>(emod(ediv(b.x, d), 2));
      int by = static_cast<int>(emod(ediv(b.y, d), 2));
      int bz = static_cast<int>(emod(ediv(b.z, d), 2));
      int col = 4 * bx + 2 * by + bz;
      if (tamper == "corrupt_2adic" && r == 1) col = 0;
      return col;
    };
    for (size_t i = 0; i < boxes.size(); ++i) {
      int ci = col_fn(boxes[i]);
      for (size_t j = i + 1; j < boxes.size(); ++j) {
        if (boxes_touch(boxes[i], boxes[j])) {
          require(ci != col_fn(boxes[j]), "ANALYTICAL_COLORING_FAIL in 2-adic non-congruent r=" + std::to_string(r));
          ++checked_edges;
        }
      }
    }
  }

  // 2a. Two-matching-v2 mode-3 24-coloring on [3, 25, 2] (r=0, d=1, c=2):
  //     covers odd & even roots, explicit contacts at offsets 2, 3, and 25, all 3 axes, and all 24 palette colors.
  {
    int64_t d = 1, c = 2;
    std::vector<std::tuple<int64_t, int64_t, int64_t>> orients = {
        {3, 25, 2}, {25, 3, 2}, {3, 2, 25}, {25, 2, 3}, {2, 3, 25}, {2, 25, 3}};
    std::vector<Box> boxes;
    for (int64_t x = -1; x <= 3; ++x)
      for (int64_t y = -1; y <= 3; ++y)
        for (int64_t z = -1; z <= 3; ++z)
          for (const auto& o : orients)
            boxes.push_back(Box{x, y, z, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});
    for (int64_t hi : {int64_t(24), int64_t(25)}) {
      for (int64_t u : {int64_t(0), int64_t(1)}) {
        for (int64_t v : {int64_t(0), int64_t(1)}) {
          for (const auto& o : orients) {
            boxes.push_back(Box{hi, u, v, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});
            boxes.push_back(Box{u, hi, v, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});
            boxes.push_back(Box{u, v, hi, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});
          }
        }
      }
    }
    auto col24 = [&](const Box& b) -> int {
      if (b.dz == c)
        return static_cast<int>(4 * emod(ediv(b.x, d), 2) + 2 * emod(ediv(b.y, d), 2) + emod(ediv(b.z, c), 2));
      if (b.dy == c)
        return 8 + static_cast<int>(4 * emod(ediv(b.x, d), 2) + 2 * emod(ediv(b.y, c), 2) + emod(ediv(b.z, d), 2));
      return 16 + static_cast<int>(4 * emod(ediv(b.x, c), 2) + 2 * emod(ediv(b.y, d), 2) + emod(ediv(b.z, d), 2));
    };
    uint32_t seen_colors = 0;
    uint32_t seen_axes = 0;
    std::set<int64_t> seen_offsets;
    bool seen_odd_root_edge = false;
    bool seen_even_root_edge = false;
    for (size_t i = 0; i < boxes.size(); ++i) {
      int ci = col24(boxes[i]);
      require(ci >= 0 && ci < 24, "ANALYTICAL_COLORING_FAIL range 24 [3,25,2]");
      for (size_t j = i + 1; j < boxes.size(); ++j) {
        if (boxes_touch(boxes[i], boxes[j])) {
          int cj = col24(boxes[j]);
          require(ci != cj, "ANALYTICAL_COLORING_FAIL in mode3 24-coloring [3,25,2]");
          seen_colors |= (uint32_t(1) << ci);
          seen_colors |= (uint32_t(1) << cj);
          if (touch1d(boxes[i].x, boxes[i].dx, boxes[j].x, boxes[j].dx)) {
            seen_axes |= 1u;
            seen_offsets.insert(std::abs(boxes[j].x - boxes[i].x));
          } else if (touch1d(boxes[i].y, boxes[i].dy, boxes[j].y, boxes[j].dy)) {
            seen_axes |= 2u;
            seen_offsets.insert(std::abs(boxes[j].y - boxes[i].y));
          } else {
            seen_axes |= 4u;
            seen_offsets.insert(std::abs(boxes[j].z - boxes[i].z));
          }
          if (emod(boxes[i].x, 2) != 0 || emod(boxes[j].x, 2) != 0) seen_odd_root_edge = true;
          if (emod(boxes[i].x, 2) == 0 || emod(boxes[j].x, 2) == 0) seen_even_root_edge = true;
          ++checked_edges;
        }
      }
    }
    require(seen_colors == ((uint32_t(1) << 24) - 1u), "ANALYTICAL_COVERAGE_FAIL: [3,25,2] did not exercise all 24 colors");
    require(seen_axes == 7u, "ANALYTICAL_COVERAGE_FAIL: [3,25,2] did not exercise all 3 touching axes");
    require(seen_offsets.count(2) && seen_offsets.count(3) && seen_offsets.count(25),
            "ANALYTICAL_COVERAGE_FAIL: [3,25,2] did not exercise offsets 2, 3, and 25");
    require(seen_odd_root_edge && seen_even_root_edge,
            "ANALYTICAL_COVERAGE_FAIL: [3,25,2] did not exercise both odd and even roots");
  }

  // 2b. Two-matching-v2 mode-3 24-coloring on [6, 2, 4] (r=1, d=2, c=4)
  {
    int64_t d = 2, c = 4;
    std::vector<std::tuple<int64_t, int64_t, int64_t>> orients = {
        {6, 2, 4}, {2, 6, 4}, {6, 4, 2}, {2, 4, 6}, {4, 6, 2}, {4, 2, 6}};
    std::vector<Box> boxes;
    for (int64_t x = -2; x <= 6; x += 2)
      for (int64_t y = -2; y <= 6; y += 2)
        for (int64_t z = -2; z <= 6; z += 2)
          for (const auto& o : orients)
            boxes.push_back(Box{x, y, z, std::get<0>(o), std::get<1>(o), std::get<2>(o), 0});
    auto col24 = [&](const Box& b) -> int {
      if (b.dz == c)
        return static_cast<int>(4 * emod(ediv(b.x, d), 2) + 2 * emod(ediv(b.y, d), 2) + emod(ediv(b.z, c), 2));
      if (b.dy == c)
        return 8 + static_cast<int>(4 * emod(ediv(b.x, d), 2) + 2 * emod(ediv(b.y, c), 2) + emod(ediv(b.z, d), 2));
      return 16 + static_cast<int>(4 * emod(ediv(b.x, c), 2) + 2 * emod(ediv(b.y, d), 2) + emod(ediv(b.z, d), 2));
    };
    for (size_t i = 0; i < boxes.size(); ++i) {
      int ci = col24(boxes[i]);
      require(ci >= 0 && ci < 24, "ANALYTICAL_COLORING_FAIL range 24");
      for (size_t j = i + 1; j < boxes.size(); ++j) {
        if (boxes_touch(boxes[i], boxes[j])) {
          require(ci != col24(boxes[j]), "ANALYTICAL_COLORING_FAIL in mode3 24-coloring");
          ++checked_edges;
        }
      }
    }
  }

  // 3. Infinite family King-graph 8-coloring for mode2 [2, 1, c], c = 1..5
  for (int64_t c = 1; c <= 5; ++c) {
    std::vector<Box> boxes;
    for (int64_t x = -3; x <= 4; ++x)
      for (int64_t y = -3; y <= 4; ++y)
        for (int64_t z = -c; z <= c; ++z) {
          boxes.push_back(Box{x, y, z, 2, 1, c, 0});
          boxes.push_back(Box{x, y, z, 1, 2, c, 0});
        }
    auto king_col = [&](const Box& b) -> int {
      int64_t ex = b.x, ey = b.y;
      if (emod(b.x + b.y, 2) != 0) {
        if (b.dx == 2) ex = b.x + 1;
        else ey = b.y + 1;
      }
      int64_t u = ediv(ex + ey, 2);
      int64_t v = ediv(ex - ey, 2);
      return static_cast<int>(4 * emod(u, 2) + 2 * emod(v, 2) + emod(ediv(b.z, c), 2));
    };
    for (size_t i = 0; i < boxes.size(); ++i) {
      int ci = king_col(boxes[i]);
      for (size_t j = i + 1; j < boxes.size(); ++j) {
        if (boxes_touch(boxes[i], boxes[j])) {
          require(ci != king_col(boxes[j]), "ANALYTICAL_COLORING_FAIL in kingColor21c c=" + std::to_string(c));
          ++checked_edges;
        }
      }
    }
  }

  // 4. FCC-3 8-fold 54-coloring for CC_1([2,2,2]) over [-2..3]^3
  {
    auto fcc3_idx = [](int64_t x, int64_t y, int64_t z) -> int {
      int64_t rx = emod(x, 3), ry = emod(y, 3), rz = emod(z, 3);
      int64_t par = emod(ediv(x, 3) + ediv(y, 3) + ediv(z, 3), 2);
      return static_cast<int>((((rx * 3 + ry) * 3 + rz) * 2) + par);
    };
    std::vector<Box> boxes;
    std::vector<std::array<int, 8>> csets;
    for (int64_t x = -2; x <= 3; ++x)
      for (int64_t y = -2; y <= 3; ++y)
        for (int64_t z = -2; z <= 3; ++z) {
          boxes.push_back(Box{x, y, z, 2, 2, 2, 0});
          std::array<int, 8> cs{};
          int k = 0;
          for (int bx = 0; bx <= 1; ++bx)
            for (int by = 0; by <= 1; ++by)
              for (int bz = 0; bz <= 1; ++bz) {
                int shift = (tamper == "corrupt_fcc3" && bx == 1 && by == 1 && bz == 1) ? 2 : bx;
                cs[k++] = fcc3_idx(x - shift, y - by, z - bz);
              }
          std::set<int> uniq(cs.begin(), cs.end());
          require(uniq.size() == 8, "FCC3_FAIL non-distinct 8-color set");
          csets.push_back(cs);
        }
    for (size_t i = 0; i < boxes.size(); ++i) {
      for (size_t j = i + 1; j < boxes.size(); ++j) {
        if (boxes_touch(boxes[i], boxes[j])) {
          for (int a : csets[i])
            for (int b : csets[j])
              require(a != b, "FCC3_FAIL overlapping color sets on touching [2,2,2] pair");
          ++checked_edges;
        }
      }
    }
  }

  // 5. All 7 closed-form CC_1([a,b,1]) upper-bound periodic colorings on finite test boxes
  {
    auto check_plate = [&](int64_t a, int64_t b, int k, int64_t xlo, int64_t xhi,
                           int64_t ylo, int64_t yhi, auto col_fn, const std::string& label) {
      std::vector<Box> boxes;
      for (int64_t x = xlo; x <= xhi; ++x)
        for (int64_t y = ylo; y <= yhi; ++y)
          for (int64_t z = -1; z <= 1; ++z)
            boxes.push_back(Box{x, y, z, a, b, 1, 0});
      std::vector<int> cols(boxes.size());
      for (size_t i = 0; i < boxes.size(); ++i) {
        cols[i] = col_fn(boxes[i].x, boxes[i].y, boxes[i].z);
        require(cols[i] >= 0 && cols[i] < k, "ANALYTICAL_COLORING_FAIL range in " + label);
      }
      for (size_t i = 0; i < boxes.size(); ++i) {
        for (size_t j = i + 1; j < boxes.size(); ++j) {
          if (boxes_touch(boxes[i], boxes[j])) {
            require(cols[i] != cols[j], "ANALYTICAL_COLORING_FAIL in " + label);
            ++checked_edges;
          }
        }
      }
    };

    check_plate(1, 1, 2, -2, 2, -2, 2,
                [](int64_t x, int64_t y, int64_t z) { return static_cast<int>(emod(x + y + z, 2)); },
                "plate_1_1_1");
    check_plate(2, 1, 3, -2, 4, -2, 2,
                [](int64_t x, int64_t y, int64_t z) {
                  return static_cast<int>(ediv(emod(x + 3 * emod(y, 2) + 3 * emod(z, 2), 6), 2));
                },
                "plate_2_1_1");
    for (int64_t a : {int64_t(3), int64_t(4)}) {
      check_plate(a, 1, 4, -3, 4, -2, 2,
                  [a](int64_t x, int64_t y, int64_t z) {
                    return static_cast<int>(2 * emod(ediv(x, a), 2) + emod(y + z, 2));
                  },
                  "plate_" + std::to_string(a) + "_1_1");
    }
    check_plate(2, 2, 5, -2, 4, -2, 4,
                [](int64_t x, int64_t y, int64_t z) {
                  if (emod(z, 2) == 0) {
                    return static_cast<int>(emod(ediv(emod(y, 10), 2) + 3 * ediv(emod(x, 10), 2), 5));
                  }
                  return static_cast<int>(emod(ediv(emod(y + 1, 10), 2) + 3 * ediv(emod(x + 1, 10), 2) + 3, 5));
                },
                "plate_2_2_1");
    for (int64_t a : {int64_t(3), int64_t(4)}) {
      check_plate(a, 2, 6, -3, 5, -2, 4,
                  [a](int64_t x, int64_t y, int64_t z) {
                    return static_cast<int>(ediv(emod(y + 6 * emod(ediv(x, a), 2) + 3 * emod(z, 2), 12), 2));
                  },
                  "plate_" + std::to_string(a) + "_2_1");
    }
    for (int64_t a : {int64_t(3), int64_t(4)}) {
      check_plate(a, 3, 7, -3, 5, -3, 5,
                  [a](int64_t x, int64_t y, int64_t z) {
                    return static_cast<int>(ediv(emod(y + 10 * emod(ediv(x, a), 2) + 5 * emod(z, 2), 21), 3));
                  },
                  "plate_" + std::to_string(a) + "_3_1");
    }
    for (int64_t a : {int64_t(4), int64_t(5)}) {
      check_plate(a, 4, 7, -4, 6, -4, 6,
                  [a](int64_t x, int64_t y, int64_t z) {
                    return static_cast<int>(ediv(emod(y + 14 * emod(ediv(x, a), 2) + 7 * emod(z, 2), 28), 4));
                  },
                  "plate_" + std::to_string(a) + "_4_1");
    }
    check_plate(5, 5, 8, -4, 6, -4, 6,
                [](int64_t x, int64_t y, int64_t z) {
                  return static_cast<int>(4 * emod(ediv(x, 5), 2) + 2 * emod(ediv(y, 5), 2) + emod(z, 2));
                },
                "plate_5_5_1");
  }

  return checked_edges;
}

}  // namespace

int main(int argc, char** argv) {
  std::string data_dir;
  std::string out_json;
  std::string emit_cnf_dir;
  std::string tamper;

  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "--data-dir" && i + 1 < argc) {
      data_dir = argv[++i];
    } else if (arg == "--out-json" && i + 1 < argc) {
      out_json = argv[++i];
    } else if (arg == "--emit-cnf-dir" && i + 1 < argc) {
      emit_cnf_dir = argv[++i];
    } else if (arg == "--tamper" && i + 1 < argc) {
      tamper = argv[++i];
    } else {
      fail("Unknown or incomplete argument: " + arg);
    }
  }
  require(!data_dir.empty(), "Missing required --data-dir");
  if (!tamper.empty()) {
    static const std::set<std::string> valid_tampers = {
        "overlap_box", "wrong_dims", "rotate_mode1", "bad_6color",
        "bad_color_range", "bad_clique", "corrupt_2adic", "corrupt_fcc3",
        "corrupt_critical_model"};
    require(valid_tampers.find(tamper) != valid_tampers.end(), "UNKNOWN_TAMPER: " + tamper);
  }

  std::vector<WitnessReport> witnesses;
  witnesses.push_back(verify_witness(
      "witness_4_2_1_m1_142", data_dir + "/witness_4_2_1_m1_142.txt",
      4, 2, 1, 142, 672, tamper, emit_cnf_dir));
  witnesses.push_back(verify_witness(
      "witness_3_3_1_m1_119", data_dir + "/witness_3_3_1_m1_119.txt",
      3, 3, 1, 119, 541, tamper, emit_cnf_dir));

  std::vector<ObstructionSpec> specs = {
      {"OBS_CC1_311_5x2x2_k3", 3, 1, 1, 1, 5, 2, 2, 3, false},
      {"OBS_CC1_221_4x4x2_k4", 2, 2, 1, 1, 4, 4, 2, 4, false},
      {"OBS_CC1_321_6x4x2_k5", 3, 2, 1, 1, 6, 4, 2, 5, false},
      {"OBS_CC1_331_6x6x2_k6", 3, 3, 1, 1, 6, 6, 2, 6, true},
      {"OBS_CC1_431_8x6x2_k6", 4, 3, 1, 1, 8, 6, 2, 6, true},
      {"OBS_CC1_551_10x10x2_k7", 5, 5, 1, 1, 10, 10, 2, 7, true},
      {"OBS_CC2_311_4x4x2_k5", 3, 1, 1, 2, 4, 4, 2, 5, false},
      {"OBS_CC2_212_4x4x4_k6", 2, 1, 2, 2, 4, 4, 4, 6, true},
  };
  std::vector<ObstructionReport> obs_reports;
  for (const auto& sp : specs) {
    obs_reports.push_back(verify_obstruction(sp, tamper, emit_cnf_dir));
  }

  int64_t analytical_edges = verify_analytical_boxes(tamper);

  std::ostringstream js;
  js << "{\n";
  js << "  \"verifier\": \"cpp17_exact_cuboids\",\n";
  js << "  \"analytical_box_edges_checked\": " << analytical_edges << ",\n";
  js << "  \"witnesses\": [\n";
  for (size_t i = 0; i < witnesses.size(); ++i) {
    const auto& w = witnesses[i];
    js << "    {\n";
    js << "      \"name\": \"" << w.name << "\",\n";
    js << "      \"dims\": [" << w.a << ", " << w.b << ", " << w.c << "],\n";
    js << "      \"vertices\": " << w.vertices << ",\n";
    js << "      \"edges\": " << w.edges << ",\n";
    js << "      \"max_clique\": " << w.max_clique << ",\n";
    js << "      \"k_unsat\": " << w.k_unsat << ",\n";
    js << "      \"pure_cnf\": " << (w.pure_cnf ? "true" : "false") << ",\n";
    js << "      \"cnf_vars\": " << w.cnf_vars << ",\n";
    js << "      \"cnf_clauses\": " << w.cnf_clauses << ",\n";
    js << "      \"cnf_sha256\": \"" << w.cnf_sha256 << "\",\n";
    js << "      \"vertex_critical_deletions_verified\": " << w.vertex_critical_deletions_verified << "\n";
    js << "    }" << (i + 1 < witnesses.size() ? "," : "") << "\n";
  }
  js << "  ],\n";
  js << "  \"obstructions\": [\n";
  for (size_t i = 0; i < obs_reports.size(); ++i) {
    const auto& o = obs_reports[i];
    js << "    {\n";
    js << "      \"name\": \"" << o.name << "\",\n";
    js << "      \"dims\": [" << o.a << ", " << o.b << ", " << o.c << "],\n";
    js << "      \"mode\": " << o.mode << ",\n";
    js << "      \"box\": [" << o.Bx << ", " << o.By << ", " << o.Bz << "],\n";
    js << "      \"vertices\": " << o.vertices << ",\n";
    js << "      \"edges\": " << o.edges << ",\n";
    js << "      \"k_unsat\": " << o.k_unsat << ",\n";
    js << "      \"pure_cnf\": " << (o.pure_cnf ? "true" : "false") << ",\n";
    js << "      \"clique_size\": " << o.clique_size << ",\n";
    js << "      \"clique_verts\": [";
    for (size_t j = 0; j < o.clique_verts.size(); ++j) {
      if (j > 0) js << ", ";
      js << o.clique_verts[j];
    }
    js << "],\n";
    js << "      \"cnf_vars\": " << o.cnf_vars << ",\n";
    js << "      \"cnf_clauses\": " << o.cnf_clauses << ",\n";
    js << "      \"cnf_sha256\": \"" << o.cnf_sha256 << "\"\n";
    js << "    }" << (i + 1 < obs_reports.size() ? "," : "") << "\n";
  }
  js << "  ]\n";
  js << "}\n";

  if (!out_json.empty()) {
    std::ofstream ofs(out_json, std::ios::binary);
    require(static_cast<bool>(ofs), "Cannot write output JSON: " + out_json);
    ofs << js.str();
  } else {
    std::cout << js.str();
  }
  return 0;
}
