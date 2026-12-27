// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Standalone zero-dependency C++17 LRAT proof checker.
// Verifies DIMACS CNF + text-mode LRAT proofs (both RUP/AT and RAT steps,
// clause deletions, exact clause-ID uniqueness, and derivation of the empty clause).
// Zero floats, zero bare asserts; all errors emit diagnostics to stderr and exit non-zero.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

constexpr int64_t kMaxNumVars = 10000000;

bool fail(const std::string& msg) {
  std::cerr << "LRAT_ERROR: " << msg << "\n";
  return false;
}

struct TokenReader {
  std::istream& in;
  explicit TokenReader(std::istream& is) : in(is) {}

  bool next_token(std::string& tok) {
    while (true) {
      int ch = in.peek();
      while (ch != EOF && std::isspace(static_cast<unsigned char>(ch))) {
        in.get();
        ch = in.peek();
      }
      if (ch == EOF) return false;
      if (ch == 'c') {
        std::string dummy;
        std::getline(in, dummy);
        continue;
      }
      in >> tok;
      return true;
    }
  }
};

bool parse_i64(const std::string& tok, int64_t& out) {
  if (tok.empty()) return false;
  size_t pos = 0;
  try {
    long long v = std::stoll(tok, &pos, 10);
    if (pos != tok.size()) return false;
    out = static_cast<int64_t>(v);
    return true;
  } catch (...) {
    return false;
  }
}

struct ClauseDB {
  int64_t num_vars = 0;
  int64_t num_orig_clauses = 0;
  std::unordered_map<int64_t, std::vector<int64_t>> clauses;
  int64_t max_id = 0;

  bool load_cnf(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) return fail("Cannot open CNF file: " + path);

    std::string line;
    bool got_header = false;
    while (std::getline(ifs, line)) {
      size_t i = 0;
      while (i < line.size() && std::isspace(static_cast<unsigned char>(line[i]))) ++i;
      if (i == line.size() || line[i] == 'c') continue;
      if (line[i] == 'p') {
        std::istringstream iss(line);
        std::string p_tok, fmt_tok;
        if (!(iss >> p_tok >> fmt_tok >> num_vars >> num_orig_clauses) ||
            p_tok != "p" || fmt_tok != "cnf" || num_vars < 0 || num_orig_clauses < 0) {
          return fail("Malformed CNF header: " + line);
        }
        if (num_vars > kMaxNumVars) {
          return fail("CNF num_vars exceeds safety bound (" + std::to_string(kMaxNumVars) + ")");
        }
        std::string extra;
        if (iss >> extra) return fail("Unexpected trailing token in CNF header: " + extra);
        got_header = true;
        break;
      }
      return fail("Expected CNF header before clauses: " + line);
    }
    if (!got_header) return fail("Missing CNF header p cnf");

    TokenReader tr(ifs);
    std::string tok;
    std::vector<int64_t> cur;
    int64_t cid = 0;
    while (tr.next_token(tok)) {
      int64_t lit = 0;
      if (!parse_i64(tok, lit)) return fail("Non-integer literal in CNF: " + tok);
      if (lit == 0) {
        ++cid;
        clauses.emplace(cid, cur);
        cur.clear();
      } else {
        if (lit == std::numeric_limits<int64_t>::min()) return fail("CNF literal overflow");
        int64_t v = lit > 0 ? lit : -lit;
        if (v > num_vars) return fail("CNF literal exceeds declared num_vars");
        cur.push_back(lit);
      }
    }
    if (!cur.empty()) return fail("Unterminated CNF clause at EOF (missing 0)");
    if (cid != num_orig_clauses) {
      return fail("CNF clause count mismatch: expected " + std::to_string(num_orig_clauses) +
                  ", got " + std::to_string(cid));
    }
    max_id = cid;
    return true;
  }
};

// Assignment value per variable: 0 = unassigned, 1 = true, -1 = false.
// Assigns literal `lit` to true; returns false if conflicting with existing assignment.
bool assign_true(std::vector<int8_t>& assign, std::vector<int64_t>& trail, int64_t lit) {
  int64_t v = lit > 0 ? lit : -lit;
  int8_t want = lit > 0 ? 1 : -1;
  if (assign[static_cast<size_t>(v)] == want) return true;
  if (assign[static_cast<size_t>(v)] == -want) return false;
  assign[static_cast<size_t>(v)] = want;
  trail.push_back(v);
  return true;
}

int8_t lit_val(const std::vector<int8_t>& assign, int64_t lit) {
  int64_t v = lit > 0 ? lit : -lit;
  int8_t av = assign[static_cast<size_t>(v)];
  return lit > 0 ? av : static_cast<int8_t>(-av);
}

void undo_trail(std::vector<int8_t>& assign, std::vector<int64_t>& trail, size_t mark) {
  while (trail.size() > mark) {
    assign[static_cast<size_t>(trail.back())] = 0;
    trail.pop_back();
  }
}

bool propagate_hints(
    const ClauseDB& db,
    std::vector<int8_t>& assign,
    std::vector<int64_t>& trail,
    const std::vector<int64_t>& hints,
    size_t start,
    size_t end,
    bool& conflict_reached,
    int64_t step_id) {
  conflict_reached = false;
  for (size_t idx = start; idx < end; ++idx) {
    int64_t hid = hints[idx];
    if (hid <= 0) return fail("Unexpected non-positive hint inside propagation block at step " + std::to_string(step_id));
    auto it = db.clauses.find(hid);
    if (it == db.clauses.end()) {
      return fail("Hint clause ID " + std::to_string(hid) + " not active at step " + std::to_string(step_id));
    }
    const auto& cl = it->second;
    int64_t unit_lit = 0;
    int unassigned_cnt = 0;
    bool already_sat = false;
    for (int64_t lit : cl) {
      int8_t val = lit_val(assign, lit);
      if (val == 1) {
        already_sat = true;
        break;
      }
      if (val == 0) {
        if (unassigned_cnt == 0) {
          unit_lit = lit;
          unassigned_cnt = 1;
        } else if (lit != unit_lit) {
          ++unassigned_cnt;
          break;
        }
      }
    }
    if (already_sat) {
      return fail("Hint clause " + std::to_string(hid) + " is already satisfied at step " + std::to_string(step_id));
    }
    if (unassigned_cnt > 1) {
      return fail("Hint clause " + std::to_string(hid) + " is not unit/conflict at step " + std::to_string(step_id));
    }
    if (unassigned_cnt == 0) {
      conflict_reached = true;
      return true;
    }
    // unassigned_cnt == 1 -> propagate unit_lit = true
    if (!assign_true(assign, trail, unit_lit)) {
      conflict_reached = true;
      return true;
    }
  }
  return true;
}

bool verify_lrat(ClauseDB& db, const std::string& lrat_path) {
  std::ifstream ifs(lrat_path);
  if (!ifs) return fail("Cannot open LRAT file: " + lrat_path);

  std::vector<int8_t> assign(static_cast<size_t>(db.num_vars) + 1, 0);
  std::vector<int64_t> trail;
  trail.reserve(static_cast<size_t>(db.num_vars) + 1);

  bool derived_empty = false;
  int64_t steps_added = 0;
  int64_t steps_deleted = 0;

  std::string line;
  int64_t line_no = 0;
  while (std::getline(ifs, line)) {
    ++line_no;
    std::istringstream iss(line);
    std::string tok;
    if (!(iss >> tok)) continue;
    if (tok == "c" || (!tok.empty() && tok[0] == 'c')) continue;

    int64_t step_id = 0;
    if (!parse_i64(tok, step_id) || step_id <= 0) {
      return fail("Invalid LRAT step ID on line " + std::to_string(line_no) + ": " + tok);
    }

    if (!(iss >> tok)) {
      return fail("Truncated LRAT line " + std::to_string(line_no));
    }

    if (tok == "d") {
      bool saw_zero = false;
      while (iss >> tok) {
        int64_t did = 0;
        if (!parse_i64(tok, did)) return fail("Invalid deletion ID on line " + std::to_string(line_no));
        if (did == 0) {
          saw_zero = true;
          break;
        }
        if (did <= 0) return fail("Non-positive deletion ID on line " + std::to_string(line_no));
        db.clauses.erase(did);
        ++steps_deleted;
      }
      if (!saw_zero) return fail("Deletion line missing terminating 0 on line " + std::to_string(line_no));
      std::string extra;
      if (iss >> extra) return fail("Unexpected trailing token after deletion 0 on line " + std::to_string(line_no));
      continue;
    }

    if (step_id <= db.max_id) {
      return fail("LRAT added clause ID not strictly increasing: " + std::to_string(step_id) +
                  " <= " + std::to_string(db.max_id));
    }

    // Parse clause literals up to first 0
    std::vector<int64_t> clause;
    bool clause_done = false;
    {
      int64_t lit = 0;
      if (!parse_i64(tok, lit)) return fail("Invalid literal on line " + std::to_string(line_no));
      if (lit == 0) {
        clause_done = true;
      } else {
        if (lit == std::numeric_limits<int64_t>::min()) return fail("LRAT literal overflow");
        int64_t v = lit > 0 ? lit : -lit;
        if (v > kMaxNumVars) return fail("LRAT variable ID exceeds safety bound");
        if (v > db.num_vars) {
          db.num_vars = v;
          assign.resize(static_cast<size_t>(db.num_vars) + 1, 0);
        }
        clause.push_back(lit);
      }
    }
    while (!clause_done) {
      if (!(iss >> tok)) return fail("Clause missing terminating 0 on line " + std::to_string(line_no));
      int64_t lit = 0;
      if (!parse_i64(tok, lit)) return fail("Invalid literal on line " + std::to_string(line_no));
      if (lit == 0) {
        clause_done = true;
      } else {
        if (lit == std::numeric_limits<int64_t>::min()) return fail("LRAT literal overflow");
        int64_t v = lit > 0 ? lit : -lit;
        if (v > kMaxNumVars) return fail("LRAT variable ID exceeds safety bound");
        if (v > db.num_vars) {
          db.num_vars = v;
          assign.resize(static_cast<size_t>(db.num_vars) + 1, 0);
        }
        clause.push_back(lit);
      }
    }

    // Parse hint list up to second 0
    std::vector<int64_t> hints;
    bool hints_done = false;
    while (iss >> tok) {
      int64_t h = 0;
      if (!parse_i64(tok, h)) return fail("Invalid hint on line " + std::to_string(line_no));
      if (h == 0) {
        hints_done = true;
        break;
      }
      if (h == std::numeric_limits<int64_t>::min()) {
        return fail("LRAT hint integer overflow on line " + std::to_string(line_no));
      }
      hints.push_back(h);
    }
    if (!hints_done) return fail("Hints missing terminating 0 on line " + std::to_string(line_no));
    std::string extra;
    if (iss >> extra) return fail("Unexpected trailing token after hints 0 on line " + std::to_string(line_no));

    // Verify clause via RUP/AT (or RAT if negative hints present)
    size_t base_mark = trail.size();
    bool tautology = false;
    for (int64_t lit : clause) {
      if (!assign_true(assign, trail, -lit)) {
        tautology = true;
        break;
      }
    }

    if (!tautology) {
      size_t first_neg = 0;
      while (first_neg < hints.size() && hints[first_neg] > 0) ++first_neg;

      bool rup_conflict = false;
      if (!propagate_hints(db, assign, trail, hints, 0, first_neg, rup_conflict, step_id)) {
        undo_trail(assign, trail, base_mark);
        return false;
      }

      if (!rup_conflict) {
        // Must be a RAT step (non-empty clause with pivot = clause[0])
        if (clause.empty()) {
          undo_trail(assign, trail, base_mark);
          return fail("Empty clause failed RUP check at step " + std::to_string(step_id));
        }
        // Allow empty-hint / zero-negative-hint RAT steps when all active clauses
        // containing -pivot are already satisfied under A0 (e.g., fresh-variable definitions).
        int64_t pivot = clause[0];
        int64_t neg_pivot = -pivot;
        std::unordered_map<int64_t, bool> covered_rat;

        size_t pos = first_neg;
        while (pos < hints.size()) {
          if (hints[pos] == std::numeric_limits<int64_t>::min()) {
            undo_trail(assign, trail, base_mark);
            return fail("LRAT hint integer overflow at step " + std::to_string(step_id));
          }
          int64_t rid = -hints[pos];
          if (rid <= 0) {
            undo_trail(assign, trail, base_mark);
            return fail("Expected negative RAT hint at step " + std::to_string(step_id));
          }
          size_t nxt = pos + 1;
          while (nxt < hints.size() && hints[nxt] > 0) ++nxt;

          auto it = db.clauses.find(rid);
          if (it == db.clauses.end()) {
            undo_trail(assign, trail, base_mark);
            return fail("RAT clause ID " + std::to_string(rid) + " not active at step " + std::to_string(step_id));
          }
          const auto& rcl = it->second;
          bool has_neg_pivot = (std::find(rcl.begin(), rcl.end(), neg_pivot) != rcl.end());
          if (!has_neg_pivot) {
            undo_trail(assign, trail, base_mark);
            return fail("RAT hint clause " + std::to_string(rid) + " lacks -pivot at step " + std::to_string(step_id));
          }
          size_t rat_mark = trail.size();
          bool rat_conflict = false;
          for (int64_t rlit : rcl) {
            if (rlit == neg_pivot) {
              continue;
            }
            if (!assign_true(assign, trail, -rlit)) {
              rat_conflict = true;
              break;
            }
          }
          if (!rat_conflict) {
            if (!propagate_hints(db, assign, trail, hints, pos + 1, nxt, rat_conflict, step_id)) {
              undo_trail(assign, trail, base_mark);
              return false;
            }
          }
          undo_trail(assign, trail, rat_mark);
          if (!rat_conflict) {
            undo_trail(assign, trail, base_mark);
            return fail("RAT check failed for clause " + std::to_string(rid) + " at step " + std::to_string(step_id));
          }
          covered_rat[rid] = true;
          pos = nxt;
        }

        // Verify ALL active clauses containing -pivot were either covered or already satisfied
        // on some literal OTHER than -pivot under A0 (since -pivot is always true under neg(C)).
        for (const auto& kv : db.clauses) {
          bool contains_np = false;
          bool sat_under_a0 = false;
          for (int64_t rlit : kv.second) {
            if (rlit == neg_pivot) {
              contains_np = true;
              continue;
            }
            if (lit_val(assign, rlit) == 1) sat_under_a0 = true;
          }
          if (contains_np && !sat_under_a0 && covered_rat.find(kv.first) == covered_rat.end()) {
            undo_trail(assign, trail, base_mark);
            if (first_neg == hints.size()) {
              return fail("Clause failed RUP/RAT check (no conflict reached; active clause " +
                          std::to_string(kv.first) + " contains -pivot) at step " + std::to_string(step_id));
            }
            return fail("RAT proof omitted active clause " + std::to_string(kv.first) +
                        " containing -pivot at step " + std::to_string(step_id));
          }
        }
      }
    }

    undo_trail(assign, trail, base_mark);
    db.clauses.emplace(step_id, clause);
    db.max_id = step_id;
    ++steps_added;

    if (clause.empty()) {
      derived_empty = true;
      break;
    }
  }

  if (!derived_empty) {
    return fail("LRAT proof reached EOF without deriving the empty clause");
  }
  std::cout << "LRAT_VERIFIED: orig_clauses=" << db.num_orig_clauses
            << " added=" << steps_added << " deleted=" << steps_deleted << "\n";
  return true;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "Usage: " << argv[0] << " <formula.cnf> <proof.lrat>\n";
    return 2;
  }
  ClauseDB db;
  if (!db.load_cnf(argv[1])) return 1;
  if (!verify_lrat(db, argv[2])) return 1;
  return 0;
}
