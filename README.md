# Linear extremal average degree for hypercube subdivisions

[![Palomar Verified (PALOMAR-2026-12-18-000091)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000091](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25031498](https://doi.org/10.5281/zenodo.25031498)  
**Source Problem:** [arXiv:2401.15403](https://arxiv.org/abs/2401.15403)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25031498)

We answer Problem D of Kim, Liu, Tang, Wang, Yang, and Yang (J. Combin. Theory Ser. B 177 (2026), 67–104) in the negative: no function q(d) = o(d 2^d) guarantees a subdivision of the d-dimensional hypercube Q_d in every graph of average degree at least q(d). More generally, for every integer r ≥ 1 and every finite simple graph H on h ≥ 3 vertices with m = e(H) edges satisfying h^(3h) ≤ 2^(2rm), we construct a simple bipartite TH-free graph G on at most max(h − 1, ⌊m/3⌋) vertices with average degree d(G) ≥ 2^(−(r+5)) e(H), and extend this to every vertex count N ≥ |V(G)| with d(G_N) > 2^(−(r+6)) e(H) whenever H is connected. Specializing to H = Q_d with r = 3 gives bipartite TQ_d-free graphs with d(G_d) ≥ (1/512) d 2^d for all d ≥ 2, proving that the extremal average degree forcing a subdivision of Q_d is Θ(d 2^d), in contrast to Θ(2^d) for Q_d-minors. Specializing to r = ⌈3/γ⌉ extends Proposition 1.2 of Kim et al. from d(H) ≥ 128 log h to d(H) ≥ γ log₂ h for every constant γ > 0.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 3 Lean modules (903 lines total), including the 99-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (99 lines, SHA-256 `a662d416b44c3fdd…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KimLiu2401.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KimLiu2401.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `KimLiu2401.hypercube` | Q_d, the d-dimensional hypercube on {0, 1}^d |
| `KimLiu2401.avgDegree` | d(G) = 2e(G) / |V(G)|, the average degree of a finite graph G |
| `KimLiu2401.ContainsSubdivision` | TH ⊆ G, containment of a subdivision of H in G |
| `KimLiu2401.HypercubeSubdivisionProblem` | Problem D of Kim et al. (2026): existence of q(d) = o(d 2^d) forcing TQ_d |
| `KimLiu2401.exists_direct_edges_of_containsSubdivision` | Lemma 4: direct-edge lower bound |A_f(G)| ≥ e(H) − |V(G)| + |V(H)| |
| `KimLiu2401.exists_subdivision_free_graph` | Binomial-weighted Erdős–Rényi potential criterion yielding a TH-free graph with d(G) ≥ (p/2)(n − 1) |
| `KimLiu2401.exists_hypercube_subdivision_free` | Existence of a TQ_d-free graph with average degree at least (15/32768) d 2^d for all d ≥ 4 |
| `KimLiu2401.answer` | Negative verdict (false) for Problem D |
| `KimLiu2401.main_target` | Corollary 2 (disproof of Problem D): ¬ HypercubeSubdivisionProblem |

**Scope:** Formalizes the exact negative answer to Problem D (¬ HypercubeSubdivisionProblem, with answer := false): there is no function q : ℕ → ℝ with q(d) = o(d 2^d) such that for every d ∈ ℕ and every finite nonempty simple graph G on Fin n, avgDegree G ≥ q(d) implies ContainsSubdivision G (hypercube d). Verified using only standard axioms (propext, Classical.choice, Quot.sound).

**Mechanization boundary:** Formalized in Lean (standard axioms only): the hypercube edge count 2|E(Q_d)| = d 2^d, the space-constraint direct-edge lower bound for subdivisions (Lemma 4), the finite binomial-weighted potential criterion for subdivision-free graphs, the integer-power estimate for Q_d (d ≥ 4), the existence of TQ_d-free graphs with average degree at least (15/32768) d 2^d for all d ≥ 4, and the resulting disproof ¬ HypercubeSubdivisionProblem (KimLiu2401.main_target). Prose-only in RESEARCH_NOTE.pdf: the fixed-edge-count bipartite pigeonhole formulation (Lemma 5 and Theorem 1), the improved 1/512 constant and small cases d = 2, 3, the arbitrary-N connected-component extension, Corollary 3 for arbitrary γ > 0, and Remark 6 on the quantifier dependence in Theorem 1.4 and Corollary 1.5 of Kim et al.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-18-000091`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=3 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `a662d416b44c3fdd…`, `Defs.lean` `8a0cf5d30bda87d7…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942
cd kim-liu-2401-15403-pfdba8942
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KimLiu2401.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kim_liu_2401_15403_pfdba8942,
  author       = {Linh V. H. Le},
  title        = {Linear extremal average degree for hypercube subdivisions},
  year         = {2026},
  doi          = {10.5281/zenodo.25031498},
  url          = {https://doi.org/10.5281/zenodo.25031498}
}
```
