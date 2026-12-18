# Review guide: Linear extremal average degree for hypercube subdivisions

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000091](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25031498](https://doi.org/10.5281/zenodo.25031498)
- **Source problem:** [arXiv:2401.15403](https://arxiv.org/abs/2401.15403)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 99 | `a662d416b44c3fdd5ced60223bf0a0483d801fa180762556d0f8942c502b14ea` |
| [`Defs.lean`](Defs.lean) | 57 | `8a0cf5d30bda87d75864c842424533a3a6b679010d1336189e7b8f27b5f2e42e` |
| [`comparator.json`](comparator.json) | 15 | `8a8568c533e13117ec5bd6759004a2bec42802ee5a15e335222c47921c3afd0a` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `KimLiu2401.main_target`
- **Exported answer/definition(s):** `KimLiu2401.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace KimLiu2401

/-- The `d`-dimensional hypercube `Q_d` on vertex set `{0, 1}^d` (`Fin d → Bool`), where two
vertices are adjacent iff they differ in exactly one coordinate (`arXiv:2401.15403`, Section 1.3). -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := (Finset.univ.filter fun i : Fin d => x i ≠ y i).card = 1
  symm := ⟨fun _ _ h =>
    (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).trans h⟩
  loopless := ⟨fun _ h =>
    let ⟨_, hi⟩ := Finset.card_pos.mp (h.symm ▸ Nat.zero_lt_one)
    (Finset.mem_filter.mp hi).2 rfl⟩

/-- The average degree `d(G) = 2|E(G)| / |V(G)|` of a finite graph `G` on `Fin n`
(`arXiv:2401.15403`, Section 2.1). -/
noncomputable def avgDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel G.Adj
  (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ)

/-- A graph `G` contains a subdivision of `H` (denoted `TH ⊆ G` in `arXiv:2401.15403`,
Section 1, p. 1) if there is an injective map `f : W → V` of branch vertices and, for each
edge `{u, v}` of `H`, a simple path `P u v` in `G` between `f u` and `f v` (with
`P v u = (P u v).reverse`) whose internal vertices are disjoint from all branch vertices
and from the internal vertices of every path assigned to any other edge of `H`. -/
def ContainsSubdivision {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : W → V) (P : ∀ u v : W, H.Adj u v → G.Walk (f u) (f v)),
    Function.Injective f ∧
    (∀ u v (h : H.Adj u v), (P u v h).IsPath) ∧
    (∀ u v (h : H.Adj u v), P v u h.symm = (P u v h).reverse) ∧
    (∀ u v (h : H.Adj u v) (w : W), f w ∈ (P u v h).support → w = u ∨ w = v) ∧
    (∀ u₁ v₁ (h₁ : H.Adj u₁ v₁) u₂ v₂ (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ x ∈ (P u₁ v₁ h₁).support, x ∈ (P u₂ v₂ h₂).support →
        (x = f u₁ ∨ x = f v₁) ∧ (x = f u₂ ∨ x = f v₂))

/-- The open problem in Section 1.3 (Related work) of Kim, Liu, Tang, Wang, Yang, and Yang
(`arXiv:2401.15403`): does there exist `q(d) = o(d 2^d)` such that for every `d ∈ ℕ`, every
finite nonempty simple graph `G` with average degree at least `q(d)` contains a subdivision
of the `d`-dimensional hypercube `Q_d`? -/
def HypercubeSubdivisionProblem : Prop :=
  ∃ q : ℕ → ℝ,
    Asymptotics.IsLittleO Filter.atTop q (fun d : ℕ => (d : ℝ) * (2 : ℝ) ^ d) ∧
    ∀ d : ℕ, ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
      q d ≤ avgDegree G →
      ContainsSubdivision G (hypercube d)

/-- Anchor 1: for every `d : ℕ`, the `d`-dimensional hypercube `Q_d` is `d`-regular and satisfies
`2 * |E(Q_d)| = d * 2^d` (matching `e(Q_d) = d 2^{d-1}` and the sublinear threshold `o(d 2^d)`). -/
theorem sanity_hypercube_degree_and_edges (d : ℕ) :
    letI := Classical.decRel (hypercube d).Adj
    (∀ x : Fin d → Bool, (hypercube d).degree x = d) ∧
    2 * (hypercube d).edgeFinset.card = d * 2 ^ d := by
  sorry

/-- Anchor 2: the complete graph `K_4` on `Fin 4` and the complete bipartite graph `K_{3,3}` on
`Fin 6` both have average degree `3`. -/
theorem sanity_avgDegree_concrete :
    avgDegree (⊤ : SimpleGraph (Fin 4)) = 3 ∧
    (∃ G : SimpleGraph (Fin 6),
      (∀ u v : Fin 6, G.Adj u v ↔ (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val)) ∧
      avgDegree G = 3) := by
  sorry

/-- Anchor 3: the 5-cycle `C_5` on `Fin 5` has average degree `2` and contains a proper
subdivision of `Q_2` (`C_4`, with one edge subdivided once). -/
theorem sanity_c5_contains_subdivision_q2 :
    ∃ G : SimpleGraph (Fin 5),
      (∀ u v : Fin 5, G.Adj u v ↔ (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val) ∧
      avgDegree G = 2 ∧
      ContainsSubdivision G (hypercube 2) := by
  sorry

/-- Anchor 4: neither the triangle `K_3` on `Fin 3` nor the star `K_{1,5}` on `Fin 6` contains a
subdivision of `Q_2` (`C_4`), while every nonempty finite graph contains a subdivision of `Q_0`. -/
theorem sanity_subdivision_obstructions_and_base :
    ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 3)) (hypercube 2) ∧
    (∃ G : SimpleGraph (Fin 6),
      (∀ u v : Fin 6, G.Adj u v ↔ (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)) ∧
      ¬ ContainsSubdivision G (hypercube 2)) ∧
    (∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n), ContainsSubdivision G (hypercube 0)) := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then HypercubeSubdivisionProblem else ¬ HypercubeSubdivisionProblem := by
  sorry

end KimLiu2401
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Formalizes the exact negative answer to Problem D (¬ HypercubeSubdivisionProblem, with answer := false): there is no function q : ℕ → ℝ with q(d) = o(d 2^d) such that for every d ∈ ℕ and every finite nonempty simple graph G on Fin n, avgDegree G ≥ q(d) implies ContainsSubdivision G (hypercube d). Verified using only standard axioms (propext, Classical.choice, Quot.sound).
- **Mechanization boundary:** Formalized in Lean (standard axioms only): the hypercube edge count 2|E(Q_d)| = d 2^d, the space-constraint direct-edge lower bound for subdivisions (Lemma 4), the finite binomial-weighted potential criterion for subdivision-free graphs, the integer-power estimate for Q_d (d ≥ 4), the existence of TQ_d-free graphs with average degree at least (15/32768) d 2^d for all d ≥ 4, and the resulting disproof ¬ HypercubeSubdivisionProblem (KimLiu2401.main_target). Prose-only in RESEARCH_NOTE.pdf: the fixed-edge-count bipartite pigeonhole formulation (Lemma 5 and Theorem 1), the improved 1/512 constant and small cases d = 2, 3, the arbitrary-N connected-component extension, Corollary 3 for arbitrary γ > 0, and Remark 6 on the quantifier dependence in Theorem 1.4 and Corollary 1.5 of Kim et al.
- **Statement divergences from source paper:** The Lean development formalizes the exact target statement ¬ HypercubeSubdivisionProblem via the binomial-weighted Erdős–Rényi potential argument on SimpleGraph (Fin n) with n = d 2^(d−2), k = d 2^(d−2), and p = 1/256 for d ≥ 4 (proving exists_hypercube_subdivision_free with average degree at least (15/32768) d 2^d). The companion Research Note presents the streamlined fixed-edge-count bipartite pigeonhole formulation (Theorem 1 and Corollaries 2–3), which strengthens the constant to 1/512, constructs bipartite graphs directly for all d ≥ 2, extends to every vertex count N ≥ n(d), and establishes the general d(H) ≥ γ log₂ h barrier; those prose strengthenings are not separately formalized in Solution.lean.

## 3. Proof architecture and module map

Defs.lean defines hypercube d on (Fin d → Bool), avgDegree on SimpleGraph (Fin n), ContainsSubdivision via injective branch maps and internally disjoint paths, and the proposition HypercubeSubdivisionProblem. Solution.lean first proves the edge count of Q_d (Section 1) and the direct-edge lower bound exists_direct_edges_of_containsSubdivision (Section 2). Sections 3–4 establish finite binomial-weight identities over U.powerset and prove exists_subdivision_free_graph via the potential Φ(E) = |E| − |U| · 1_{TH ⊆ G}. Sections 5–6 prove the integer-power bound union_bound_nat for d ≥ 4, derive exists_hypercube_subdivision_free with constant 15/32768, and refute HypercubeSubdivisionProblem in main_target.

Total Lean source: **3 modules** (**903 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 99 | `hypercube` (L16), `avgDegree` (L26), `ContainsSubdivision` (L35), `HypercubeSubdivisionProblem` (L50), `sanity_hypercube_degree_and_edges` (L59), `sanity_avgDegree_concrete` (L67), +4 more |
| [`Defs.lean`](Defs.lean) | 57 | `hypercube` (L16), `avgDegree` (L26), `ContainsSubdivision` (L35), `HypercubeSubdivisionProblem` (L50) |
| [`Solution.lean`](Solution.lean) | 747 | Section 1: Hypercube Vertex and Edge Counts — `answer` (L726), `main_target` (L728) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=3 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-18-000091`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms KimLiu2401.main_target'
```
