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
