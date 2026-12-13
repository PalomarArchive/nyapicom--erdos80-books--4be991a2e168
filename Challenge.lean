module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 80 (Erdős–Rothschild, books): part (i)

Let `f c n` be the largest book size (the number of triangles sharing an edge) forced on every
graph with `n` vertices, at least `c n²` edges, and every edge in a triangle. The statement
says that there is a density `c ∈ (0, 1/2)` such that for every `ε > 0`,
`f c n ≤ n ^ ε` for arbitrarily large `n`
(Fox and Loh, *On a problem of Erdős and Rothschild on edges in triangles*, Combinatorica 32
(2012), 619–628; erdosproblems.com/80).

The statement is `Erdos80.erdos_80.parts.i` of google-deepmind/formal-conjectures, with that
repository's `SimpleGraph.trianglesContaining`, `Erdos80.bookNumber`,
`Erdos80.EveryEdgeInTriangle`, `Erdos80.Admissible` and `Erdos80.f` repeated below so that it
depends on Mathlib only.
-/

@[expose] public section

open Finset Filter

namespace SimpleGraph

open scoped Classical in
/-- The triangles of `G` containing the edge `uv`, that is, the `3`-cliques of `G` whose vertex
set contains both endpoints of `uv`. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)

end SimpleGraph

namespace Erdos80

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The size of the largest *book* in `G`: the greatest number of triangles sharing a single
edge. `Finset.sup` gives `0` on a graph with no edges, which is the right answer there. -/
noncomputable def bookNumber : ℕ :=
  G.edgeFinset.sup fun e => #(G.trianglesContaining e)

/-- Every edge of `G` lies in at least one triangle. -/
def EveryEdgeInTriangle : Prop :=
  ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty

/-- The graphs the problem quantifies over: `n` vertices, at least $cn^2$ edges, and every
edge in a triangle. -/
def Admissible (c : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  c * (n : ℝ) ^ 2 ≤ #G.edgeFinset ∧ EveryEdgeInTriangle G

open Classical in
/-- $f_c(n)$, the largest book size forced on every admissible graph, which is the least book
number among them.

`sInf` of the empty set is `0`, so `f c n = 0` when no graph on `n` vertices has $cn^2$ edges
at all. A simple graph has at most $n(n-1)/2$ edges, so that happens for every `n` once
$c \geq 1/2$. The statements below therefore restrict `c` to the feasible range; without that
they are false at, say, `c = 2` for reasons unrelated to the question. -/
noncomputable def f (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}

end Erdos80

namespace Erdos80Books

/-- Erdős Problem 80 (i): the answer is no. -/
theorem erdos_80_parts_i :
    ¬ ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < Erdos80.f c n := by
  sorry

end Erdos80Books
