# Dense graphs with every edge in a triangle need no large book (Erdős Problem 80, part i)

[![CI](https://github.com/nyapicom/erdos80-books/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos80-books/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the negative answer to the question of Erdős and Rothschild, due to
Fox and Loh (*On a problem of Erdős and Rothschild on edges in triangles*, Combinatorica 32
(2012), 619–628, arXiv:1106.0290). Let `f c n` be the largest book size (the number of
triangles sharing one edge) forced on every graph with `n` vertices, at least `c n²` edges and
every edge in a triangle. Then

```text
¬ ∀ c ∈ (0, 1/2), ∃ ε > 0, for all large n, n ^ ε < f c n.
```

| Lean | Statement | Source |
|---|---|---|
| `Erdos80Books.erdos_80_parts_i` | the statement above | Fox, Loh (2012), Theorem 1.1 and Remark 2 |

The statement is `Erdos80.erdos_80.parts.i` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/80.lean),
with that repository's `SimpleGraph.trianglesContaining`, `Erdos80.bookNumber`,
`Erdos80.EveryEdgeInTriangle`, `Erdos80.Admissible` and `Erdos80.f` repeated in
`Challenge.lean` so that the statement depends on Mathlib only. `f c n` is the infimum of the
book numbers of the admissible graphs on `Fin n`.

## Files

- `Challenge.lean`: the definitions and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved.
- `Erdos80Books/Basic.lean`: the definitions, repeated for the proof development.
- `Erdos80Books/Counting.lean`: a second-moment identity for sums over a finite power and a count
  of integer points of small Euclidean norm.
- `Erdos80Books/Proof.lean`: the construction and its edge, triangle and book bounds.
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

It suffices to take `c = 1/12` and to show, for each `ε > 0`, that `f (1/12) n ≤ n ^ ε` for
arbitrarily large `n`. The construction is Fox and Loh's (§3) with Alon's blow-up (Remark 2),
made exact: the paper's Hoeffding bound and ball volumes are replaced by a second-moment count
and a generating-function count of lattice points, and the midpoint `(a + b)/2` by the sum
`a + b`.

1. **Books from common neighbours (`f_le_of_graph`).** A triangle through an edge `uv` is
   `{u, v, w}` with `w` a common neighbour, so the book number is at most the largest number of
   common neighbours of an edge, and a common neighbour for every edge puts every edge in a
   triangle. A graph on any finite type `V` is moved to `Fin (card V)`. So a graph on `V` with at
   least `c (card V)²` edges, a common neighbour for every edge and at most `B` common neighbours
   for every edge gives `f c (card V) ≤ B`.
2. **The graph (`G r d`).** For any `r` and `d` (the bounds below assume `r ≥ 2` and
   `d ≥ 64 r⁴`), let `A = B = Fin d → Fin r` and
   `C = Fin d → Fin (2r)`, and take the vertices `(A × Fin 2^d) ⊕ (B × Fin 2^d) ⊕ C`
   (`2^d` copies of each vector of `A` and `B`), `n = 3 (2r)^d` of them (`card_V`). Let `S` be
   the sum of `(u − v)²` over `u, v < r`. A pair `(a, b)` is *good* when
   `|4r² ‖a − b‖² − 4dS| ≤ r² d`, that is, `‖a − b‖²` is within `d/4` of its mean `dS/r²`.
   The edges are `(a, s)(b, t)`, `(a, s)(a + b)` and `(b, t)(a + b)` for good `(a, b)` and all
   copies `s, t`. Every edge has a common neighbour: `a + b` for an AB edge, `(b, 0)` for an AC
   edge and `(a, 0)` for a BC edge (`exists_common`).
3. **Many edges (`card_good_ge`, `card_edgeFinset_ge`).** With `g(u, v) = r²(u − v)² − S`,
   `∑ g = 0` and `|g| ≤ r⁴`. The identity `∑_{p : Fin d → Ω} (∑_i f(p_i))² = d |Ω|^(d−1) ∑ f²`
   for `∑ f = 0` (`sum_sq_sum_eq`) gives `∑_{a,b} (4r²‖a − b‖² − 4dS)² ≤ 16 d r^(2d+8)`. A bad
   pair contributes more than `(r² d)²`, so when `d ≥ 64 r⁴` at most a quarter of the
   `r^(2d)` pairs are bad. Each good pair and each two copies give a distinct AB edge, so
   `4 #E ≥ 3 · r^(2d) · 4^d = 3 (2r)^(2d)`, that is `#E ≥ n²/12`.
4. **Small books (`card_common_le`).** By the parallelogram law, if `‖p + y‖²`, `‖p − y‖²` and
   `‖p‖²` are all within `d/4` of the same value, then `‖y‖² ≤ d` (`nsq_le_of_three`). The common neighbours of an AB, AC or BC
   edge (based on the good pair `(a, b)`) all lie in C, B or A respectively. A copy `(a', s')` of
   A, a copy `(b', t')` of B and a vector `c` of C are mapped to `(a' − a, s')`, `(b' − b, t')`
   and `(c − a − b, 0)` (`emb`), which is injective on the common neighbours of each edge. The two
   good pairs that a common neighbour forms with the ends, together with `(a, b)`, give the
   parallelogram condition, so the vector has squared norm at most `d`. Integer vectors in a box with
   `‖w‖² ≤ d` number at most `2^d 3^d` (`card_lattice_le`, from `∑_k 2^(−k²) ≤ 3`), so every
   edge has at most `2^d 3^d 2^d = 12^d` common neighbours.
5. **The statement (`erdos_80_parts_i`).** Steps 1–4 give `f (1/12) (3 (2r)^d) ≤ 12^d` for
   `d ≥ 64 r⁴` (`f_le_twelve_pow`). Given `ε > 0`, take `r ≥ 2` with `(2r)^ε ≥ 12`; then
   `12^d ≤ ((2r)^d)^ε ≤ n^ε` with `n = 3 (2r)^d`, for every `d ≥ 64 r⁴`, so `n^ε < f (1/12) n`
   fails for arbitrarily large `n`.

Deviations from the paper (all internal to the proof): Fox and Loh obtain
`f_c(n) ≤ n^{O(1/log log n)}` for every `c < 1/4` with a probabilistic construction; this proof
needs only the negation of the statement, so it fixes `c = 1/12` and, for each `ε`, a fixed
alphabet size `r`, and needs no probability or asymptotics. The third part `C` is all of
`Fin d → Fin (2r)`, so it contains vectors that are not sums of good pairs and are isolated.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agent
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the loop of planning, delegating sections to
  subagents and checking, and the verification and review steps before submission. nyapicom
  decided to submit this result. nyapicom did not plan the proof or write the Lean code.
- **Claude Opus 5.5** (Anthropic), as an agent in Claude Code using Aquifer, chose the target by
  that rule, read the paper, planned the proof, wrote all Lean code and checked it.

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
