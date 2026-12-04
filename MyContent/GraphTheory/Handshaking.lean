import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import MyContent.GraphLemmas
import MyContent.GraphTheory.Graphs
import MyContent.GraphTheory.SimpleGraphs
import MyContent.GraphTheory.Degree
import MyContent.GraphTheory.Connectivity
import MyContent.GraphTheory.Bipartition
import MyContent.GraphTheory.Isomorphism
import MyContent.GraphTheory.Distance
import MyContent.GraphTheory.Trees
import MyContent.GraphTheory.Euler
import MyContent.GraphTheory.Counting
import MyContent.GraphTheory.Coloring
import MyContent.GraphTheory.SpecialGraphs
import MyContent.GraphTheory.Invariants
/-! @section The Handshaking Theorem -/

namespace GraphTheory

open Finset

/-!
@concept finite_sums
@title Finite Sums
@kind definition
The finite sets section counted with images, unions and swaps. To prove the handshaking theorem we
must also add the degrees of all the vertices, a sum over a finite set. We write `∑ k ∈ s, f k` for
the sum of `f k` over the elements `k` of a finite set `s`, and `∑ v, f v` when `v` runs over a
whole type such as `Fin n`. A count is a sum of ones and zeros: 1 for each element with the
property, 0 for each without. In the figure, the value under each number below 6 is 1 if the number
is even and 0 if it is odd; the values add up to 3, the count of the even numbers.
```tikz The numbers 0 to 5 in a row, and under them the values 1, 0, 1, 0, 1, 0.
\begin{tikzpicture}
\foreach \k/\b in {0/1, 1/0, 2/1, 3/0, 4/1, 5/0} {
  \node at (\k, 0.6) {\k}; \node at (\k, 0) {\b}; }
\draw (-0.4, 0.3) -- (5.4, 0.3); \end{tikzpicture}
```
-/

/--
@problem sum_indicator_evens
@title The Even Numbers as a Sum
@concept finite_sums
@difficulty easy
@preamble
Mathlib turns the count of a filter into a sum of ones and zeros:
```lean
#check Finset.card_filter  -- #(s.filter p) = ∑ a ∈ s, if p a then 1 else 0
```
`evensBelow n` is `(range n).filter (fun k => k % 2 = 0)`, from the degree section, and the
finite sets section counted it in `card_evensBelow`.
@description
Show that the sum, over the numbers below `2 * n`, of 1 for each even number and 0 for each odd
one is n.
-/
theorem sum_indicator_evens (n : ℕ) :
    ∑ k ∈ range (2 * n), (if k % 2 = 0 then 1 else 0) = n := by
  rw [← card_filter]
  exact card_evensBelow n

/--
@problem card_evens_add_odds
@title The Even and the Odd Numbers Below 2n
@concept finite_sums
@difficulty easy
@preamble
A proof of `a = c` through `b` is a *chain*: `a = b`, then `b = c`, each with its reason. We
write it with `calc`, one step to a line, `_` standing for the right side of the line before:
```lean
example (a b : ℕ) (ha : a = 2) (hb : b = 3) : a + b = 5 := by
  calc a + b = 2 + b := by rw [ha]
    _ = 2 + 3 := by rw [hb]
    _ = 5 := by omega
```
A step whose reason is a theorem may give it as a term, after `:=`, in place of `by`. From the
finite sets section, `oddsBelow n` holds the odd numbers below `n`, and
`card_range_eq_card_evensBelow_add_card_oddsBelow` counts the numbers below `n` in two parts;
`card_range n` counts them all.
@description
Take two sums over the numbers below `2 * n`: the first has 1 for each even number and 0 for each
odd one, the second the reverse. Show, with a `calc` chain, that they add up to `2 * n`.
-/
theorem sum_indicator_evens_add_odds (n : ℕ) :
    ∑ k ∈ range (2 * n), (if k % 2 = 0 then 1 else 0) +
      ∑ k ∈ range (2 * n), (if k % 2 = 1 then 1 else 0) = 2 * n := by
  calc ∑ k ∈ range (2 * n), (if k % 2 = 0 then 1 else 0) +
        ∑ k ∈ range (2 * n), (if k % 2 = 1 then 1 else 0)
      = #(evensBelow (2 * n)) + #(oddsBelow (2 * n)) := by
        rw [evensBelow, oddsBelow, card_filter, card_filter]
    _ = #(range (2 * n)) := (card_range_eq_card_evensBelow_add_card_oddsBelow (2 * n)).symm
    _ = 2 * n := card_range (2 * n)

/--
@problem sum_adj_star_hub
@title A Degree as a Sum
@concept finite_sums
@kind example
@difficulty easy
@preamble
A neighborhood is a filter of `univ`, so a degree is a sum of ones and zeros too: 1 for each
vertex adjacent to `u`, 0 for each other. Here `u` is the hub of `star n`, of value 0, whose degree
your `card_neighborhood_star_hub` gave in the degree section.
@description
Show that the sum, over the vertices `w` of `star n`, of 1 where `u` is adjacent to `w` and 0
elsewhere, is n + 1.
-/
theorem sum_adj_star_hub (n : ℕ) (u : Fin (n + 2)) (hu : u.val = 0) :
    ∑ w, (if (star n).Adj u w then 1 else 0) = n + 1 := by
  rw [← card_filter]
  exact card_neighborhood_star_hub n u hu

/-!
@concept double_sums
@title Double Sums
@kind theorem
A sum over the pairs `(i, j)` of a grid can be taken row by row: first along each row `i`, over
`j`, then over the rows. The adjacent pairs of a graph are pairs of vertices, so a count of them
will be such a sum. In the figure, the pairs of `Fin 3`, `i` up and `j` across: three rows of
three pairs each.
```tikz A 3 by 3 grid of dots, rows i = 0, 1, 2 up the side, three dots to a row.
\begin{tikzpicture}[f/.style={circle, fill, inner sep=1.6pt}]
\foreach \i in {0, 1, 2} {
  \node at (-0.6, \i) {\i};
  \foreach \j in {0, 1, 2} \node[f] at (\j, \i) {}; }
\end{tikzpicture}
```
-/

/--
@problem sum_diagonal
@title The Diagonal of a Square
@concept double_sums
@difficulty easy
@preamble
Mathlib takes a sum over pairs row by row:
```lean
#check Fintype.sum_prod_type  -- ∑ q : α × β, f q = ∑ a, ∑ b, f (a, b)
```
@description
Show that the sum, over the pairs `(i, j)` of `Fin n`, of 1 where `i = j` and 0 elsewhere, is n.
-/
theorem sum_diagonal (n : ℕ) : ∑ q : Fin n × Fin n, (if q.1 = q.2 then 1 else 0) = n := by
  rw [Fintype.sum_prod_type]
  simp

/--
@problem card_le_pairs
@title Counting the Pairs with i ≤ j Row by Row
@concept double_sums
@kind example
@difficulty medium
@preamble
`rw` cannot rewrite inside `∑ i, …`, where `i` names each row in turn; `simp only` can.
@description
Show that the number of pairs `(i, j)` of `Fin n` with `i ≤ j` is the sum, over `i`, of the
number of `j` with `i ≤ j`.
-/
theorem card_le_pairs (n : ℕ) :
    #(univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2)) =
      ∑ i : Fin n, #(univ.filter (fun j => i ≤ j)) := by
  calc #(univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2))
      = ∑ q : Fin n × Fin n, if q.1 ≤ q.2 then 1 else 0 := by rw [card_filter]
    _ = ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then 1 else 0 := by rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin n, #(univ.filter (fun j => i ≤ j)) := by simp only [card_filter]

/-!
@concept edges_as_pairs
@title Edges as Pairs
@kind definition
The finite sets section split the ordered pairs of different elements into those above the diagonal
and their swaps. The adjacent pairs of a graph, the pairs `(u, v)` with `u` adjacent to `v`, split
the same way. Its *edges*, as pairs, are the adjacent pairs whose first vertex is the smaller: one
pair for each edge. For the path graph 0, 1, 2, take the grid of pairs with `u` up and `v` across,
the other way from the finite sets section's grid. The edges are filled, the other adjacent pairs
marked x, the pairs that are not adjacent left open:
```tikz The path 0, 1, 2 beside a grid of its pairs: edges filled, other adjacent pairs marked x.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt},
  f/.style={circle, fill, inner sep=1.6pt}, o/.style={circle, draw, inner sep=1.6pt}]
\node[v] (a) at (0, 1) {0}; \node[v] (b) at (1.2, 1) {1}; \node[v] (c) at (2.4, 1) {2};
\draw (a) -- (b) -- (c);
\foreach \x/\y in {4/0, 5/1, 6/2, 6/0, 4/2} \node[o] at (\x, \y) {};
\node[f] at (5, 0) {}; \node[f] at (6, 1) {};
\node at (4, 1) {x}; \node at (5, 2) {x};
\foreach \k in {0, 1, 2} { \node at (3.4, \k) {\k}; \node at (4 + \k, -0.6) {\k}; }
\end{tikzpicture}
```
-/

/--
@problem define_adj_pairs
@title The Adjacent Pairs
@concept edges_as_pairs
@difficulty easy
@preamble
The handshaking theorem counts the adjacent pairs of a graph, so we give their finite set a name.
As `neighborhood` was a filter of the vertices, this is a filter of `univ`; `p.1` and `p.2` are the
entries of a pair `p`.
@description
Define `adjPairs G`, the finite set of the pairs `(u, v)` of vertices of `G` with `u` adjacent to
`v`.
-/
def adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  univ.filter (fun p => G.Adj p.1 p.2)

/-!
@problem define_edges
@title The Edges as Pairs
@concept edges_as_pairs
@difficulty easy
@preamble
As in `adjPairs`, the condition is on `p.1` and `p.2`; `∧` joins two conditions.
@description
Define `edges G`, the finite set of the pairs `(u, v)` of vertices of `G` with `u` adjacent to `v`
and `u < v`.
-/

def edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)

/-- @spec -/
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin n × Fin n) :
    p ∈ edges G ↔ G.Adj p.1 p.2 ∧ p.1 < p.2 := by
  have hne : G.Adj p.1 p.2 → p.1 ≠ p.2 := fun h => h.ne
  grind [edges, adjPairs]

/-! @end -/

/--
@problem mem_edges_or_swap
@title An Adjacent Pair or Its Swap Is an Edge
@concept edges_as_pairs
@difficulty easy
@preamble
This is the parallel of `mem_above_or_swap`, from the finite sets section. Your `ne_of_adj`, through
`toGraph G`, says that adjacent vertices differ.
@description
Show that if `u` is adjacent to `v` in `G`, then `(u, v)` or `(v, u)` lies in `edges G`.
-/
theorem mem_edges_or_swap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n}
    (h : G.Adj u v) : (u, v) ∈ edges G ∨ (v, u) ∈ edges G := by
  rw [edges, mem_filter, mem_filter]
  have hne := (toGraph G).ne_of_adj h
  obtain hlt | hlt : u < v ∨ v < u := by omega
  · left
    exact ⟨mem_univ _, h, hlt⟩
  · right
    exact ⟨mem_univ _, h.symm, hlt⟩

/--
@problem edges_top
@title The Edges of a Complete Graph
@concept edges_as_pairs
@kind example
@difficulty medium
@preamble
In the complete graph `⊤` on `Fin n`, every two different vertices are adjacent:
`SimpleGraph.top_adj u v` is `⊤.Adj u v ↔ u ≠ v`, as in the simple graphs section. Lean finds
the instance `[DecidableRel ⊤.Adj]` by itself, as in `card_neighborhood_top`.
@description
Show that the edges of the complete graph on `Fin n` are the pairs of `above n`, from the finite
sets section.
-/
theorem edges_top (n : ℕ) : edges (⊤ : SimpleGraph (Fin n)) = above n := by
  ext ⟨a, b⟩
  rw [edges, above, mem_filter, mem_filter, SimpleGraph.top_adj]
  constructor
  · intro h
    exact ⟨mem_univ _, h.2.2⟩
  · intro h
    have hab : a ≠ b := by
      simp only at h
      omega
    exact ⟨mem_univ _, hab, h.2⟩

/-!
@concept handshaking
@title The Handshaking Theorem
@kind theorem
@goal
At a party, the numbers of hands the guests shook add up to twice the number of handshakes: each
handshake is counted by both its guests. For a graph, the degrees add up to twice the number of
edges. The degree section stated this theorem; here we prove it, by counting the adjacent pairs
twice: vertex by vertex, as a sum of degrees, and as the edges and their swaps. In `star 2` the
degrees, written beside the vertices, add up to 6, twice its three edges:
```tikz star 2: vertex 0 in the middle, degree 3, joined to 1, 2 and 3, each of degree 1.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v, label=below:{3}] (h) at (0, 0) {0};
\node[v, label=right:{1}] (l1) at (90:1.4) {1};
\node[v, label=left:{1}] (l2) at (210:1.4) {2}; \node[v, label=right:{1}] (l3) at (330:1.4) {3};
\draw (h) -- (l1) (h) -- (l2) (h) -- (l3); \end{tikzpicture}
```
-/

/--
@problem adj_pairs_subset
@title Every Adjacent Pair Is an Edge or a Swapped Edge
@concept handshaking
@difficulty medium
@preamble
This is the parallel of `offDiagonal_subset`, from the finite sets section; `mem_edges_or_swap` is
the parallel of the fact it used.
@description
Show that every adjacent pair of `G` is an edge or the swap of an edge.
-/
theorem adjPairs_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    adjPairs G ⊆ edges G ∪ (edges G).image Prod.swap := by
  intro ⟨u, v⟩ h
  rw [adjPairs, mem_filter] at h
  rw [mem_union, mem_image]
  obtain he | he := mem_edges_or_swap G h.2
  · left
    exact he
  · right
    exact ⟨(v, u), he, rfl⟩

/--
@problem edges_union_swap_subset_adj_pairs
@title Every Edge and Its Swap Is an Adjacent Pair
@concept handshaking
@difficulty easy
@preamble
With the last problem, this inclusion makes the two sets equal. It is the parallel of the second
inclusion in `offDiagonal_eq`, from the finite sets section.
@description
Show that every edge of `G`, and the swap of every edge, is an adjacent pair.
-/
theorem edges_union_swap_subset_adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edges G ∪ (edges G).image Prod.swap ⊆ adjPairs G := by
  intro ⟨u, v⟩ h
  rw [mem_union, mem_image] at h
  rw [adjPairs, mem_filter]
  obtain he | ⟨⟨x, y⟩, he, hs⟩ := h
  · rw [edges, mem_filter] at he
    exact ⟨mem_univ _, he.2.1⟩
  · rw [edges, mem_filter] at he
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at hs
    rw [← hs.1, ← hs.2]
    exact ⟨mem_univ _, he.2.1.symm⟩

/--
@problem card_adj_pairs
@title Counting the Adjacent Pairs Vertex by Vertex
@concept handshaking
@difficulty medium
@preamble
`card_le_pairs` counted the pairs `(i, j)` with `i ≤ j` row by row; here a row is a vertex.
@description
Show that the number of adjacent pairs of `G` is the sum of the degrees of its vertices.
-/
theorem card_adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    #(adjPairs G) = ∑ u, #(neighborhood G u) := by
  calc #(adjPairs G) = ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then 1 else 0 := by
        rw [adjPairs, card_filter]
    _ = ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by rw [Fintype.sum_prod_type]
    _ = ∑ u, #(neighborhood G u) := by simp only [neighborhood, card_filter]

/--
@problem disjoint_edges_swap
@title No Edge Is a Swapped Edge
@concept handshaking
@difficulty medium
@preamble
The finite sets section needed the same of `above n`, in `card_offDiagonal_eq_two_mul`;
`disjoint_left` states disjointness element by element.
@description
Show that `edges G` and its image under swapping are disjoint.
-/
theorem disjoint_edges_swap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Disjoint (edges G) ((edges G).image Prod.swap) := by
  rw [disjoint_left]
  intro p h1 h2
  rw [mem_image] at h2
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := h2
  rw [edges, mem_filter, Prod.swap_prod_mk] at h1
  rw [edges, mem_filter] at hxy
  simp only at h1 hxy
  omega

/--
@problem handshake
@title The Handshaking Theorem
@concept handshaking
@difficulty hard
@preamble
This is the theorem of the section; the four problems before it are its lemmas. From the finite
sets section, `Finset.Subset.antisymm` makes two inclusions an equality, `Prod.swap_injective`
says that swapping is injective, and `card_union_of_disjoint` and `card_image_of_injective` count
a disjoint union and an image.
@description
Show that the degrees of the vertices of `G` add up to twice the number of its edges.
-/
theorem handshake {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v, #(neighborhood G v) = 2 * #(edges G) := by
  calc ∑ v, #(neighborhood G v) = #(adjPairs G) := (card_adjPairs G).symm
    _ = #(edges G ∪ (edges G).image Prod.swap) := by
        rw [Subset.antisymm (adjPairs_subset G) (edges_union_swap_subset_adjPairs G)]
    _ = #(edges G) + #((edges G).image Prod.swap) :=
        card_union_of_disjoint (disjoint_edges_swap G)
    _ = 2 * #(edges G) := by
        rw [card_image_of_injective _ Prod.swap_injective]
        omega

end GraphTheory
