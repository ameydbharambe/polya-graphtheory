import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import MyContent.GraphLemmas
import MyContent.GraphTheory.Graphs
import MyContent.GraphTheory.SimpleGraphs
/-! @section Neighborhoods and Degree -/

namespace GraphTheory

open Finset

/-!
@concept finite_set
@title Finite Sets
@kind definition
A vertex's neighbors are best taken all at once, as a set, and to count them we want sets we can
count. A *finite set* is a collection of finitely many things, its *elements*, each counted once
and in no order. Its *size* is the number of its elements. The even numbers below 10 form the
finite set of 0, 2, 4, 6 and 8, of size 5:
```tikz Ten numbers 0 to 9 in a row, with the even ones circled.
\begin{tikzpicture}
\foreach \i in {0, ..., 9} \node (n\i) at (0.7*\i, 0) {\i};
\foreach \i in {0, 2, 4, 6, 8} \draw (n\i) circle (0.25); \end{tikzpicture}
```
A set `A` is a *subset* of a set `B` when every element of `A` is an element of `B`; we write
`A ⊆ B`. The even numbers below 10 are a subset of the numbers below 10. A subset is never larger
than the set it is taken from.
-/

/-!
@problem define_evens_below
@title The Even Numbers Below a Bound
@concept finite_set
@difficulty easy
@preamble
Mathlib's finite sets of elements of a type `α` have type `Finset α`. These names are in the
namespace `Finset`, which is open here: `range n` is `Finset.range n`. `range n` is the finite set
of the natural numbers below `n`, and `s.filter p` keeps the elements of `s` for which `p` holds,
with `p` written as a `fun`. `#(s)` is the size of `s`. Here are the numbers below `n` that are at
least 3:
```lean
def atLeastThreeBelow (n : ℕ) : Finset ℕ := (range n).filter (fun k => 3 ≤ k)

example : #(atLeastThreeBelow 10) = 7 := rfl

example (n : ℕ) : atLeastThreeBelow n ⊆ range n := by
  intro k hk
  rw [atLeastThreeBelow, mem_filter] at hk
  exact hk.1
```
A subset is proved by membership: `intro` takes an element of the smaller set.
`rw [atLeastThreeBelow]` unfolds the definition, as `simp only` does, and `mem_filter` says that
`k` is in `s.filter p` exactly when `k ∈ s` and `p k`.
@description
Define `evensBelow n`, the finite set of the numbers in `range n` that are even.
-/

def evensBelow (n : ℕ) : Finset ℕ := (range n).filter (fun k => k % 2 = 0)

/-- @spec -/
example (n k : ℕ) : k ∈ evensBelow n ↔ k < n ∧ k % 2 = 0 := by
  unfold evensBelow
  grind [Nat.dvd_iff_mod_eq_zero]

/-! @end -/

/--
@problem card_evens_below_le
@title A Bound on the Even Numbers
@concept finite_set
@difficulty easy
@preamble
Mathlib's theorem `card_le_card` says that a subset is never larger than the set it is taken
from, and `card_range` gives the size of `range n`. `#check` shows a theorem's statement; each
line below gives it after `--`:
```lean
#check card_le_card  -- s ⊆ t → #(s) ≤ #(t)
#check card_range    -- #(range n) = n
```
Lean prints `#(s)` as `#s`; in your solution, write `#(s)`, since a bare `#s` is not accepted.
@description
Show that `evensBelow n` has at most `n` elements.
-/
theorem card_evensBelow_le (n : ℕ) : #(evensBelow n) ≤ n := by
  have h : evensBelow n ⊆ range n := by
    intro k hk
    rw [evensBelow, mem_filter] at hk
    exact hk.1
  have h2 := card_le_card h
  rw [card_range] at h2
  exact h2

/-!
@concept neighborhood
@title Neighborhoods
@kind definition
In a network, what a machine can reach in one step is the set of machines it is linked to. The
*neighborhood* of a vertex `v` is the set of its neighbors, the vertices adjacent to it. On
finitely many vertices it is a finite set. Here the neighborhood of `v` is `a`, `b` and `c`. The
vertex `d` is adjacent to `c` only, so it is not in the neighborhood of `v`:
```tikz Dots v, a, b, c and d: v joined to a, b and c, and d joined only to c.
\begin{tikzpicture}[p/.style={circle, fill, inner sep=1.5pt}]
\node[p, label=above:v] (v) at (0, 0) {}; \node[p, label=below:a] (a) at (-1.2, -1) {};
\node[p, label=below:b] (b) at (0, -1.2) {}; \node[p, label=below:c] (c) at (1.2, -1) {};
\node[p, label=above:d] (d) at (2.4, -0.2) {};
\draw (v) -- (a) (v) -- (b) (v) -- (c) (c) -- (d); \end{tikzpicture}
```
In `path4`, the neighborhood of 0 is the set whose one element is 1, and the neighborhood of 1 is
the set of 0 and 2.
-/

/-!
@problem define_neighborhood
@title The Neighborhood of a Vertex
@concept neighborhood
@difficulty easy
@preamble
From here on, a graph is one of Mathlib's, `G : SimpleGraph (Fin n)`. `univ` is the finite set of
all the elements of a finite type: for `Fin n`, the numbers 0, …, n − 1.

For `filter` to keep the vertices adjacent to `v`, Lean must decide, for each `w`, whether
`G.Adj v w` holds. The argument `[DecidableRel G.Adj]` supplies that decision. Square brackets mark
an *instance*, an argument Lean finds by itself: you never pass it.
@description
Define `neighborhood G v`, the finite set of the neighbors of `v` in `G`.
-/

def neighborhood {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Finset (Fin n) :=
  univ.filter (fun w => G.Adj v w)

/-- @spec -/
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v w : Fin n) :
    w ∈ neighborhood G v ↔ G.Adj v w := by
  have hs : ∀ {a b : Fin n}, G.Adj a b → G.Adj b a := fun h => h.symm
  have hne : ∀ {a b : Fin n}, G.Adj a b → a ≠ b := fun h => h.ne
  unfold neighborhood
  grind [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet]

/-! @end -/

/--
@problem neighborhood_eq_neighbor_finset
@title Mathlib's Neighborhood
@concept neighborhood
@difficulty easy
@preamble
Mathlib's neighborhood of `v` is `G.neighborFinset v`, and its theorem
`SimpleGraph.neighborFinset_eq_filter` says what that is. Once `neighborhood G v` is shown equal
to it, Mathlib's theorems about neighborhoods hold of yours. Lean displays `univ.filter p` as
`{w | p w}`.
@description
Show that `neighborhood G v` is Mathlib's neighborhood `G.neighborFinset v`.
-/
theorem neighborhood_eq_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : neighborhood G v = G.neighborFinset v := by
  rw [neighborhood, SimpleGraph.neighborFinset_eq_filter]

/--
@problem neighborhood_subset_of_le
@title A Subgraph Has No New Neighbors
@concept neighborhood
@difficulty easy
@preamble
A subgraph has only edges of the larger graph, so a vertex has no neighbor in it that it lacks in
the larger graph. That one finite set is a subset of another is proved by membership, as for
`atLeastThreeBelow n`.
@description
Show that if `G` is a subgraph of `H`, then the neighborhood of `v` in `G` is a subset of its
neighborhood in `H`.
-/
theorem neighborhood_subset_of_le {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G ≤ H) (v : Fin n) : neighborhood G v ⊆ neighborhood H v := by
  intro w hw
  rw [neighborhood, mem_filter] at hw ⊢
  exact ⟨hw.1, h hw.2⟩

/--
@problem not_adj_of_neighborhood_eq
@title Vertices with the Same Neighbors Are Not Adjacent
@concept neighborhood
@difficulty medium
@preamble
Two vertices with the same neighborhood are never adjacent: two machines linked to exactly the same
machines are not linked to each other. `mem_univ v` proves `v ∈ univ`: every vertex is in
`univ`.
@description
Show that if `u` and `v` have the same neighborhood in `G`, they are not adjacent.
-/
theorem not_adj_of_neighborhood_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (h : neighborhood G u = neighborhood G v) : ¬ G.Adj u v := by
  intro huv
  have hv : v ∈ neighborhood G u := by
    rw [neighborhood, mem_filter]
    exact ⟨mem_univ v, huv⟩
  rw [h, neighborhood, mem_filter] at hv
  exact G.loopless.irrefl v hv.2

/-!
@concept degree
@title Degree
@kind definition
The *degree* of a vertex is the number of edges at it. In a simple graph each of these edges joins
it to a different neighbor, so the degree is the size of its neighborhood. In the
graph where `v` is joined to `a`, `b` and `c`, and `c` to `d`, the vertex `v` has degree 3, `c`
degree 2, and `a`, `b` and `d` degree 1. A vertex of degree 0 has no neighbors at all.

Degrees obey a counting law, the *handshaking theorem*: adding up the degrees of all the vertices
gives twice the number of edges. Each edge has two ends and adds one to the degree of each, so the
sum counts every edge twice. In `path4`, the degrees are 1, 2, 2 and 1, their sum is 6, and
`path4` has 3 edges:
```tikz Four circles 0 to 3 in a row, each joined to the next, its degree above it: 1, 2, 2, 1.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i/\d in {0/1, 1/2, 2/2, 3/1} \node[v, label=above:\d] (v\i) at (1.2*\i, 0) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3); \end{tikzpicture}
```
The name comes from a room of people shaking hands: the number of hands each person shook, added
over everyone, is twice the number of handshakes. We prove the theorem in a later section.
-/

/--
@problem neighborhood_subset_erase
@title No Vertex Is Its Own Neighbor
@concept degree
@difficulty medium
@preamble
To count the neighbors of `v`, we first put them inside a set whose size we know: all the
vertices but `v`. `s.erase a` is the finite set `s` without `a`, and `mem_erase` says that `b`
is in `s.erase a` exactly when `b ≠ a` and `b ∈ s`. For `h : G.Adj u v`, Mathlib proves
`h.symm : G.Adj v u`. Your `Graph.ne_of_adj` holds of `toGraph G` as well,
since Lean sees through `toGraph`: `(toGraph G).Adj u v` is `G.Adj u v`.
@description
Show that the neighborhood of `v` is a subset of `univ.erase v`, the set of all the vertices but
`v`.
-/
theorem neighborhood_subset_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : neighborhood G v ⊆ univ.erase v := by
  intro w hw
  rw [neighborhood, mem_filter] at hw
  rw [mem_erase]
  exact ⟨((toGraph G).ne_of_adj hw.2).symm, mem_univ w⟩

/--
@problem card_neighborhood_le
@title A Bound on the Degree
@concept degree
@difficulty medium
@preamble
A vertex can be adjacent only to the other vertices, so on `n` vertices its degree is at most
`n - 1`. The degree of `v` is `#(neighborhood G v)`; Mathlib writes it `G.degree v`. Two
counting theorems of Mathlib:
```lean
#check card_fin          -- #(univ : Finset (Fin n)) = n
#check card_erase_of_mem -- a ∈ s → #(s.erase a) = #(s) - 1
```
@description
Show that a vertex of a graph on `n` vertices has degree at most `n - 1`.
-/
theorem card_neighborhood_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : #(neighborhood G v) ≤ n - 1 := by
  have h := card_le_card (neighborhood_subset_erase G v)
  rw [card_erase_of_mem (mem_univ v), card_fin] at h
  exact h

/--
@problem card_neighborhood_top
@title The Complete Graph Attains the Bound
@concept degree
@difficulty medium
@preamble
In the complete graph every vertex is adjacent to all the others, so the bound of the last problem
is attained. Lean finds the instance `[DecidableRel ⊤.Adj]` by itself.
@description
Show that in Mathlib's complete graph `⊤` on `n` vertices every vertex has degree exactly
`n - 1`.
-/
theorem card_neighborhood_top {n : ℕ} (v : Fin n) : #(neighborhood ⊤ v) = n - 1 := by
  have h1 := card_neighborhood_le ⊤ v
  have hsub : univ.erase v ⊆ neighborhood ⊤ v := by
    intro w hw
    rw [mem_erase] at hw
    rw [neighborhood, mem_filter, SimpleGraph.top_adj]
    exact ⟨mem_univ w, hw.1.symm⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_fin] at h2
  omega

/-!
@problem star_leaf_neighbor
@title A Leaf of a Star Has Only the Hub as Neighbor
@concept degree
@kind example
@difficulty medium
@preamble
A *star* network has one hub linked to every other machine, and no other links, as a home
network has around its router. A vertex other than the hub is a *leaf*. `star n`, given below, is
the star on the vertices 0, …, n + 1 with hub 0: two vertices are adjacent when they differ and
one of them has value 0. Its instance lets Lean decide adjacency, as `neighborhood` requires.
Here is `star 3`, with hub 0 and leaves 1, 2, 3 and 4:
```tikz Circle 0 in the middle joined to circles 1, 2, 3 and 4 around it, with no other edges.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (h) at (0, 0) {0};
\foreach \i/\a in {1/45, 2/135, 3/225, 4/315} \node[v] (v\i) at (\a:1.4) {\i};
\draw (h) -- (v1) (h) -- (v2) (h) -- (v3) (h) -- (v4); \end{tikzpicture}
```
@description
Show that the only neighbor of a leaf `v` of `star n` is the hub: a vertex `w` is in the
neighborhood of `v` exactly when the value of `w` is 0.
-/

/-- @given -/
def star (n : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj i j := (i.val = 0 ∨ j.val = 0) ∧ i.val ≠ j.val
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance (n : ℕ) : DecidableRel (star n).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem mem_neighborhood_star_leaf {n : ℕ} {v : Fin (n + 2)} (hv : v.val ≠ 0) (w : Fin (n + 2)) :
    w ∈ neighborhood (star n) v ↔ w.val = 0 := by
  rw [neighborhood, mem_filter]
  simp only [star]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨mem_univ w, by omega⟩

/-! @end -/

/--
@problem card_neighborhood_star_hub
@title The Hub of a Star Has Degree n + 1
@concept degree
@kind example
@difficulty medium
@preamble
The hub of `star n` is linked to all the other n + 1 vertices, so it attains the bound of
`card_neighborhood_le`. Here the hub is a vertex `u` whose value is 0.
@description
Show that the hub of `star n` has degree n + 1.
-/
theorem card_neighborhood_star_hub (n : ℕ) (u : Fin (n + 2)) (hu : u.val = 0) :
    #(neighborhood (star n) u) = n + 1 := by
  have h1 := card_neighborhood_le (star n) u
  have hsub : univ.erase u ⊆ neighborhood (star n) u := by
    intro w hw
    rw [mem_erase] at hw
    rw [neighborhood, mem_filter]
    simp only [star]
    exact ⟨mem_univ w, by omega⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ u), card_fin] at h2
  omega

/--
@problem card_neighborhood_star_leaf
@title Every Leaf of a Star Has Degree 1
@concept degree
@kind example
@difficulty medium
@preamble
This problem draws on the whole section. Here `u` is the hub of the star, a vertex whose value is
0, and `v` is a leaf, a vertex whose value is not 0. A finite set with one element has size 1:
```lean
#check Finset.card_singleton  -- #({a}) = 1
#check Finset.mem_singleton  -- a ∈ {b} ↔ a = b
```
Two finite sets are equal when they have the same elements: `ext w` turns `s = t` into
`w ∈ s ↔ w ∈ t`, for an arbitrary `w`.
@description
Show that every leaf `v` of `star n` has degree 1.
-/
theorem card_neighborhood_star_leaf {n : ℕ} (u v : Fin (n + 2)) (hu : u.val = 0)
    (hv : v.val ≠ 0) : #(neighborhood (star n) v) = 1 := by
  have h : neighborhood (star n) v = {u} := by
    ext w
    rw [mem_neighborhood_star_leaf hv, mem_singleton]
    omega
  rw [h, card_singleton]

end GraphTheory
