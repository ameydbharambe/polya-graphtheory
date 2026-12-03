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
import MyContent.GraphTheory.Degree
import MyContent.GraphTheory.Connectivity
import MyContent.GraphTheory.Bipartition
import MyContent.GraphTheory.Isomorphism
/-! @section Distance -/

namespace GraphTheory

/-!
@concept distance
@title Distance
@kind theorem
The connectivity section asked whether a walk joins two vertices; here we ask how short one can be.
A message between two routers travels along links, and the fewest links it can take is the number of
hops between them. The *distance* between two vertices `u` and `v` is the least length of a walk
from `u` to `v`. In the cycle graph on six vertices drawn here, each vertex is labeled with its
distance from 0: the vertex opposite 0 is three steps away, whichever way round a walk goes.
```tikz The cycle graph on six vertices, labeled with their distances from 0: 0, 1, 2, 3, 2, 1.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v, label=above:0] (v0) at (90:1.3) {0}; \node[v, label=right:1] (v1) at (30:1.3) {1};
\node[v, label=right:2] (v2) at (-30:1.3) {2}; \node[v, label=below:3] (v3) at (-90:1.3) {3};
\node[v, label=left:2] (v4) at (-150:1.3) {4}; \node[v, label=left:1] (v5) at (150:1.3) {5};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v4) -- (v5) -- (v0); \end{tikzpicture}
```
When no walk goes from `u` to `v`, no length is least, and Mathlib sets the distance to 0. So a
distance of 0 means that `u = v` or that no walk goes from `u` to `v`. Breadth-first search finds
the distances from a vertex by exploring its neighbors, then theirs, layer by layer.
-/

/--
@problem dist_le_dist_add_one_of_adj
@title The Distance to a Neighbor
@concept distance
@difficulty medium
@preamble
A neighbor of a vertex at distance `k` from `u` is at distance at most `k + 1` from `u`. The
connectivity section joined two walks with `append`, and `length_append` added their lengths.

Mathlib writes the distance from `u` to `v` in `G` as `G.dist u v`. Two of its theorems connect it
with walks: every walk is at least as long as the distance, and when `v` can be reached from `u`,
some walk is exactly as long.
```lean
#check SimpleGraph.dist_le
  -- (p : G.Walk u v) : G.dist u v ≤ p.length
#check SimpleGraph.Reachable.exists_walk_length_eq_dist
  -- G.Reachable u v → ∃ p : G.Walk u v, p.length = G.dist u v
```
@description
Show that if `v` can be reached from `u` and `w` is adjacent to `v`, then the distance from `u` to
`w` is at most one more than the distance from `u` to `v`.
-/
theorem dist_le_dist_add_one_of_adj {V : Type} {G : SimpleGraph V} {u v w : V}
    (hr : G.Reachable u v) (h : G.Adj v w) : G.dist u w ≤ G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h1 := SimpleGraph.dist_le (p.append (.cons h .nil))
  rw [SimpleGraph.Walk.length_append] at h1
  simp at h1
  omega

/--
@problem two_edges_dist_not_triangle
@title Distance Without a Walk Can Break the Triangle Inequality
@concept distance
@difficulty medium
@preamble
A detour through a third vertex is never shorter than the direct way. In a connected graph, the
distance from `u` to `w` is at most the distance from `u` to `v` plus that from `v` to `w`. This is
the *triangle inequality*. Without connectedness, the convention of 0 can break it.
`twoEdges` has the edges 0–1 and 2–3 only; its instance lets `decide` prove an adjacency, and your
`twoEdges_component_zero_ne_two`, from the connectivity section, puts 0 and 2 in different
components. Two more theorems of Mathlib:
```lean
#check SimpleGraph.dist_eq_zero_of_not_reachable
  -- ¬ G.Reachable u v → G.dist u v = 0
#check SimpleGraph.dist_eq_one_iff_adj
  -- G.dist u v = 1 ↔ G.Adj u v
```
@description
Show that in `twoEdges` the distance from 0 to 1 is more than the distance from 0 to 2 plus the
distance from 2 to 1.
-/
theorem twoEdges_dist_not_triangle :
    twoEdges.dist 0 2 + twoEdges.dist 2 1 < twoEdges.dist 0 1 := by
  have h02 : ¬ twoEdges.Reachable 0 2 := fun h =>
    twoEdges_component_zero_ne_two (SimpleGraph.ConnectedComponent.eq.mpr h)
  have h01 : twoEdges.Reachable 0 1 := ⟨.cons (by decide : twoEdges.Adj 0 1) .nil⟩
  have h21 : ¬ twoEdges.Reachable 2 1 := fun h => h02 (h01.trans h.symm)
  rw [SimpleGraph.dist_eq_zero_of_not_reachable h02, SimpleGraph.dist_eq_zero_of_not_reachable h21,
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)]
  omega

/--
@problem cycle_two_dist_zero_three_le
@title The Short Way Round the Cycle Graph on Five Vertices
@concept distance
@kind example
@difficulty easy
@preamble
In the cycle graph on five vertices, `cycle 2` of the bipartite section, two walks run from 0 to 3,
one each way round, and they differ in length. A walk you build for `SimpleGraph.dist_le` goes
inside its parentheses, written with its type, `(… : (cycle 2).Walk 0 3)`, in a proof that
begins with `by`. A walk named first by `have` hides its length from the theorem.
@description
Show that the distance from 0 to 3 in `cycle 2` is at most 2.
-/
theorem cycle_two_dist_zero_three_le : (cycle 2).dist 0 3 ≤ 2 := by
  exact SimpleGraph.dist_le (.cons (by decide : (cycle 2).Adj 0 4)
    (.cons (by decide : (cycle 2).Adj 4 3) .nil) : (cycle 2).Walk 0 3)

/-!
@concept shortest_walks
@title Shortest Walks
@kind theorem
A walk from `u` to `v` whose length is the distance from `u` to `v` is a *shortest walk*: no walk
between them is shorter. To know a distance exactly takes two arguments. A walk of length `k` shows
that the distance is at most `k`, and one walk is enough. To show that the distance is at least
`k`, we need a statement about every walk: none is shorter than `k`. In the cycle graph on six
vertices, the walk 0, 5, 4, 3, drawn thick, is a shortest walk from 0 to 3: it takes three steps,
and the distance is 3.
```tikz The cycle graph on six vertices, 0 to 5, with the walk 0, 5, 4, 3 drawn thick.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (90:1.3) {0}; \node[v] (v1) at (30:1.3) {1}; \node[v] (v2) at (-30:1.3) {2};
\node[v] (v3) at (-90:1.3) {3}; \node[v] (v4) at (-150:1.3) {4}; \node[v] (v5) at (150:1.3) {5};
\draw (v0) -- (v1) -- (v2) -- (v3); \draw[line width=1.6pt] (v0) -- (v5) -- (v4) -- (v3);
\end{tikzpicture}
```
-/

/--
@problem p4_dist_zero_three_le
@title The Distance from 0 to 3 in the Path Graph Is at Most 3
@concept shortest_walks
@kind example
@difficulty easy
@preamble
The path graph `P4` joins 0 to 1, 1 to 2 and 2 to 3. We first bound the distance from 0 to 3 from
above.
@description
Show that the distance from 0 to 3 in `P4` is at most 3.
-/
theorem P4.dist_zero_three_le : P4.dist 0 3 ≤ 3 := by
  exact SimpleGraph.dist_le (.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2)
    (.cons (by decide : P4.Adj 2 3) .nil)) : P4.Walk 0 3)

/--
@problem exists_adj_adj_of_length_eq_two
@title A Walk of Two Steps Passes Through a Common Neighbor
@concept shortest_walks
@difficulty medium
@preamble
A walk of two steps stops once on the way, at a vertex adjacent to both of its ends. You met
`getVert`, `getVert_zero` and `adj_getVert_succ` with walks. One more theorem of Mathlib: after
all its steps a walk is at its end.
```lean
#check SimpleGraph.Walk.getVert_length  -- p.getVert p.length = v
```
@description
Show that a walk of length 2 from `u` to `v` passes through a vertex adjacent to both `u` and `v`.
-/
theorem exists_adj_adj_of_length_eq_two {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 2) : ∃ m, G.Adj u m ∧ G.Adj m v := by
  have h1 := p.adj_getVert_succ (by omega : 0 < p.length)
  have h2 := p.adj_getVert_succ (by omega : 1 < p.length)
  rw [p.getVert_zero] at h1
  have h3 : p.getVert 2 = v := by
    rw [← hp]
    exact p.getVert_length
  rw [h3] at h2
  exact ⟨p.getVert 1, h1, h2⟩

/--
@problem p4_three_le_length
@title No Walk from 0 to 3 in the Path Graph Is Shorter Than 3
@concept shortest_walks
@kind example
@difficulty medium
@preamble
Next comes the lower bound for the distance from 0 to 3 in `P4`. Mathlib proves that a walk of
length 1 is a single edge:
```lean
#check SimpleGraph.Walk.adj_of_length_eq_one  -- p.length = 1 → G.Adj u v
```
Your `exists_adj_adj_of_length_eq_two` is in the context, and `decide` settles a statement about
the adjacencies of `P4`, even one about every vertex, as in the connectivity section.
@description
Show that every walk from 0 to 3 in `P4` has length at least 3.
-/
theorem P4.three_le_length (p : P4.Walk 0 3) : 3 ≤ p.length := by
  obtain h | h | h | h : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ 3 ≤ p.length := by omega
  · have e := p.eq_of_length_eq_zero h
    exact absurd e (by decide)
  · have e := p.adj_of_length_eq_one h
    exact absurd e (by decide)
  · obtain ⟨m, h1, h2⟩ := exists_adj_adj_of_length_eq_two p h
    have hm : ∀ m, ¬ (P4.Adj 0 m ∧ P4.Adj m 3) := by decide
    exact absurd ⟨h1, h2⟩ (hm m)
  · exact h

/--
@problem p4_dist_zero_three
@title The Distance from 0 to 3 in the Path Graph
@concept shortest_walks
@kind example
@difficulty medium
@preamble
The two bounds together give the distance. In the connectivity section you showed that 3 can be
reached from 0 in `P4`, as `P4.reachable_zero_three`.
@description
Show that the distance from 0 to 3 in `P4` is 3.
-/
theorem P4.dist_zero_three : P4.dist 0 3 = 3 := by
  have h1 := P4.dist_zero_three_le
  obtain ⟨q, hq⟩ := P4.reachable_zero_three.exists_walk_length_eq_dist
  have h2 := P4.three_le_length q
  omega

/--
@problem cycle_two_dist_zero_two
@title The Distance from 0 to 2 in the Cycle Graph on Five Vertices
@concept shortest_walks
@kind example
@difficulty hard
@preamble
This problem draws on the whole section.
@description
Show that the distance from 0 to 2 in `cycle 2`, the cycle graph on five vertices, is 2.
-/
theorem cycle_two_dist_zero_two : (cycle 2).dist 0 2 = 2 := by
  have hle : (cycle 2).dist 0 2 ≤ 2 := by
    exact SimpleGraph.dist_le (.cons (by decide : (cycle 2).Adj 0 1)
      (.cons (by decide : (cycle 2).Adj 1 2) .nil) : (cycle 2).Walk 0 2)
  have hlen : ∀ p : (cycle 2).Walk 0 2, 2 ≤ p.length := by
    intro p
    obtain h | h | h : p.length = 0 ∨ p.length = 1 ∨ 2 ≤ p.length := by omega
    · exact absurd (p.eq_of_length_eq_zero h) (by decide)
    · exact absurd (p.adj_of_length_eq_one h) (by decide)
    · exact h
  have hr : (cycle 2).Reachable 0 2 :=
    ⟨.cons (by decide : (cycle 2).Adj 0 1) (.cons (by decide : (cycle 2).Adj 1 2) .nil)⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have := hlen q
  omega

end GraphTheory
