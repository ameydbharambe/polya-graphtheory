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
import MyContent.GraphTheory.Distance
/-! @section Trees -/

namespace GraphTheory

open Finset

/-!
@concept tree
@title Trees
@kind definition
A network that links every machine with no link to spare has no cycles: a link on a cycle could be
removed, and its two machines would still reach each other the other way round. A graph is
*acyclic* when no walk in it is a cycle, and a *tree* is a connected acyclic graph. Trees are
everywhere in computing: the folders of a file system, the calls of a recursive function, the
routes a message takes when it is broadcast. Here is a tree on six vertices:
```tikz Six circles: 0 joined to 1 and 2, 1 joined to 3 and 4, 2 joined to 5.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 0) {0}; \node[v] (v1) at (-1.2, -1) {1}; \node[v] (v2) at (1.2, -1) {2};
\node[v] (v3) at (-1.8, -2) {3}; \node[v] (v4) at (-0.6, -2) {4}; \node[v] (v5) at (1.2, -2) {5};
\draw (v0) -- (v1) (v0) -- (v2) (v1) -- (v3) (v1) -- (v4) (v2) -- (v5); \end{tikzpicture}
```
A tree on n vertices has n − 1 edges, as this one has five, and between two of its vertices exactly
one path runs. We state these facts without proving them; the first is proved by induction on the
number of vertices.
-/

/-!
@problem define_is_acyclic
@title Acyclic Graphs
@concept tree
@difficulty easy
@preamble
Mathlib writes `c.IsCycle` for a walk `c : G.Walk v v` that is a cycle, in the sense of the
connectivity section's table.
@description
Define `IsAcyclic G`: for every vertex `v`, no walk from `v` to `v` is a cycle. State it for every
`v` and every walk `c`, both explicit.
-/

def IsAcyclic {V : Type} (G : SimpleGraph V) : Prop := ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle

/-- @spec -/
example {V : Type} (G : SimpleGraph V) : IsAcyclic G ↔ ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle := by
  unfold IsAcyclic
  grind

/-! @end -/

/-!
@problem define_is_tree
@title Connected Acyclic Graphs
@concept tree
@difficulty easy
@preamble
`G.Connected` is Mathlib's connectedness, which you met in the connectivity section.
@description
Define `IsTree G`: `G` is connected and acyclic, in that order.
-/

def IsTree {V : Type} (G : SimpleGraph V) : Prop := G.Connected ∧ IsAcyclic G

/-- @spec -/
example {V : Type} (G : SimpleGraph V) : IsTree G ↔ G.Connected ∧ IsAcyclic G := by
  unfold IsTree
  grind

/-! @end -/

/--
@problem not_is_acyclic_of_triangle
@title A Graph with a Triangle Is Not Acyclic
@concept tree
@difficulty easy
@preamble
To show that a graph is not acyclic, one cycle is enough. Lean sees through `IsAcyclic G`, so a
proof of it can be applied to a vertex and a walk. Three vertices joined in a triangle make a
cycle: the walk from `a` to `b` to `c` and back to `a`. This subject's library proves it, and you
use the theorem without proving it:
```lean
theorem isCycle_triangle (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (SimpleGraph.Walk.cons hab (.cons hbc (.cons hca .nil))).IsCycle
```
@description
Show that a graph with three vertices joined in a triangle is not acyclic.
-/
theorem not_isAcyclic_of_triangle {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ IsAcyclic G := by
  intro h
  exact h a _ (isCycle_triangle hab hbc hca)

/--
@problem top_three_not_is_tree
@title The Triangle Is Not a Tree
@concept tree
@kind example
@difficulty easy
@preamble
Mathlib's complete graph `⊤` on three vertices is the triangle: three machines, each linked to the
other two. It is connected, and the link from any one machine to another can be spared.
@description
Show that `⊤` on the vertices of `Fin 3` is not a tree.
-/
theorem top_three_not_isTree : ¬ IsTree (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  exact not_isAcyclic_of_triangle (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) h.2

/--
@problem is_acyclic_of_le
@title A Subgraph of an Acyclic Graph Is Acyclic
@concept tree
@difficulty medium
@preamble
Removing links never creates a cycle. A walk in `G` is a walk in every graph that has all the edges
of `G`: for `h : G ≤ H` and a walk `c` in `G`, `c.mapLe h` is the same walk in `H`, and Mathlib
proves that it stays a cycle.
```lean
#check SimpleGraph.Walk.IsCycle.mapLe
  -- (h : G ≤ H) : c.IsCycle → (c.mapLe h).IsCycle
```
@description
Show that if `G` is a subgraph of `H` and `H` is acyclic, then `G` is acyclic.
-/
theorem IsAcyclic.of_le {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) (hH : IsAcyclic H) :
    IsAcyclic G := by
  intro v c hc
  exact hH v (c.mapLe hle) (hc.mapLe hle)

/--
@problem p4_is_tree
@title The Path Graph Is a Tree
@concept tree
@kind example
@difficulty medium
@preamble
A cycle cannot be ruled out by checking walks one at a time, since there are infinitely many. A
computer scientist rules it out with a *rank*, a number for each vertex, as a folder's depth below
the top folder of a file system. Suppose that every edge changes the rank by one, and that no
vertex has two neighbors of smaller rank. Then no walk is a cycle. This subject's library proves
it, and you use the theorem without proving it:
```lean
theorem noCycle_of_rank (f : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u)
    (hparent : ∀ v a b, G.Adj a v → G.Adj b v → f a < f v → f b < f v → a = b) :
    ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle
```
Your `P4.connected` gives the connected half of a tree.
@description
Show that the path graph `P4` is a tree.
-/
theorem P4.isTree : IsTree P4 := by
  have hac : IsAcyclic P4 := by
    apply noCycle_of_rank (fun v => v.val)
    · intro u v h
      simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at h
      omega
    · intro v a b ha hb hav hbv
      simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at ha hb
      omega
  exact ⟨P4.connected, hac⟩

/--
@problem star_is_tree
@title A Star Is a Tree
@concept tree
@kind example
@difficulty medium
@preamble
A star network is a tree: its hub links every machine, and no link can be spared.
@description
Show that `star n` is a tree.
-/
theorem star_isTree (n : ℕ) : IsTree (star n) := by
  have hac : IsAcyclic (star n) := by
    apply noCycle_of_rank (fun v => min v.val 1)
    · intro u v h
      simp only [star] at h ⊢
      omega
    · intro v a b ha hb hav hbv
      simp only [star] at ha hb hav hbv
      omega
  exact ⟨star_connected n, hac⟩

/-!
@concept spanning_tree
@title Spanning Trees
@kind definition
To keep every machine of a network reachable with as few links as possible, we use only the links
of a tree that reaches every machine. A *spanning tree* of a graph `G` is a
subgraph of `G` with all its vertices that is a tree. Every connected graph has one, and
breadth-first search builds one, the edges by which it first reaches each vertex. In the cycle graph
on four vertices, dropping any one edge leaves a spanning tree; the three thick edges are one:
```tikz The cycle graph on four vertices 0, 1, 2, 3 with the edges 0–1, 1–2, 2–3 thick and 3–0 thin.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 1.4) {0}; \node[v] (v1) at (1.4, 1.4) {1};
\node[v] (v2) at (1.4, 0) {2}; \node[v] (v3) at (0, 0) {3};
\draw[line width=1.6pt] (v0) -- (v1) -- (v2) -- (v3); \draw (v3) -- (v0); \end{tikzpicture}
```
-/

/-!
@problem define_is_spanning_tree
@title The Spanning Tree Relation
@concept spanning_tree
@difficulty easy
@preamble
A spanning tree `T` of `G` has the vertices of `G`, so both are `SimpleGraph V`, and `T ≤ G`
compares them.
@description
Define `IsSpanningTree T G`: `T` is a subgraph of `G` and `T` is a tree, in that order.
-/

def IsSpanningTree {V : Type} (T G : SimpleGraph V) : Prop := T ≤ G ∧ IsTree T

/-- @spec -/
example {V : Type} (T G : SimpleGraph V) : IsSpanningTree T G ↔ T ≤ G ∧ IsTree T := by
  unfold IsSpanningTree
  grind

/-! @end -/

/--
@problem p4_is_spanning_tree_cycle_one
@title The Path Graph Is a Spanning Tree of the Cycle Graph on Four Vertices
@concept spanning_tree
@kind example
@difficulty medium
@preamble
The cycle graph on four vertices, drawn in the introduction, is `cycle 1`, on the vertices of
`Fin 4`. Your theorem that `P4` is a tree is `P4.isTree`.
@description
Show that `P4` is a spanning tree of `cycle 1`.
-/
theorem P4.isSpanningTree_cycle_one : IsSpanningTree P4 (cycle 1) := by
  have hle : P4 ≤ cycle 1 := by
    intro u v h
    simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at h
    simp only [cycle]
    omega
  exact ⟨hle, P4.isTree⟩

/-!
@concept rooted_tree
@title Rooted Trees
@kind theorem
A tree with one vertex chosen as its *root* hangs down from it, as the folders of a file system hang
from the top folder. The *level* of a vertex is its distance from the root, and the *parent* of a
vertex other than the root is its one neighbor one level up. Rooted at 0, the tree of six vertices
has 0 on level 0, 1 and 2 on level 1, and 3, 4 and 5 on level 2:
```tikz The tree on six vertices rooted at 0, drawn in levels: 0; then 1 and 2; then 3, 4 and 5.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 0) {0}; \node[v] (v1) at (-1.2, -1) {1}; \node[v] (v2) at (1.2, -1) {2};
\node[v] (v3) at (-1.8, -2) {3}; \node[v] (v4) at (-0.6, -2) {4}; \node[v] (v5) at (1.2, -2) {5};
\draw (v0) -- (v1) (v0) -- (v2) (v1) -- (v3) (v1) -- (v4) (v2) -- (v5);
\node at (3, 0) {level 0}; \node at (3, -1) {level 1}; \node at (3, -2) {level 2};
\end{tikzpicture}
```
-/

/--
@problem star_dist_hub_leaf
@title Every Leaf of a Star Is on Level 1
@concept rooted_tree
@kind example
@difficulty easy
@preamble
Rooted at its hub, a star has two levels. Mathlib's `SimpleGraph.dist_eq_one_iff_adj`, from the
distance section, says that the distance is 1 exactly between adjacent vertices.
@description
Show that in `star n`, rooted at the hub `u`, every other vertex `v` is on level 1.
-/
theorem star_dist_hub_leaf {n : ℕ} (u v : Fin (n + 2)) (hu : u.val = 0) (hv : v.val ≠ 0) :
    (star n).dist u v = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj]
  simp only [star]
  omega

/-!
@concept directed_graph
@title Directed Graphs
@kind definition
@goal
A link from one web page to another runs one way: the second page need not link back. A *directed
graph* has arrows in place of edges, and an arrow from `u` to `v` says nothing of one from `v` to
`u`; an arrow may also run from a vertex to itself. The *in-degree* of a vertex is the number of
arrows into it, and its *out-degree* the number out of it. Here the arrows run from 0 to 1, from 1
to 2, from 2 to 0 and from 2 to itself, so vertex 2 has in-degree 2 and out-degree 2:
```tikz Three circles 0, 1, 2 with arrows 0 to 1, 1 to 2, 2 to 0, and a loop at 2.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}, >=stealth]
\node[v] (v0) at (0, 0) {0}; \node[v] (v1) at (1.6, 0) {1}; \node[v] (v2) at (0.8, -1.3) {2};
\draw[->] (v0) -- (v1); \draw[->] (v1) -- (v2); \draw[->] (v2) -- (v0);
\draw[->] (v2) to[loop below] (v2); \end{tikzpicture}
```
-/

/-!
@problem define_in_neighborhood
@title In-Neighborhoods
@concept directed_graph
@difficulty easy
@preamble
Your `Graph` held its adjacency relation together with two properties, symmetry and looplessness.
A directed graph, `Digraph V` below, keeps the relation and drops both. The vertices with an arrow
into `v` are its *in-neighbors*; there are as many as its in-degree. They form a finite set, as a
neighborhood did, with `univ.filter`. A neighborhood's vertices were `Fin n`. Here `V` is any type,
and `[Fintype V]` says that it is finite, so that `univ` is the finite set of all its elements.
`[DecidableRel D.Adj]` decides each arrow, as `[DecidableRel G.Adj]` decided each edge.
@description
Define `inNeighborhood D v`, the finite set of the vertices `u` with an arrow from `u` to `v`.
-/

/-- @given -/
structure Digraph (V : Type) where
  Adj : V → V → Prop

def inNeighborhood {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V := univ.filter (fun u => D.Adj u v)

/-- @spec -/
example {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    u ∈ inNeighborhood D v ↔ D.Adj u v := by
  simp [inNeighborhood]

/-! @end -/

/-!
@problem dpath_unique_in_neighbor
@title Every Vertex of the Directed Path Graph but the Root Has One In-Neighbor
@concept directed_graph
@kind example
@difficulty medium
@preamble
A rooted tree becomes a directed graph when each edge points away from the root, from parent
to child. `dpath n`, given below, does this to the path graph on the vertices 0, …, n rooted
at 0: an arrow runs from `i` to `j` when `j` is one more than `i`. Its instance, like
`star`'s, lets Lean decide the arrows. Here is `dpath 3`, on the four vertices 0 to 3:
```tikz Four circles 0, 1, 2, 3 in a row, with an arrow from each to the next.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}, >=stealth]
\node[v] (v0) at (0, 0) {0}; \node[v] (v1) at (1.4, 0) {1};
\node[v] (v2) at (2.8, 0) {2}; \node[v] (v3) at (4.2, 0) {3};
\draw[->] (v0) -- (v1); \draw[->] (v1) -- (v2); \draw[->] (v2) -- (v3); \end{tikzpicture}
```
@description
Show that every vertex `v` of `dpath n` other than the root has exactly one in-neighbor: some `u`
is an in-neighbor of `v`, and every in-neighbor of `v` is `u`. As for the hub of `star n`,
`omega` does not see the value of a vertex written `⟨k, h⟩`, so name the vertex first.
-/

/-- @given -/
def dpath (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj i j := i.val + 1 = j.val

/-- @given -/
instance (n : ℕ) : DecidableRel (dpath n).Adj := fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem dpath_exists_unique_inNeighbor {n : ℕ} (v : Fin (n + 1)) (hv : v.val ≠ 0) :
    ∃ u, u ∈ inNeighborhood (dpath n) v ∧ ∀ w ∈ inNeighborhood (dpath n) v, w = u := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1), u.val = v.val - 1 := ⟨⟨v.val - 1, by omega⟩, rfl⟩
  have hmem : u ∈ inNeighborhood (dpath n) v := by
    rw [inNeighborhood, mem_filter]
    simp only [dpath]
    exact ⟨mem_univ u, by omega⟩
  have huniq : ∀ w ∈ inNeighborhood (dpath n) v, w = u := by
    intro w hw
    rw [inNeighborhood, mem_filter] at hw
    simp only [dpath] at hw
    omega
  exact ⟨u, hmem, huniq⟩

/-! @end -/

end GraphTheory
