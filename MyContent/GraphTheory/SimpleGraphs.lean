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
/-! @section Simple Graphs in Mathlib -/

namespace GraphTheory

/-!
@concept mathlib_graph
@title Simple Graphs in Mathlib
@kind definition
Mathematicians who prove theorems in Lean share one library of them, Mathlib, and it defines
simple graphs too, as `SimpleGraph V`. The mathematics is the one you know: a type of vertices `V`
and an adjacency relation on it that is symmetric and loopless. Even the names of the fields are
yours: `Adj`, `symm` and `loopless`. Only the Lean differs, in how the two properties are stated.

Mathlib proves many theorems about its graphs. To use them on a graph of ours, we translate from
`Graph V` to `SimpleGraph V` and back. The translation `toSimpleGraph` turns a graph `G` on `V`
into the `SimpleGraph V` written `G.toSimpleGraph`. The translation `toGraph` turns
`S : SimpleGraph V` into a graph of ours, `toGraph S`. Neither changes which vertices are adjacent:
```tikz Graph V and SimpleGraph V, an arrow each way: toSimpleGraph from the first, toGraph back.
\begin{tikzpicture}
\node (a) at (0, 0) {Graph V}; \node (b) at (4.6, 0) {SimpleGraph V};
\draw[->] (a) to[bend left=25] node[above] {toSimpleGraph} (b);
\draw[->] (b) to[bend left=25] node[below] {toGraph} (a); \end{tikzpicture}
```
Mathlib has its own names for the graphs and the relation of the previous section. The complete
graph on `V` is `⊤`, a complement is marked by `ᶜ` after the graph, and
the subgraph relation is `≤`, read "is a subgraph of".
-/

/-!
@problem define_to_simple_graph
@title The Translation to Mathlib's Graphs
@concept mathlib_graph
@difficulty medium
@preamble
Mathlib's definition, leaving out what does not concern us here, reads:
```lean
structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : Std.Symm Adj
  loopless : Std.Irrefl Adj
```
Each property of a relation `r` on a type `α` is a structure of one field, from Lean's core,
declared with `class`:
```lean
class Std.Symm (r : α → α → Prop) : Prop where
  symm : ∀ a b, r a b → r b a
class Std.Irrefl (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
```
In `Std.Symm`, `a` and `b` are explicit, where your `symm` has them implicit.

An anonymous constructor builds a one-field structure from the field's value, as it builds a
conjunction from two proofs: `⟨fun a b h => …⟩` is a value of `Std.Symm Adj`.
@description
Define `G.toSimpleGraph`, the `SimpleGraph V` whose adjacency relation is `G.Adj`.
-/

def Graph.toSimpleGraph {V : Type} (G : Graph V) : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨fun v h => G.loopless v h⟩

/-- @spec -/
example {V : Type} (G : Graph V) (u v : V) : G.toSimpleGraph.Adj u v ↔ G.Adj u v := by
  have hs : ∀ {a b : V}, G.Adj a b → G.Adj b a := fun h => G.symm h
  grind [Graph.toSimpleGraph]

/-! @end -/

/--
@problem to_simple_graph_le_complete
@title Every Graph Is a Subgraph of the Complete Graph
@concept mathlib_graph
@difficulty easy
@preamble
Mathlib's `≤` is the subgraph relation of the previous section. Lean sees through the translation:
`G.toSimpleGraph.Adj u v` is `G.Adj u v`, so on translated graphs `≤` unfolds to the same
statement. It quantifies over the two vertices in braces of a third kind,
`∀ ⦃u v⦄, …`. These are implicit, but filled in only once the adjacency after them is given, so
`h : S ≤ T` applies as `h a` to `a : S.Adj u v`. Like the subgraph relation you defined, `≤` is
seen through by `intro`.
@description
Show that the translation of every graph on `V` is a subgraph of the translation of
`completeGraph V`.
-/
theorem Graph.toSimpleGraph_le_completeGraph {V : Type} (G : Graph V) :
    G.toSimpleGraph ≤ (completeGraph V).toSimpleGraph := by
  intro u v h
  exact G.ne_of_adj h

/--
@problem path4_compl_adj_zero
@title The Complement of the Path Graph in Mathlib
@concept mathlib_graph
@difficulty easy
@preamble
You found the neighbors of 0 in `path4` (`path4_adj_zero_iff`); its complement joins 0 to the
other vertices it was not joined to. Mathlib writes the complement of `S : SimpleGraph V` as `Sᶜ`,
and states its adjacency in a theorem:
```lean
example (S : SimpleGraph V) (u v : V) : Sᶜ.Adj u v ↔ u ≠ v ∧ ¬ S.Adj u v :=
  SimpleGraph.compl_adj S u v
```
Your `path4_adj_zero_iff` speaks of `path4.Adj`. `path4.toSimpleGraph.Adj 0 w` is the same
proposition by definition, but `rw` finds only what is written.
@description
Show that in the complement of `path4.toSimpleGraph`, the vertex 0 is adjacent to `w` exactly when
`w` is 2 or 3.
-/
theorem path4_compl_adj_zero (w : Fin 4) :
    path4.toSimpleGraphᶜ.Adj 0 w ↔ w = 2 ∨ w = 3 := by
  have h : path4.toSimpleGraph.Adj 0 w ↔ w = 1 := path4_adj_zero_iff w
  rw [SimpleGraph.compl_adj, h]
  omega

/-!
@problem define_to_graph
@title The Translation Back to Graphs
@concept mathlib_graph
@difficulty easy
@preamble
The way back lets the theorems you proved about your graphs, such as `Graph.ne_of_adj`, speak
about Mathlib's. A `SimpleGraph` keeps its two properties as values of the two classes in Mathlib's
definition. For `S : SimpleGraph V`, `S.symm` has type `Std.Symm S.Adj`, and `S.loopless` has type
`Std.Irrefl S.Adj`. A field of such a value is reached by dot notation once more. For
`hr : Std.Irrefl R`, `hr.irrefl` is its field, so `hr.irrefl a` proves `¬ R a a`.
@description
Define `toGraph S`, the graph whose adjacency relation is that of `S : SimpleGraph V`.
-/

def toGraph {V : Type} (S : SimpleGraph V) : Graph V where
  Adj := S.Adj
  symm h := S.symm.symm _ _ h
  loopless v h := S.loopless.irrefl v h

/-- @spec -/
example {V : Type} (S : SimpleGraph V) (u v : V) : (toGraph S).Adj u v ↔ S.Adj u v := by
  have hs : ∀ {a b : V}, S.Adj a b → S.Adj b a := fun h => h.symm
  grind [toGraph]

/-! @end -/

/--
@problem to_simple_graph_injective
@title The Translation Loses Nothing
@concept mathlib_graph
@difficulty medium
@preamble
Different graphs of ours stay different in Mathlib: the translation never sends two of them to
one `SimpleGraph`. Such a translation is called *injective*.

`cases` takes a structure apart into its fields, as it takes a conjunction apart. `cases` on an
equation between two values built from variables makes those variables equal, one by one.
`cases` sees through a definition, as `intro` does. Two proofs of one proposition are always
equal, so only the other fields matter. An element of
`Fin 4` is a value with a proof, and `Fin.mk a ha` is the one with value `a`:
```lean
example (a b : ℕ) (ha : a < 4) (hb : b < 4)
    (h : Fin.mk a ha = Fin.mk b hb) : a = b := by
  cases h
  rfl
```
@description
Show that two graphs with the same `SimpleGraph` are equal.
-/
theorem Graph.toSimpleGraph_injective {V : Type} {G H : Graph V}
    (h : G.toSimpleGraph = H.toSimpleGraph) : G = H := by
  cases G
  cases H
  cases h
  rfl

/--
@problem path4_ne_top
@title The Path Graph Is Not Complete
@concept mathlib_graph
@difficulty medium
@preamble
Two graphs on the same vertices differ when some two vertices are adjacent in one and not in the
other. Mathlib states the adjacency of its complete graph in a theorem:
`SimpleGraph.top_adj u v` is `⊤.Adj u v ↔ u ≠ v`.
@description
Show that `path4.toSimpleGraph` is not Mathlib's complete graph `⊤`.
-/
theorem path4_ne_top : path4.toSimpleGraph ≠ ⊤ := by
  intro h
  have h02 : path4.toSimpleGraph.Adj 0 2 := by
    rw [h, SimpleGraph.top_adj]
    omega
  simp only [Graph.toSimpleGraph, path4, SuccAdj] at h02
  omega

/--
@problem succ_graph_compl_triangle
@title The Complement of the Successor Graph Has a Triangle
@concept mathlib_graph
@kind example
@difficulty easy
@preamble
The successor graph has no triangle, but its complement has many: there, two numbers are
adjacent when they differ by more than one. Here is the complement on the numbers 0 to 4:
```tikz Five circles 0 to 4 on a pentagon, two joined when their numbers differ by more than one.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3, 4} \node[v] (v\i) at ({90 - 72*\i}:1.3) {\i};
\draw (v0) -- (v2) (v0) -- (v3) (v0) -- (v4) (v1) -- (v3) (v1) -- (v4) (v2) -- (v4);
\end{tikzpicture}
```
Mathlib's `SimpleGraph.compl_adj` states the adjacency of a complement.
@description
Show that 0, 2 and 4 form a triangle in the complement of `succGraph.toSimpleGraph`.
-/
theorem succGraph_compl_triangle :
    succGraph.toSimpleGraphᶜ.Adj 0 2 ∧ succGraph.toSimpleGraphᶜ.Adj 2 4 ∧
      succGraph.toSimpleGraphᶜ.Adj 0 4 := by
  simp only [SimpleGraph.compl_adj, Graph.toSimpleGraph, succGraph, SuccAdj]
  omega

/--
@problem gap_two_in_mathlib
@title The Gap-Two Graph in Mathlib
@concept mathlib_graph
@kind example
@difficulty medium
@preamble
This problem draws on the whole section. `gapTwo`, from the subgraphs of the graphs section, joins
two natural numbers when they differ by 2. `Graph.toSimpleGraph` unfolds with `simp only`, like
any definition built with `where`.
@description
Show that the complement of `gapTwo.toSimpleGraph` joins 0 and 1, that `gapTwo.toSimpleGraph` is
not `⊤`, and that it is not a subgraph of `succGraph.toSimpleGraph`.
-/
theorem gapTwo_in_mathlib : gapTwo.toSimpleGraphᶜ.Adj 0 1 ∧ gapTwo.toSimpleGraph ≠ ⊤ ∧
    ¬ gapTwo.toSimpleGraph ≤ succGraph.toSimpleGraph := by
  have hc : gapTwo.toSimpleGraphᶜ.Adj 0 1 := by
    simp only [SimpleGraph.compl_adj, Graph.toSimpleGraph, gapTwo, GapTwo]
    omega
  have hne : gapTwo.toSimpleGraph ≠ ⊤ := by
    intro h
    have h01 : gapTwo.toSimpleGraph.Adj 0 1 := by
      rw [h, SimpleGraph.top_adj]
      omega
    simp only [Graph.toSimpleGraph, gapTwo, GapTwo] at h01
    omega
  have hle : ¬ gapTwo.toSimpleGraph ≤ succGraph.toSimpleGraph := by
    intro h
    have h02 : gapTwo.toSimpleGraph.Adj 0 2 := by
      left
      rfl
    have h' := h h02
    simp only [Graph.toSimpleGraph, succGraph, SuccAdj] at h'
    omega
  exact ⟨hc, hne, hle⟩

end GraphTheory
