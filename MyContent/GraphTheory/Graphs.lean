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
/-! @section Graphs -/

namespace GraphTheory

/-!
@concept adjacency
@title Adjacency
@kind definition
Two vertices of a graph are adjacent when an edge joins them. A graph is known once we know
which pairs of vertices are adjacent, so we describe a graph by its adjacency relation: for each
pair of vertices, the proposition that they are joined. Adjacent vertices are also called
neighbors.
-/

/-!
@problem define_succ_adj
@title Successor Adjacency
@concept adjacency
@difficulty easy
@preamble
A relation between natural numbers holds of some pairs and fails of others: `m ≤ n` holds of
the pair 2, 5 and fails of the pair 5, 2. For each pair it gives a proposition, so a relation
is a function that takes two numbers and returns a proposition. Lean writes the type of such
functions `ℕ → ℕ → Prop`. Here is `≤` written as one:

```lean
def AtMost : ℕ → ℕ → Prop := fun m n => m ≤ n
```

Then `AtMost 2 5` is the proposition `2 ≤ 5`.

A graph uses a relation of this kind to say which vertices are joined. Take the natural
numbers as vertices, and join two numbers when they differ by one: 3 is joined to 2 and to 4,
and to no other number.
@description
Define `SuccAdj`, the relation that holds of `m` and `n` exactly when the two numbers differ
by one.
-/

def SuccAdj : ℕ → ℕ → Prop := fun m n => m + 1 = n ∨ n + 1 = m

/-- @spec -/
example :
    (∀ n, SuccAdj n (n + 1) ∧ SuccAdj (n + 1) n) ∧
    (∀ m n, m = n ∨ m + 1 < n ∨ n + 1 < m → ¬ SuccAdj m n) := by
  constructor
  · intro n
    constructor <;> unfold SuccAdj <;> grind
  · intro m n h hs
    unfold SuccAdj at hs
    grind

/-! @end -/

/-!
@concept graph
@title Simple Graphs
@kind definition
A relation on a type is symmetric when it holds of `v` and `u` whenever it holds of `u` and
`v`, and irreflexive when it relates no element to itself. A simple graph is a type of vertices
with an adjacency relation that is symmetric and irreflexive: an edge joins two different
vertices, and has no direction. Some texts require at least one vertex; we allow a graph with
none.
-/

/-!
@problem define_graph
@title The Structure of a Graph
@concept graph
@difficulty medium
@preamble
A `structure` bundles several *fields*, each with a name and a type, into one object; a later
field may mention an earlier one:

```lean
structure Interval where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
```

An interval `I` has fields `I.lo`, `I.hi` and `I.le`.

`Graph` takes the type of vertices as a parameter, `(V : Type)`; a graph on `V` has type
`Graph V`. Braces, as in `∀ {u v : V}, …`, mark implicit arguments, which Lean fills in: for a
graph `G` and `h : G.Adj u v`, `G.symm h` needs no `u` or `v`.
@description
Define the structure `Graph V`. Its field `Adj` is the adjacency relation on `V`, of type
`V → V → Prop`. The field `symm` says that `Adj u v` implies `Adj v u`, with `u` and `v`
implicit. The field `loopless` says that `Adj v v` fails for every vertex `v`, with `v`
explicit.
-/

structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u
  loopless : ∀ v : V, ¬ Adj v v

/-- @spec -/
example {V : Type} (G : Graph V) (u v : V) (h : G.Adj u v) : G.Adj v u ∧ ¬ G.Adj u u := by
  constructor
  · apply G.symm
    exact h
  · apply G.loopless

/-- @spec -/
example {V : Type} (G : Graph V) : V → V → Prop := G.Adj

/-- @spec -/
example : ∃ G : Graph Bool, G.Adj true false := by
  refine ⟨{ Adj := fun a b => a ≠ b, symm := ?_, loopless := ?_ }, ?_⟩
  all_goals (intros; grind)

/-! @end -/

/-!
@problem define_succ_graph
@title The Successor Graph
@concept graph
@difficulty easy
@preamble
A structure is built by giving each field a value. Lean's `where` lists the fields by name, and
a field that is a statement about every element takes those elements as arguments:

```lean
structure Bounded (f : ℕ → ℕ) where
  bound : ℕ
  le : ∀ n, f n ≤ bound

def modThree : Bounded (fun n => n % 3) where
  bound := 2
  le n := by omega
```

A graph is built the same way, with `where`. Since `symm` has `u` and `v` implicit, its value
names only the hypothesis: `symm h := …`. A negation `¬ P` is a function from proofs of `P` to
proofs of `False`, so `loopless` takes a vertex and a hypothesis: `loopless n h := …`. Finally,
`simp only [d] at h ⊢` unfolds a definition `d` in `h` and in the goal, which `⊢` names.
@description
Define `succGraph`, the graph whose vertices are the natural numbers and whose adjacency
relation is `SuccAdj`.
-/

def succGraph : Graph ℕ where
  Adj := SuccAdj
  symm h := by
    simp only [SuccAdj] at h ⊢
    exact h.symm
  loopless n h := by
    simp only [SuccAdj] at h
    omega

/-- @spec -/
example (m n : ℕ) : succGraph.Adj m n ↔ SuccAdj m n := by
  constructor
  · intro h
    simp only [succGraph, SuccAdj] at h ⊢
    omega
  · intro h
    simp only [succGraph, SuccAdj] at h ⊢
    omega

/-! @end -/

/--
@problem ne_of_adj
@title Adjacent Vertices are Distinct
@concept graph
@difficulty easy
@description
Show that two adjacent vertices of a graph are distinct.
-/
theorem Graph.ne_of_adj {V : Type} (G : Graph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  intro e
  rw [e] at h
  exact G.loopless v h

/-!
@concept finite_graph
@title Finite Graphs
@kind definition
A graph with finitely many vertices can be drawn on a page. We number its vertices
0, 1, …, n − 1, so that the arithmetic of the natural numbers describes its edges.
-/

/-!
@problem define_path4
@title The Path on Four Vertices
@concept finite_graph
@difficulty easy
@preamble
For a natural number `n`, the type `Fin n` holds the numbers 0, 1, …, n − 1. Lean defines it as
a structure:

```lean
structure Fin (n : ℕ) where
  val : ℕ
  isLt : val < n
```

A numeral below `n`, such as `2 : Fin 4`, is the element with that value.

The path on four vertices joins 0 to 1, 1 to 2, and 2 to 3: two vertices are adjacent when their
values differ by one.
@description
Define `path4`, the graph on `Fin 4` in which `i` and `j` are adjacent when
`SuccAdj i.val j.val` holds.
-/

def path4 : Graph (Fin 4) where
  Adj i j := SuccAdj i.val j.val
  symm h := by
    simp only [SuccAdj] at h ⊢
    exact h.symm
  loopless v h := by
    simp only [SuccAdj] at h
    omega

/-- @spec -/
example (i j : Fin 4) : path4.Adj i j ↔ SuccAdj i.val j.val := by
  constructor
  · intro h
    simp only [path4, SuccAdj] at h ⊢
    omega
  · intro h
    simp only [path4, SuccAdj] at h ⊢
    omega

/-! @end -/

/--
@problem path4_adj_zero_iff
@title Vertex 0 Has One Neighbor
@concept finite_graph
@difficulty easy
@preamble
A graph built with `where` is a definition like any other, so `simp only [d]` unfolds it too:
`d.Adj u v` becomes the relation its field `Adj` gives.

Two elements of `Fin n` are equal exactly when their values are equal, and `omega` uses this: it
proves `i = j` from `i.val = j.val`, and the converse.
@description
Show that in `path4` the vertex 0 is adjacent to `w` exactly when `w = 1`.
-/
theorem path4_adj_zero_iff (w : Fin 4) : path4.Adj 0 w ↔ w = 1 := by
  simp only [path4, SuccAdj]
  omega

/-!
@concept complete_empty
@title Complete and Empty Graphs
@kind definition
On every type of vertices there are two graphs we can name without knowing anything about the
vertices: the one with every edge a simple graph allows, and the one with no edge. A claim about
every graph must hold of both, so they are the first cases on which to test one.
-/

/-!
@problem define_complete_graph
@title The Complete Graph
@concept complete_empty
@difficulty easy
@preamble
We take the empty graph, `emptyGraph`, as given. No two of its vertices are adjacent, so its
adjacency relation is `False` for every pair.
In its fields `symm` and `loopless` the hypothesis `h` is a proof of `False`, and `False` is all
that is left to prove. An argument that a field does not use is written `_`.
@description
Define `completeGraph V`, the graph on `V` in which two vertices are adjacent exactly when they are
distinct.
-/

/-- @given -/
def emptyGraph (V : Type) : Graph V where
  Adj _ _ := False
  symm h := h
  loopless _ h := h

def completeGraph (V : Type) : Graph V where
  Adj u v := u ≠ v
  symm h := h.symm
  loopless _ h := h rfl

/-- @spec -/
example (V : Type) (u v : V) : (completeGraph V).Adj u v ↔ u ≠ v := by
  constructor
  · intro h
    simp only [completeGraph] at h
    grind
  · intro h
    simp only [completeGraph]
    grind

/-! @end -/

/-!
@concept subgraph
@title Subgraphs
@kind definition
A spanning subgraph of a graph `H` has all the vertices of `H` and some of its edges. These are
the only subgraphs we meet, so we call them subgraphs. They let us compare the graphs on one type
of vertices: each of them is a subgraph of the complete graph, since adjacent vertices are always
distinct.
-/

/-!
@problem define_is_subgraph
@title The Subgraph Relation
@concept subgraph
@difficulty easy
@description
Define `G.IsSubgraph H`, the proposition that `G` is a subgraph of `H`: whenever two vertices are
adjacent in `G`, they are adjacent in `H`. Quantify over the two vertices in the body of the
definition, and make them implicit, as in `symm`.
-/

def Graph.IsSubgraph {V : Type} (G H : Graph V) : Prop := ∀ {u v : V}, G.Adj u v → H.Adj u v

/-- @spec -/
example {V : Type} (G H : Graph V) : G.IsSubgraph H ↔ ∀ u v, G.Adj u v → H.Adj u v := by
  constructor
  · intro h u v huv
    apply h
    exact huv
  · intro h
    unfold Graph.IsSubgraph
    intro u v huv
    exact h u v huv

/-! @end -/

/-!
@concept complement
@title The Complement of a Graph
@kind definition
@goal
The complement of a graph exchanges its edges and its non-edges among pairs of distinct
vertices. It turns statements about the edges a graph has into statements about the edges it
lacks.
-/

/-!
@problem define_compl
@title The Complement of a Graph
@concept complement
@difficulty medium
@description
Define `G.compl`, the complement of `G`, in which two vertices are adjacent exactly when they are
distinct and not adjacent in `G`.
-/

def Graph.compl {V : Type} (G : Graph V) : Graph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v
  symm h := ⟨h.1.symm, fun h' => h.2 (G.symm h')⟩
  loopless _ h := h.1 rfl

/-- @spec -/
example {V : Type} (G : Graph V) (u v : V) : G.compl.Adj u v ↔ (u ≠ v ∧ ¬ G.Adj u v) := by
  have hs : ∀ {a b : V}, G.Adj a b → G.Adj b a := fun h => G.symm h
  constructor
  · intro h
    simp only [Graph.compl] at h
    grind
  · intro h
    simp only [Graph.compl]
    grind

/-! @end -/

/--
@problem compl_compl_adj
@title Complementing Twice Returns the Graph
@concept complement
@difficulty medium
@preamble
Lean sees through a definition: a hypothesis `h : G.compl.Adj u v` is a conjunction, so `h.1`,
`h.2` and `rintro` patterns apply to it as they stand, and a goal `G.compl.Adj u v` is proved as
a conjunction is.
@description
Show that the complement of the complement of `G` has the same adjacency relation as `G`.
-/
theorem Graph.compl_compl_adj {V : Type} (G : Graph V) (u v : V) :
    G.compl.compl.Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨hne, hn⟩
    by_contra h
    exact hn ⟨hne, h⟩
  · intro h
    exact ⟨G.ne_of_adj h, fun h' => h'.2 h⟩

/--
@problem compl_is_subgraph_compl
@title Complementing Reverses the Subgraph Relation
@concept complement
@difficulty medium
@preamble
`intro` sees through a definition too: on a goal `G.IsSubgraph H` it introduces the two vertices
and the hypothesis that they are adjacent in `G`. In the same way, a hypothesis
`h : G.IsSubgraph H` is a function, and applies as one.
@description
Show that if `G` is a subgraph of `H`, then the complement of `H` is a subgraph of the
complement of `G`.
-/
theorem Graph.compl_isSubgraph_compl {V : Type} (G H : Graph V) (h : G.IsSubgraph H) :
    H.compl.IsSubgraph G.compl := by
  intro u v huv
  exact ⟨huv.1, fun hG => huv.2 (h hG)⟩

end GraphTheory
