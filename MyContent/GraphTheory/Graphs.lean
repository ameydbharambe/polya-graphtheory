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
Many questions ask which things are connected to which: which people know one another, which towns
a direct road joins. Nothing else about the things enters such a question, and a graph is made to
answer it.

A *graph* has *vertices*, the things, and for any two vertices `v` and `w` it says whether an
*edge* joins them. When one does, `v` is *adjacent* to `w`, and the two are *neighbors*. An edge
has no direction, so `w` is then adjacent to `v` as well. Adjacency is thus a relation on the
vertices, true of some pairs and false of others.

Take the natural numbers as vertices, and join two numbers when they differ by one. Then 3 is
adjacent to 2 and to 4, and not to 5:
```tikz A row of circles numbered 0 to 5, each joined to the next, and dots where the row goes on.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, ..., 5} \node[v] (v\i) at (1.1*\i, 0) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v4) -- (v5) -- ++(.9, 0) node[right] {…}; \end{tikzpicture}
```
-/

/-!
@problem define_succ_adj
@title Successor Adjacency
@concept adjacency
@difficulty easy
@preamble
In Lean a relation on the natural numbers has type `ℕ → ℕ → Prop`: given two numbers, it gives a
proposition. We write one as `fun m n => …`, and apply it to two numbers written after it. Here is
`≤` written as one, so that `AtMost 2 5` is `2 ≤ 5`:
```lean
def AtMost : ℕ → ℕ → Prop := fun m n => m ≤ n
```
@description
Define `SuccAdj`, the relation that holds of `m` and `n` exactly when they differ by one.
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

/--
@problem succ_adj_seven_iff
@title The Neighbors of 7
@concept adjacency
@kind example
@difficulty easy
@preamble
In the figure, 3 is adjacent to 2 and to 4, and to no other number.
@description
Show that 7 is adjacent, for `SuccAdj`, to exactly the numbers 6 and 8.
-/
theorem succAdj_seven_iff (w : ℕ) : SuccAdj 7 w ↔ w = 6 ∨ w = 8 := by
  simp only [SuccAdj]
  omega

/-!
@concept graph
@title Simple Graphs
@kind definition
Not every relation describes a graph. An edge, as we draw it, is a line between two points, and a
relation must behave as such lines do before it can be a graph's adjacency.

An edge has no direction, and its two ends differ. So the adjacency `R` of a graph must be
*symmetric*: whenever `R u v` holds, so does `R v u`. And it must be *loopless*: `R v v` holds for
no vertex `v`. A relation can fail either: `<` is not symmetric, and `=` relates every number to
itself. A relation with both properties we call an *adjacency relation*, and a *graph* on a type of
vertices `V` is an adjacency relation on `V`.

An edge from a vertex to itself is a *loop*, and two or more edges joining the same two vertices
are *multiple edges*. A graph in our sense, called a *simple graph*, has neither. Here are two
drawings that are not simple graphs:
```tikz Two drawings that are not simple graphs: a dot with a loop, and two dots with two edges.
\begin{tikzpicture}[v/.style={circle, fill, inner sep=1.5pt}]
\node[v] (a) at (0, 0) {}; \draw (a) to[out=50, in=130, looseness=30] (a);
\node[v] (b) at (1.6, 0) {}; \node[v] (c) at (3.2, 0) {};
\draw (b) to[bend left=35] (c); \draw (b) to[bend right=35] (c); \end{tikzpicture}
```
Looplessness excludes the first. Multiple edges need no condition: a relation says only whether two
vertices are joined, never how many times. The successor relation, joining two numbers that differ
by one, is symmetric and loopless, so the natural numbers with this relation form a graph.
-/

/-!
@problem define_is_adjacency
@title Symmetric and Loopless Relations
@concept graph
@difficulty easy
@preamble
A property of a relation is a definition whose value is a `Prop`, with the relation as its
argument; `∀`, `∧`, `→` and `¬` state it as they would on paper. In `{V : Type}` the braces make
`V`, the type of vertices, an implicit argument: Lean fills it in from `R`.
@description
Define `IsAdjacency R`, the proposition that the relation `R` is symmetric and loopless.
-/

def IsAdjacency {V : Type} (R : V → V → Prop) : Prop :=
  (∀ u v, R u v → R v u) ∧ ∀ v, ¬ R v v

/-- @spec -/
example {V : Type} (R : V → V → Prop) :
    IsAdjacency R ↔ (∀ u v, R u v → R v u) ∧ ∀ v, ¬ R v v := by
  unfold IsAdjacency
  grind

/-! @end -/

/-!
@problem define_graph
@title The Structure of a Graph
@concept graph
@difficulty medium
@preamble
In Lean a graph bundles its adjacency relation with a proof of each of its two properties. The
bundle is a `structure`, a list of *fields*, each with a name and a type; a later field may
mention an earlier one. An interval `I` has fields `I.lo`, `I.hi` and `I.le`:
```lean
structure Interval where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
```
One field `IsAdjacency Adj` would do; two fields give each property its own name, so that a
graph `G` has `G.symm` and `G.loopless`.

`Graph` takes the type of vertices as a parameter, `(V : Type)`. As in `{V : Type}`, the braces
in `∀ {u v : V}, …` mark implicit arguments.
@description
Define the structure `Graph V`, with fields `Adj : V → V → Prop`; `symm`, that `Adj u v`
implies `Adj v u`, with `u` and `v` implicit; and `loopless`, that `Adj v v` fails for every
`v`, with `v` explicit.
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
@preamble
Many arguments about a graph need to know that the two ends of an edge are different vertices.
We prove it once, as a theorem, and cite it wherever it is needed. Its name is `Graph.ne_of_adj`,
so for a graph `G` and `h : G.Adj u v` it is written `G.ne_of_adj h`, by the same dot notation as
`G.Adj`. Lean fills in the implicit `u` and `v`, as it does in `G.symm h`, a proof of `G.Adj v u`.
@description
Show that two adjacent vertices of a graph are distinct.
-/
theorem Graph.ne_of_adj {V : Type} (G : Graph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  intro e
  rw [e] at h
  exact G.loopless v h

/--
@problem succ_graph_no_triangle
@title The Successor Graph Has No Triangle
@concept graph
@kind example
@difficulty easy
@preamble
Three vertices form a *triangle* when each is adjacent to the other two, as three machines are
when each is linked to both others. Here `a`, `b` and `c` form one:
```tikz Three dots a, b and c, each joined to the other two.
\begin{tikzpicture}[p/.style={circle, fill, inner sep=1.5pt}]
\node[p, label=left:a] (a) at (0, 0) {}; \node[p, label=right:b] (b) at (1.6, 0) {};
\node[p, label=above:c] (c) at (0.8, 1.2) {};
\draw (a) -- (b) (b) -- (c) (c) -- (a); \end{tikzpicture}
```
In the successor graph a number is adjacent only to the numbers one above and one below it, and
the successor graph has no triangle.

A graph built with `where` is a definition like any other, so `simp only [d]` unfolds it too:
`d.Adj u v` becomes the relation its field `Adj` gives, with any definition inside it still
folded.
@description
Show that if `a` is adjacent to `b` and `b` to `c` in `succGraph`, then `a` is not adjacent to
`c`.
-/
theorem succGraph_no_triangle (a b c : ℕ) (hab : succGraph.Adj a b) (hbc : succGraph.Adj b c) :
    ¬ succGraph.Adj a c := by
  intro hac
  simp only [succGraph, SuccAdj] at hab hbc hac
  omega

/-!
@concept finite_graph
@title Finite Graphs
@kind definition
The graphs of a network of machines or of the people in a room have finitely many vertices, and so
does every graph we can draw in full. A graph is *finite* when it has finitely many vertices. The
graph `succGraph` that you defined is not: its vertices are all the natural numbers.

The *path graph on four vertices* has the vertices 0, 1, 2 and 3, and joins 0 to 1, 1 to 2, and
2 to 3: two vertices are adjacent when they differ by one, as in `succGraph`. Its two ends, 0 and
3, have one neighbor each, and the vertices 1 and 2 have two:
```tikz Four circles numbered 0 to 3 in a row, each joined by a line to the next.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3} \node[v] (v\i) at (1.2*\i, 0) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3); \end{tikzpicture}
```
-/

/-!
@problem define_path4
@title The Path Graph on Four Vertices
@concept finite_graph
@difficulty easy
@preamble
For `n` vertices we use the type `Fin n`, which holds the numbers 0, 1, …, n − 1. Lean defines it
as a structure:
```lean
structure Fin (n : ℕ) where
  val : ℕ
  isLt : val < n
```
A numeral below `n`, such as `2 : Fin 4`, is the element with that value. In a goal, Lean writes
`i.val` as `↑i`.
@description
Define `path4`, the graph on `Fin 4` in which `i` and `j` are adjacent exactly when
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
A graph built with `where` unfolds with `simp only`, as the successor graph does.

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
A graph on a given type of vertices can have as few edges as possible, or as many, and the two
extremes are graphs worth naming. In the *empty graph* on `V`, no two vertices are adjacent. In
the *complete graph* on `V`, every two distinct vertices are adjacent. You proved that the two ends
of an edge are always distinct (`Graph.ne_of_adj`), so no graph on `V` has an edge that the
complete graph lacks. We write them `emptyGraph V` and `completeGraph V`. On four vertices,
`emptyGraph` has no edges and `completeGraph` has all six:
```tikz Four dots in a square, twice: emptyGraph has no lines, completeGraph has all six.
\begin{tikzpicture}[v/.style={circle, fill, inner sep=1.5pt}]
\foreach \x/\g in {0/e, 3.5/c} \foreach \i in {0, ..., 3}
  \node[v] (\g\i) at ([xshift=\x cm] 135-90*\i:0.9) {};
\draw (c0) -- (c1) -- (c2) -- (c3) -- (c0) -- (c2) (c1) -- (c3);
\node at (0, -1.1) {emptyGraph}; \node at (3.5, -1.1) {completeGraph}; \end{tikzpicture}
```
-/

/-!
@problem define_complete_graph
@title The Complete Graph
@concept complete_empty
@difficulty easy
@preamble
We take `emptyGraph` as given. Its field `Adj _ _ := False` makes the relation `False` for every
pair; an argument that a field does not use is written `_`.

In the fields `symm` and `loopless` of `emptyGraph`, the hypothesis `h` is a proof of `False`, and
`False` is all that is left to prove.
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
So far each graph has stood alone. Often we want to compare two graphs, and the simplest
comparison is by their edges. A graph `G` is a *subgraph* of a graph `H` on the same vertices when
every edge of `G` is an edge of `H`. Here `G` has two of the four edges of `H`, so `G` is a
subgraph of `H`:
```tikz Four dots in a square, twice: H has all four sides, G only the top and bottom sides.
\begin{tikzpicture}[v/.style={circle, fill, inner sep=1.5pt}]
\foreach \x/\g in {0/G, 3/H} \foreach \i in {0, ..., 3}
  \node[v] (\g\i) at ([xshift=\x cm] 135-90*\i:0.9) {};
\draw (G0) -- (G1) (G2) -- (G3) (H0) -- (H1) -- (H2) -- (H3) -- (H0);
\node at (0, -1.1) {G}; \node at (3, -1.1) {H}; \end{tikzpicture}
```
Every graph on `V` is a subgraph of itself and of `completeGraph V`, and `emptyGraph V` is a
subgraph of every graph on `V`. To be a subgraph is a proposition about two graphs, not a new
graph.
-/

/-!
@problem define_is_subgraph
@title The Subgraph Relation
@concept subgraph
@difficulty easy
@preamble
Textbooks also let a subgraph leave out some vertices of `H`; ours keep every vertex, so a subgraph
is a choice of edges. We name the proposition `Graph.IsSubgraph` and write `G.IsSubgraph H`, by the
same dot notation as `G.ne_of_adj h`.
@description
Define `G.IsSubgraph H`, the proposition that `G` is a subgraph of `H`. Quantify over the two
vertices in the body of the definition, and make them implicit, as in `symm`.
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
@problem succ_graph_subgraphs
@title Subgraphs of the Natural Numbers
@concept subgraph
@kind example
@difficulty medium
@preamble
`gapTwo`, given below, joins two natural numbers when they differ by 2, through the relation
`GapTwo`, as `succGraph` does through `SuccAdj`:
```tikz A row of circles 0 to 6, an arc from each to the one two places on, and dots after.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, ..., 6} \node[v] (v\i) at (1.1*\i, 0) {\i};
\draw (v0) to[bend left=40] (v2); \draw (v1) to[bend right=40] (v3);
\draw (v2) to[bend left=40] (v4); \draw (v3) to[bend right=40] (v5);
\draw (v4) to[bend left=40] (v6); \node at (7.9, 0) {…}; \end{tikzpicture}
```
A proof that one graph is not a subgraph of another names an edge of the first that the second
lacks. `intro` sees through a definition: on a goal `G.IsSubgraph H` it introduces the two vertices
and the hypothesis that they are adjacent in `G`. In the same way, a hypothesis
`h : G.IsSubgraph H` is a function, and applies as one.
@description
Show that `succGraph` is a subgraph of `completeGraph ℕ`, and that `gapTwo` is not a subgraph
of `succGraph`.
-/

/-- @given -/
def GapTwo : ℕ → ℕ → Prop := fun m n => m + 2 = n ∨ n + 2 = m

/-- @given -/
def gapTwo : Graph ℕ where
  Adj := GapTwo
  symm h := by
    simp only [GapTwo] at h ⊢
    omega
  loopless n h := by
    simp only [GapTwo] at h
    omega

theorem succGraph_isSubgraph_completeGraph_and_not_gapTwo_isSubgraph :
    succGraph.IsSubgraph (completeGraph ℕ) ∧ ¬ gapTwo.IsSubgraph succGraph := by
  have h1 : succGraph.IsSubgraph (completeGraph ℕ) := fun h => succGraph.ne_of_adj h
  have h2 : ¬ gapTwo.IsSubgraph succGraph := by
    intro h
    have h02 : gapTwo.Adj 0 2 := by
      left
      rfl
    have h' := h h02
    simp only [succGraph, SuccAdj] at h'
    omega
  exact ⟨h1, h2⟩

/-! @end -/

/-!
@concept complement
@title The Complement of a Graph
@kind definition
A question about the pairs a graph leaves unjoined, such as which people in a room have not met,
is a question about the edges of another graph. The *complement* of a graph `G` has the same
vertices, and joins two distinct vertices exactly when `G` does not join them; we write it
`G.compl`. When `G` joins five vertices in a ring, `G.compl` joins each vertex to the two it was
not joined to, and draws a five-pointed star:
```tikz Five dots twice: G joins them in a ring, and G dot compl joins them in a five-pointed star.
\begin{tikzpicture}[v/.style={circle, fill, inner sep=1.5pt}]
\foreach \x/\g in {0/a, 3.2/b} \foreach \i in {0, ..., 4}
  \node[v] (\g\i) at ([xshift=\x cm] 90-72*\i:1) {};
\draw (a0) -- (a1) -- (a2) -- (a3) -- (a4) -- (a0) (b0) -- (b2) -- (b4) -- (b1) -- (b3) -- (b0);
\node at (0, -1.4) {G}; \node at (3.2, -1.4) {G.compl}; \end{tikzpicture}
```
The condition that the vertices be distinct is needed. No vertex is adjacent to itself in `G`, so
without it every vertex would be adjacent to itself in the complement, which would then not be a
graph. The complete graph and the empty graph on `V` are complements of each other.
-/

/-!
@problem define_compl
@title The Complement of a Graph
@concept complement
@difficulty medium
@preamble
Like the complete graph, the complement is a graph, so its definition gives a relation and proves
the two conditions for it.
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
Complementing a graph loses nothing: complementing it again gives back the adjacency relation we
began with, so a graph is known from its complement.

Lean sees through a definition. A hypothesis `h : G.compl.Adj u v` is a conjunction, so `h.1`,
`h.2` and `rintro` patterns apply to it as they stand. A goal `G.compl.Adj u v` is proved as a
conjunction is.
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
The subgraph relation compares two graphs by their edges, and the complement exchanges the edges
of a graph with the pairs it leaves unjoined. So complementing turns the comparison around: the
larger graph has the smaller complement.
@description
Show that if `G` is a subgraph of `H`, then the complement of `H` is a subgraph of the
complement of `G`.
-/
theorem Graph.compl_isSubgraph_compl {V : Type} (G H : Graph V) (h : G.IsSubgraph H) :
    H.compl.IsSubgraph G.compl := by
  intro u v huv
  exact ⟨huv.1, fun hG => huv.2 (h hG)⟩

/-!
@problem ring5_compl
@title The Ring of Five and Its Complement
@concept complement
@kind example
@difficulty medium
@preamble
This problem draws on the whole section. `ring5`, given below, is the ring drawn where complements
were introduced: `RingAdj a b` says that `b` comes just after `a` round the ring of 0 to 4, or
`a` just after `b`.
@description
Show that `ring5` is a subgraph of `completeGraph (Fin 5)`, that its complement joins 0 to 2, and
that its complement does not join 0 to 1.
-/

/-- @given -/
def RingAdj : ℕ → ℕ → Prop := fun a b => (a + 1) % 5 = b ∨ (b + 1) % 5 = a

/-- @given -/
def ring5 : Graph (Fin 5) where
  Adj i j := RingAdj i.val j.val
  symm h := by
    simp only [RingAdj] at h ⊢
    omega
  loopless v h := by
    simp only [RingAdj] at h
    omega

theorem ring5_compl : ring5.IsSubgraph (completeGraph (Fin 5)) ∧ ring5.compl.Adj 0 2 ∧
    ¬ ring5.compl.Adj 0 1 := by
  have hsub : ring5.IsSubgraph (completeGraph (Fin 5)) := fun h => ring5.ne_of_adj h
  have h02 : ring5.compl.Adj 0 2 := by
    simp only [Graph.compl, ring5, RingAdj]
    omega
  have h01 : ¬ ring5.compl.Adj 0 1 := by
    simp only [Graph.compl, ring5, RingAdj]
    omega
  exact ⟨hsub, h02, h01⟩

/-! @end -/

end GraphTheory
