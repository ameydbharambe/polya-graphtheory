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
/-! @section Bipartite Graphs and Two-Colorings -/

namespace GraphTheory

/-!
@concept bipartite
@title Bipartite Graphs
@kind definition
Some networks join two kinds of machine: every link runs from a server to a client, never between
two servers or two clients. A graph is *bipartite* when its vertices can be split into two sides so
that every edge joins a vertex of one side to a vertex of the other. Such a split is a
*bipartition*. The *cycle graph* on six vertices is a ring of them (a *ring*, in the pictures of the
earlier sections), each joined to the next and the last to the first; a walk once around it is a
cycle of length six. It is bipartite: the even vertices form one side, drawn filled, and the odd
ones the other, drawn open.
```tikz Six dots in a ring, 0 to 5, each joined to the next, the even ones filled and the odd open.
\begin{tikzpicture}[f/.style={circle, fill, inner sep=2pt}, o/.style={circle, draw, inner sep=2pt}]
\node[f, label=above:0] (v0) at (90:1.2) {}; \node[o, label=right:1] (v1) at (30:1.2) {};
\node[f, label=right:2] (v2) at (-30:1.2) {}; \node[o, label=below:3] (v3) at (-90:1.2) {};
\node[f, label=left:4] (v4) at (-150:1.2) {}; \node[o, label=left:5] (v5) at (150:1.2) {};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v4) -- (v5) -- (v0); \end{tikzpicture}
```
-/

/-!
@problem define_is_bipartition
@title Bipartitions
@concept bipartite
@difficulty easy
@preamble
We describe the two sides by a property `P : V → Prop` of vertices: one side is where `P` holds,
the other where it fails. Every vertex then lies on exactly one side.
@description
Define `IsBipartition G P`: for every two adjacent vertices `u` and `v`, `P` holds at `u`
exactly when it fails at `v`. State it with `↔`, and with `u` and `v` explicit.
-/

def IsBipartition {V : Type} (G : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ u v, G.Adj u v → (P u ↔ ¬ P v)

/-- @spec -/
example {V : Type} (G : SimpleGraph V) (P : V → Prop) :
    IsBipartition G P ↔ ∀ u v, G.Adj u v → (P u ↔ ¬ P v) := by
  unfold IsBipartition
  grind

/-! @end -/

/-!
@problem define_cycle
@title The Cycle Graphs
@concept bipartite
@difficulty medium
@preamble
The cycle graph `cycle n` has the n + 3 vertices of `Fin (n + 3)`, so at least three. Its edges
are those of the path graph on 0, …, n + 2, each number joined to the next, and one more, joining
n + 2 back to 0. So `cycle 0` is the triangle on 0, 1, 2, and `cycle 3` is the cycle graph on
six vertices, 0 to 5, with 5 joined back to 0. The cycle graph on k vertices is `cycle (k - 3)`.
State adjacency over `.val`, as for `path4`, with `+`, `=`, `∧` and `∨`:
`omega` cannot reason about `%` by a variable such as `n + 3`. The fields `symm` and `loopless`
are built as in your translation of graphs to Mathlib's, with `omega` proving each.
@description
Define `cycle n`, Mathlib's simple graph on `Fin (n + 3)` in which each vertex is adjacent to the
next one, and n + 2 to 0.
-/

def cycle (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 2) ∨
    (j.val = 0 ∧ i.val = n + 2)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @spec -/
example (n : ℕ) (u v : Fin (n + 3)) :
    (cycle n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val = n + 2) ∨
      (v.val = 0 ∧ u.val = n + 2) := by
  grind [cycle, SuccAdj]

/-! @end -/

/--
@problem cycle_two_mul_add_one_is_bipartition
@title Even Cycle Graphs Are Bipartite
@concept bipartite
@difficulty medium
@preamble
As `m` runs through the natural numbers, `cycle (2 * m + 1)`, on 2m + 4 vertices, runs through
the cycle graphs with an even number of vertices: m = 0 gives `cycle 1`, on four vertices; m = 1
gives `cycle 3`, on six; and so on. On each, as in the drawing of the cycle graph on six
vertices, the even vertices and the odd ones form a bipartition. `omega` reasons about
`v.val % 2`, the remainder on division by 2.
@description
Show that the even vertices of `cycle (2 * m + 1)` and the odd ones form a bipartition.
-/
theorem cycle_two_mul_add_one_isBipartition (m : ℕ) :
    IsBipartition (cycle (2 * m + 1)) (fun v => v.val % 2 = 0) := by
  intro u v h
  simp only [cycle] at h
  omega

/--
@problem star_is_bipartition
@title A Star Is Bipartite
@concept bipartite
@kind example
@difficulty easy
@preamble
A router and the devices around it: every link of a star joins the hub to a leaf, so the hub
alone is one side and the leaves are the other.
@description
Show that in `star n` the hub (the vertex with value 0) and the leaves form a bipartition.
-/
theorem star_isBipartition (n : ℕ) : IsBipartition (star n) (fun v => v.val = 0) := by
  intro u v h
  simp only [star] at h
  omega

/--
@problem is_bipartition_iff_of_adj_of_adj
@title Two Steps Return to the Same Side
@concept bipartite
@difficulty medium
@preamble
Along an edge the side changes, so along two edges it changes back: a walk of two steps ends on
the side it started from. Mathlib's theorem `not_not` says that `¬ ¬ a ↔ a`.
@description
Show that if `P` is a bipartition of `G`, `u` is adjacent to `m` and `m` to `v`, then `P` holds
at `u` exactly when it holds at `v`.
-/
theorem IsBipartition.iff_of_adj_of_adj {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (hP : IsBipartition G P) {u m v : V} (h1 : G.Adj u m) (h2 : G.Adj m v) : P u ↔ P v := by
  rw [hP u m h1, hP m v h2, not_not]

/-!
@concept two_coloring
@title Two-Colorings
@kind definition
To schedule exams in as few time slots as possible, give each exam a slot so that two exams with
a student in common get different slots. Make each exam a vertex, and join two exams with a
student in common; a slot is then a color. In a graph, a *coloring* gives each vertex a color, and
it is *proper* when adjacent vertices get different colors. With two colors, the vertices of one
color form one side of a bipartition, so a graph has a proper two-coloring exactly when it is
bipartite. Here `path4` is colored properly with the colors 0 and 1, written above its vertices:
```tikz Four circles 0 to 3 in a row, each joined to the next, with colors 0, 1, 0, 1 above.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i/\c in {0/0, 1/1, 2/0, 3/1} \node[v, label=above:\c] (v\i) at (1.2*\i, 0) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3); \end{tikzpicture}
```
-/

/-!
@problem define_is_proper_coloring
@title Proper Colorings
@concept two_coloring
@difficulty easy
@preamble
With k colors we name them 0, …, k − 1, the elements of `Fin k`, and a coloring of a graph on `V`
is a function `c : V → Fin k`.
@description
Define `IsProperColoring G k c`: adjacent vertices of `G` get different colors under `c`. State
it for every two adjacent vertices `u` and `v`, explicit, as for bipartitions.
-/

def IsProperColoring {V : Type} (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

/-- @spec -/
example {V : Type} (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) :
    IsProperColoring G k c ↔ ∀ u v, G.Adj u v → c u ≠ c v := by
  unfold IsProperColoring
  grind

/-! @end -/

/--
@problem cycle_two_mul_add_one_is_proper_coloring
@title Even Cycle Graphs Have a Proper Two-Coloring
@concept two_coloring
@difficulty medium
@preamble
`if p then a else b` is `a` when `p` holds and `b` when it fails; `if_pos h` and `if_neg h`
rewrite it, for `h : p` and `h : ¬ p`. `by_cases h : p` splits a proof into the case of `h : p`
and that of `h : ¬ p`. Inside a function applied to a vertex, `(fun v => …) u`, `rw` does not
find the `if`, but `simp only` does:
```lean
example (k : ℕ) : (fun j => if j % 2 = 0 then j else j + 1) k % 2 = 0 := by
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
    exact h
  · simp only [if_neg h]
    omega
```
@description
Recall that `cycle (2 * m + 1)` is the cycle graph on 2m + 4 vertices. Show that coloring its even
vertices with 0 and its odd ones with 1 is a proper coloring.
-/
theorem cycle_two_mul_add_one_isProperColoring (m : ℕ) :
    IsProperColoring (cycle (2 * m + 1)) 2 (fun v => if v.val % 2 = 0 then 0 else 1) := by
  intro u v h
  simp only [cycle] at h
  by_cases hu : u.val % 2 = 0
  · have hv : ¬ v.val % 2 = 0 := by omega
    simp only [if_pos hu, if_neg hv]
    omega
  · have hv : v.val % 2 = 0 := by omega
    simp only [if_neg hu, if_pos hv]
    omega

/--
@problem is_bipartition_of_is_proper_coloring
@title A Two-Coloring Gives a Bipartition
@concept two_coloring
@difficulty medium
@preamble
The vertices colored 0 form one side, and those colored 1 the other: one half of the equivalence
the introduction states. `omega` knows that each element of `Fin 2` has the value 0 or 1.
@description
Show that if `c` is a proper coloring of `G` with two colors, then the vertices colored 0 and the
others form a bipartition of `G`.
-/
theorem isBipartition_of_isProperColoring {V : Type} {G : SimpleGraph V} {c : V → Fin 2}
    (hc : IsProperColoring G 2 c) : IsBipartition G (fun v => c v = 0) := by
  intro u v h
  have hne : ¬ c u = c v := hc u v h
  omega

/--
@problem is_proper_coloring_of_is_bipartition
@title A Bipartition Gives a Two-Coloring
@concept two_coloring
@difficulty medium
@preamble
Conversely, a bipartition `P` colors the vertices: 0 where `P` holds and 1 where it fails. To
compute `if P v then 0 else 1`, Lean must decide `P v` for each vertex: the argument
`[DecidablePred P]` supplies that, as `[DecidableRel G.Adj]` does for adjacency.
@description
Show that if `P` is a bipartition of `G`, then coloring with 0 the vertices where `P` holds and
with 1 the others is a proper coloring of `G`.
-/
theorem isProperColoring_of_isBipartition {V : Type} {G : SimpleGraph V} {P : V → Prop}
    [DecidablePred P] (h : IsBipartition G P) :
    IsProperColoring G 2 (fun v => if P v then 0 else 1) := by
  intro u v huv
  have huv' := h u v huv
  by_cases hu : P u
  · have hv : ¬ P v := huv'.mp hu
    simp only [if_pos hu, if_neg hv]
    omega
  · have hv : P v := by
      by_contra hv
      exact hu (huv'.mpr hv)
    simp only [if_neg hu, if_pos hv]
    omega

/-!
@problem define_to_coloring
@title The Translation to Mathlib's Colorings
@concept two_coloring
@difficulty easy
@preamble
Mathlib has colorings too: `G.Coloring α` is the type of proper colorings of `G` with colors in
`α`. One is built from a function and the proof that it is proper:
```lean
#check SimpleGraph.Coloring.mk
  -- (color : V → α) (valid : ∀ {v w : V}, G.Adj v w → color v ≠ color w) : G.Coloring α
```
In `valid` the vertices are implicit, while yours are explicit.
@description
Define `toColoring c h`, Mathlib's coloring with the colors of `c`, from a proof `h` that `c` is a
proper coloring.
-/

def toColoring {V : Type} {G : SimpleGraph V} {k : ℕ} (c : V → Fin k)
    (h : IsProperColoring G k c) : G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c (fun hadj => h _ _ hadj)

/-- @spec -/
example {V : Type} {G : SimpleGraph V} {k : ℕ} (c : V → Fin k) (h : IsProperColoring G k c)
    (v : V) : toColoring c h v = c v := rfl

/-! @end -/

/--
@problem p4_colorable_two
@title The Path Graph Is Two-Colorable in Mathlib
@concept two_coloring
@kind example
@difficulty medium
@preamble
Mathlib calls a graph colorable with n colors when it has a coloring with them:
```lean
def Colorable (G : SimpleGraph V) (n : ℕ) : Prop := Nonempty (G.Coloring (Fin n))
```
so `⟨col⟩` proves `G.Colorable 2` from `col : G.Coloring (Fin 2)`. Here your theorems about
bipartitions and colorings meet Mathlib's notion. An argument `[DecidablePred P]` asks Lean to
decide `P v`; it does so by itself when `P v` is an equation or an inequality between natural
numbers, such as `v.val = 0` or `v.val < 2`.
@description
Show that `P4` is colorable with two colors, in Mathlib's sense.
-/
theorem P4.colorable_two : P4.Colorable 2 := by
  have hP : IsBipartition P4 (fun v => v.val % 2 = 0) := by
    intro u v h
    simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at h
    omega
  exact ⟨toColoring _ (isProperColoring_of_isBipartition hP)⟩

/-!
@problem servers_colorable_two
@title A Network of Servers and Clients Is Two-Colorable
@concept two_coloring
@kind example
@difficulty medium
@preamble
`servers`, given below, links each of two servers, 0 and 1, to each of three clients, 2, 3 and 4,
and links no two servers and no two clients:
```tikz Two servers 0, 1 on top and three clients 2, 3, 4 below, each server joined to each client.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0.6, 1.2) {0}; \node[v] (v1) at (1.8, 1.2) {1};
\node[v] (v2) at (0, 0) {2}; \node[v] (v3) at (1.2, 0) {3}; \node[v] (v4) at (2.4, 0) {4};
\foreach \s in {0, 1} \foreach \c in {2, 3, 4} \draw (v\s) -- (v\c); \end{tikzpicture}
```
@description
Show that `servers` is colorable with two colors, in Mathlib's sense.
-/

/-- @given -/
def servers : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

theorem servers_colorable_two : servers.Colorable 2 := by
  have hP : IsBipartition servers (fun v => v.val < 2) := by
    intro u v h
    simp only [servers] at h
    omega
  exact ⟨toColoring _ (isProperColoring_of_isBipartition hP)⟩

/-! @end -/

/-!
@concept odd_cycle
@title Odd Cycles
@kind theorem
Along a walk in a bipartite graph the sides alternate, so after an odd number of steps a walk is
on the other side from where it started. A cycle graph with an odd number of vertices has a cycle
of odd length, so it has no bipartition, and no proper two-coloring. In fact a graph is bipartite
exactly when it has no cycle of odd length, a theorem we do not prove here. The smallest cycle
graph with an odd number of vertices is the triangle, and the next is the cycle graph on five
vertices, `0` to `4`:
```tikz Five circles 0 to 4 on a pentagon, each joined to the next and 4 to 0.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3, 4} \node[v] (v\i) at ({90 - 72*\i}:1.3) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v4) -- (v0); \end{tikzpicture}
```
-/

/-!
@problem cycle_two_not_bipartite
@title The Cycle Graph on Five Vertices Is Not Bipartite
@concept odd_cycle
@difficulty medium
@preamble
`cycle 2` is the cycle graph on five vertices, and its instance, given below, lets `decide` prove
an adjacency of it. Your `IsBipartition.iff_of_adj_of_adj` is cited by dot notation,
`h.iff_of_adj_of_adj h1 h2` for `h : IsBipartition G P`. Two equivalences chain: for
`e1 : a ↔ b` and `e2 : b ↔ c`, `e1.trans e2 : a ↔ c`. Chained around the ring, the
equivalences make `P 0` equivalent to its own negation.
@description
Show that no property `P` of the vertices of `cycle 2` is a bipartition of it.
-/

/-- @given -/
instance : DecidableRel (cycle 2).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem cycle_two_not_isBipartition (P : Fin 5 → Prop) : ¬ IsBipartition (cycle 2) P := by
  intro h
  have h02 := h.iff_of_adj_of_adj (by decide : (cycle 2).Adj 0 1) (by decide : (cycle 2).Adj 1 2)
  have h24 := h.iff_of_adj_of_adj (by decide : (cycle 2).Adj 2 3) (by decide : (cycle 2).Adj 3 4)
  have h00 := h02.trans (h24.trans (h 4 0 (by decide)))
  by_cases h0 : P 0
  · exact h00.mp h0 h0
  · exact h0 (h00.mpr h0)

/-! @end -/

/--
@problem not_colorable_two_of_forall_not_is_bipartition
@title No Bipartition, No Two-Coloring
@concept odd_cycle
@difficulty medium
@preamble
If the exams of a term cannot be split into two sides with every conflict running across, then
two time slots never suffice. The same holds of every graph, whatever its vertices. A coloring
`col : G.Coloring α` keeps adjacent vertices apart: for `h : G.Adj u v`, `col.valid h` proves
`col u ≠ col v`.
@description
Show that if no property `P` of the vertices of `G` is a bipartition of `G`, then `G` is not
colorable with two colors, in Mathlib's sense.
-/
theorem not_colorable_two_of_forall_not_isBipartition {V : Type} {G : SimpleGraph V}
    (h : ∀ P, ¬ IsBipartition G P) : ¬ G.Colorable 2 := by
  intro hc
  obtain ⟨col⟩ := hc
  exact h _ (isBipartition_of_isProperColoring (fun u v huv => col.valid huv))

/--
@problem top_three_not_colorable_two
@title The Triangle Has No Proper Two-Coloring
@concept odd_cycle
@kind example
@difficulty medium
@preamble
Mathlib's complete graph on three vertices is a triangle, the cycle graph on three vertices. Like
the cycle graph on five vertices, it has no bipartition, so by the previous problem it has no
proper two-coloring. `decide` proves an adjacency in `⊤` with no instance given.
@description
Show that Mathlib's complete graph `⊤` on the vertices of `Fin 3` is not colorable with two colors.
-/
theorem top_three_not_colorable_two : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  apply not_colorable_two_of_forall_not_isBipartition
  intro P h
  have h02 := h.iff_of_adj_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have h00 := h02.trans (h 2 0 (by decide))
  by_cases h0 : P 0
  · exact h00.mp h0 h0
  · exact h0 (h00.mpr h0)

/-!
@problem exam_rings
@title Scheduling Exams Around a Ring
@concept odd_cycle
@kind example
@difficulty hard
@preamble
This problem draws on the whole section. Two exams that share a student cannot share a time slot.
When the exams sit in a ring, each sharing a student with the next, the conflicts form a cycle
graph, and a schedule with two slots is a proper two-coloring. The instance given below decides
adjacency in `cycle 3`, and Lean reads `cycle (2 * 1 + 1)` as `cycle 3`.
@description
Show that six exams in a ring, `cycle 3`, fit in two slots; that five, `cycle 2`, do not; and that
in every proper two-coloring of `cycle 3`, the exams 0 and 2 get the same color.
-/

/-- @given -/
instance : DecidableRel (cycle 3).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem exam_rings : (cycle 3).Colorable 2 ∧ ¬ (cycle 2).Colorable 2 ∧
    ∀ c : Fin 6 → Fin 2, IsProperColoring (cycle 3) 2 c → c 0 = c 2 := by
  have h6 : (cycle 3).Colorable 2 := ⟨toColoring _ (cycle_two_mul_add_one_isProperColoring 1)⟩
  have h5 : ¬ (cycle 2).Colorable 2 :=
    not_colorable_two_of_forall_not_isBipartition cycle_two_not_isBipartition
  have h02 : ∀ c : Fin 6 → Fin 2, IsProperColoring (cycle 3) 2 c → c 0 = c 2 := by
    intro c hc
    have e1 : c 0 ≠ c 1 := hc 0 1 (by decide)
    have e2 : c 1 ≠ c 2 := hc 1 2 (by decide)
    omega
  exact ⟨h6, h5, h02⟩

/-! @end -/

end GraphTheory
