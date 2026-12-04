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
/-! @section Connectivity -/

namespace GraphTheory

/-!
@concept walk
@title Walks
@kind theorem
A neighborhood is where a vertex reaches in one step; to go further, we step again. To travel
through a network is to go from machine to machine along links. A *walk* in a graph is
such a journey: a list of vertices, each adjacent to the next. It goes *from* its first vertex
*to* its last, and its *length* is its number of steps, the edges it takes. A walk may take an
edge or visit a vertex more than once, and a walk of length 0 stays at its one vertex. A vertex
`w` is *reachable* from `u` when some walk goes from `u` to `w`. In the graph where `v` is joined
to `a`, `b` and `c`, and `c` to `d`, the arrows mark a walk from `a` to `d` of length 3, through
`v` and `c`:
```tikz Dots v, a, b, c, d: v joined to a, b and c, c to d; arrows from a to v, v to c, c to d.
\begin{tikzpicture}[p/.style={circle, fill, inner sep=1.5pt}]
\node[p, label=above:v] (v) at (0, 0) {}; \node[p, label=below:a] (a) at (-1.2, -1) {};
\node[p, label=below:b] (b) at (0, -1.2) {}; \node[p, label=below:c] (c) at (1.2, -1) {};
\node[p, label=above:d] (d) at (2.4, -0.2) {};
\draw (v) -- (b); \draw[->] (a) -- (v); \draw[->] (v) -- (c); \draw[->] (c) -- (d);
\end{tikzpicture}
```
A walk is *closed* when it ends where it began. A walk that repeats no edge, or no vertex, has a
name of its own, and books disagree on the names. We follow Mathlib, whose names differ from those
of Rosen's *Discrete Mathematics and Its Applications*, a standard textbook:

| here | a walk that | Rosen |
|---|---|---|
| trail | repeats no edge | simple path |
| circuit | is a closed trail of positive length | simple circuit |
| path | repeats no vertex | (no name) |
| cycle | is a circuit repeating no vertex but its ends | (no name) |

Rosen calls every walk a path, so its "simple path"
is a trail here, not a path. Since a path is now a walk, the graph `path4` of the graphs section
and `P4`, its translation to Mathlib below, keep the name *path graph*: their edges form one path
through all their vertices.
-/

/-!
@problem p4_reachable_zero_three
@title 3 Is Reachable from 0
@concept walk
@difficulty easy
@preamble
Mathlib's walks run in its own graphs, so from here on we use `P4`, the translation of `path4`,
given below. Its instance lets `decide`, which settles a proposition by computing, prove an
adjacency of `P4`: each is an `∨` of equations.

Mathlib's walks are built by two constructors:
```lean
inductive Walk : V → V → Type
  | nil {u : V} : Walk u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk v w) : Walk u w
```
`G.Walk u v` is the type of the walks from `u` to `v`. Where that type is known, `.nil` is the
walk that stays at `u`, and `.cons h p` takes the step `h` from `u` to `v`, then the walk `p`.
Lean cannot find the vertex `v` from `.cons` alone, so write each step with its type.

`G.Reachable u v` is `Nonempty (G.Walk u v)`: some walk from `u` to `v` exists. `⟨p⟩` proves it
from a walk `p`:
```lean
example : P4.Reachable 1 0 := ⟨.cons (by decide : P4.Adj 1 0) .nil⟩
```
@description
Show that 3 is reachable from 0 in `P4`.
-/

/-- @given -/
def P4 : SimpleGraph (Fin 4) := path4.toSimpleGraph

/-- @given -/
instance : DecidableRel P4.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem P4.reachable_zero_three : P4.Reachable 0 3 := by
  exact ⟨.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2)
    (.cons (by decide : P4.Adj 2 3) .nil))⟩

/-! @end -/

/--
@problem p4_reachable_three_zero
@title 0 Is Reachable from 3
@concept walk
@difficulty easy
@preamble
A walk can be taken backwards. For `p : G.Walk u v`, `p.reverse` is the walk from `v` to `u`
through the same vertices in the opposite order. To use a proof `h : G.Reachable u v`, take its
walk out of it: `obtain ⟨p⟩ := h` gives a walk `p` from `u` to `v`.
@description
Show that 0 is reachable from 3 in `P4`.
-/
theorem P4.reachable_three_zero : P4.Reachable 3 0 := by
  obtain ⟨p⟩ := P4.reachable_zero_three
  exact ⟨p.reverse⟩

/--
@problem exists_closed_walk_length_two_mul
@title A Closed Walk of Twice the Length
@concept walk
@difficulty easy
@preamble
A walk from `u` to `v` followed by a walk from `v` to `w` is a walk from `u` to `w`. For
`p : G.Walk u v` and `q : G.Walk v w`, Mathlib writes it `p.append q`. The length of a walk `p`
is `p.length`, and two theorems of Mathlib give the lengths of the new walks:
```lean
#check SimpleGraph.Walk.length_reverse  -- p.reverse.length = p.length
#check SimpleGraph.Walk.length_append   -- (p.append q).length = p.length + q.length
```
Dot notation reaches them: `p.length_reverse` is `SimpleGraph.Walk.length_reverse p`.
@description
Show that if a walk of length `k` goes from `u` to `v`, then a closed walk of length `2 * k`
goes from `u` back to `u`.
-/
theorem exists_closed_walk_length_two_mul {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∃ q : G.Walk u u, q.length = 2 * p.length := by
  have h := p.length_append p.reverse
  rw [p.length_reverse] at h
  exact ⟨p.append p.reverse, by omega⟩

/--
@problem p4_get_vert_one
@title A Walk from 0 Steps First to 1
@concept walk
@difficulty medium
@preamble
For a walk `p` and a natural number `i`, `p.getVert i` is the vertex `p` is at after `i` steps.
Two theorems of Mathlib describe it:
```lean
#check SimpleGraph.Walk.getVert_zero
  -- p.getVert 0 = u
#check SimpleGraph.Walk.adj_getVert_succ
  -- i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1))
```
In `p.adj_getVert_succ h`, the number `i` is implicit: Lean reads it from `h : i < p.length`.
Lean sees through `P4`: `P4.Adj u v` is `path4.Adj u v`. You found the neighbors of 0 in `path4`
(`path4_adj_zero_iff`).
@description
Show that a walk in `P4` from 0 that takes at least one step is at 1 after its first step.
-/
theorem P4.getVert_one {v : Fin 4} (p : P4.Walk 0 v) (hp : 0 < p.length) : p.getVert 1 = 1 := by
  have h := p.adj_getVert_succ hp
  rw [p.getVert_zero] at h
  exact (path4_adj_zero_iff _).mp h

/--
@problem not_reachable_of_forall_not_adj
@title A Vertex with No Neighbors Reaches No Other Vertex
@concept walk
@difficulty medium
@preamble
A machine with no links reaches no other machine. The last section counted a vertex's neighbors;
here a vertex has none. A walk of length 0 stays where it is; Mathlib's theorem says so:
```lean
#check SimpleGraph.Walk.eq_of_length_eq_zero  -- p.length = 0 → u = v
```
@description
Show that a vertex `v` with no neighbors in `G` reaches no vertex `u` other than `v`.
-/
theorem not_reachable_of_forall_not_adj {V : Type} (G : SimpleGraph V) {u v : V}
    (hv : ∀ w, ¬ G.Adj v w) (hne : v ≠ u) : ¬ G.Reachable v u := by
  intro h
  obtain ⟨p⟩ := h
  have hlen : p.length ≠ 0 := fun h0 => hne (p.eq_of_length_eq_zero h0)
  have h1 := p.adj_getVert_succ (by omega : 0 < p.length)
  rw [p.getVert_zero] at h1
  exact hv _ h1

/--
@problem p4_reachable_zero
@title Every Vertex of the Path Graph Is Reachable from 0
@concept walk
@difficulty easy
@preamble
For `v : Fin 4`, `fin_cases v` splits a goal about `v` into four, one for each value of `v`. Lean
shows each value by its fields, `2` as `(fun i ↦ i) ⟨2, ⋯⟩`, which is still `2`. Mathlib proves
that every vertex reaches itself, by the walk of length 0: `SimpleGraph.Reachable.refl u`
proves `G.Reachable u u`.
@description
Show that every vertex of `P4` is reachable from 0.
-/
theorem P4.reachable_zero (v : Fin 4) : P4.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact ⟨.cons (by decide : P4.Adj 0 1) .nil⟩
  · exact ⟨.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2) .nil)⟩
  · exact P4.reachable_zero_three

/-!
@concept connected
@title Connected Graphs
@kind theorem
A network in which every machine can reach every other is in one piece. A graph is *connected*
when it has a vertex and every vertex is reachable from every other. Rosen asks only for a walk
between every two distinct vertices, since his graphs always have a vertex. Ours may have none,
so, like Mathlib, we also ask for one. `path4` is connected. The graph with vertices 0, 1, 2, 3
and the edges 0–1 and 2–3 is not: no walk goes from 0 to 2.
```tikz Four circles 0 to 3 in a row: 0 joined to 1, 2 joined to 3, and no edge between 1 and 2.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3} \node[v] (v\i) at (1.2*\i, 0) {\i};
\draw (v0) -- (v1) (v2) -- (v3); \end{tikzpicture}
```
To show that a vertex cannot be reached, no single walk will do: we need a statement about every
walk. One way is a property of vertices that every edge carries over, from one end to the other.
A walk from a vertex with the property takes it along, step by step, so every vertex reachable
from one with the property has it.
-/

/--
@problem p4_connected
@title The Path Graph Is Connected
@concept connected
@difficulty medium
@preamble
Mathlib defines connectedness so:
```lean
def Preconnected (G : SimpleGraph V) : Prop := ∀ u v, G.Reachable u v
structure Connected (G : SimpleGraph V) : Prop where
  preconnected : G.Preconnected
  [nonempty : Nonempty V]
```
The second field asks for a vertex. It is an instance, which Lean finds for `Fin 4`, so
`⟨h⟩` proves `G.Connected` from `h : G.Preconnected`. For `h : G.Reachable u v` and
`h' : G.Reachable v w`, Mathlib proves `h.symm : G.Reachable v u` and
`h.trans h' : G.Reachable u w`.
@description
Show that `P4` is connected.
-/
theorem P4.connected : P4.Connected := by
  have h : P4.Preconnected := by
    intro u v
    exact (P4.reachable_zero u).symm.trans (P4.reachable_zero v)
  exact ⟨h⟩

/-!
@problem two_edges_not_connected
@title The Graph of Two Separate Edges Is Not Connected
@concept connected
@difficulty medium
@preamble
`twoEdges`, given below, is the graph on 0, 1, 2, 3 with the edges 0–1 and 2–3: two vertices are
adjacent when their values add up to 1 or to 5. Besides Mathlib, this subject comes with a small
library of its own. It proves the theorem `reachable_closed`, which you use and never prove. It says
that a property `S` of vertices passes along walks when every edge carries it over:
```lean
theorem reachable_closed (S : V → Prop) (hS : ∀ u v, G.Adj u v → S u → S v)
    (h : G.Reachable u v) (hu : S u) : S v
```
@description
Show that `twoEdges` is not connected.
-/

/-- @given -/
def twoEdges : SimpleGraph (Fin 4) where
  Adj i j := i.val + j.val = 1 ∨ i.val + j.val = 5
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

theorem twoEdges_not_connected : ¬ twoEdges.Connected := by
  intro hc
  have hS : ∀ u v, twoEdges.Adj u v → u.val < 2 → v.val < 2 := by
    intro u v h hu
    simp only [twoEdges] at h
    omega
  have h := reachable_closed (fun v => v.val < 2) hS (hc.preconnected 0 2) (by omega)
  omega

/-! @end -/

/--
@problem empty_graph_fin_two_not_connected
@title The Empty Graph on Two Vertices Is Not Connected
@concept connected
@kind example
@difficulty easy
@preamble
Two machines with no link between them cannot reach each other. The empty graph `emptyGraph V`
has no edges at all, and neither has its translation: Lean sees through both definitions, so an
adjacency `(emptyGraph V).toSimpleGraph.Adj u v` is `False`. Your `not_reachable_of_forall_not_adj`,
from earlier in this section, is in the context.
@description
Show that the translation of the empty graph on the two vertices of `Fin 2` is not connected.
-/
theorem emptyGraph_fin_two_not_connected : ¬ (emptyGraph (Fin 2)).toSimpleGraph.Connected := by
  intro hc
  have hv : ∀ w, ¬ (emptyGraph (Fin 2)).toSimpleGraph.Adj 0 w := by
    intro w h
    exact h
  exact not_reachable_of_forall_not_adj _ hv (by omega) (hc.preconnected 0 1)

/--
@problem top_exists_walk_length_le_one
@title Two Vertices of a Complete Graph Are at Most One Step Apart
@concept connected
@kind example
@difficulty medium
@preamble
In a complete network every two different machines are linked directly, so a message needs at
most one step. `obtain h | h : P ∨ Q := by omega` splits a proof in two, with `h : P` in one
case and `h : Q` in the other, whenever `omega` proves `P ∨ Q`. It does so for elements of any
`Fin n`, as here in `Fin 3`:
```lean
example (u v : Fin 3) : u < v ∨ v ≤ u := by omega
```
`simp` computes the length of a walk built from `.nil` and `.cons`.
@description
Show that in Mathlib's complete graph `⊤` on the vertices of `Fin n`, every two vertices are
joined by a walk of length at most 1.
-/
theorem top_exists_walk_length_le_one {n : ℕ} (u v : Fin n) :
    ∃ p : (⊤ : SimpleGraph (Fin n)).Walk u v, p.length ≤ 1 := by
  obtain huv | huv : u = v ∨ u ≠ v := by omega
  · cases huv
    exact ⟨.nil, by simp⟩
  · have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := by
      rw [SimpleGraph.top_adj]
      exact huv
    exact ⟨.cons hadj .nil, by simp⟩

/--
@problem star_connected
@title A Star Is Connected
@concept connected
@kind example
@difficulty medium
@preamble
A star network stays in one piece while its hub works. The hub of `star n` is `⟨0, h⟩` for a
proof `h` of `0 < n + 2`. `omega` does not see the value of `⟨0, h⟩`, but it uses a hypothesis
`u.val = 0` about a vertex `u`, so name the hub first. Here is how the vertex with value 2 of
`Fin (n + 3)` is named:
```lean
example (n : ℕ) : ∃ u : Fin (n + 3), u.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
```
`obtain ⟨u, hu⟩` takes such a vertex out of an `∃`.
@description
Show that `star n` is connected.
-/
theorem star_connected (n : ℕ) : (star n).Connected := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 2), u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have h : ∀ v, (star n).Reachable u v := by
    intro v
    obtain huv | huv : u = v ∨ u ≠ v := by omega
    · cases huv
      exact SimpleGraph.Reachable.refl u
    · have hadj : (star n).Adj u v := by
        simp only [star]
        omega
      exact ⟨.cons hadj .nil⟩
  exact ⟨fun v w => (h v).symm.trans (h w)⟩

/-!
@concept component
@title Components
@kind theorem
A graph that is not connected falls into pieces. The *component* of a vertex `v` consists of the
vertices reachable from `v`. Rosen's *connected component* is a graph: these vertices, with the
edges between them. A walk can be reversed, and two walks joined, so two vertices lie in the same
component exactly when one reaches the other. The components therefore divide the vertices without
overlap. A graph is connected exactly when it has one component. `twoEdges` is
the graph with the edges 0–1 and 2–3. It has two components, that of 0 and 1 and that of 2 and 3:
```tikz Circles 0 to 3 in a row: 0 joined to 1, 2 joined to 3, and an oval around each pair.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3} \node[v] (v\i) at (1.2*\i, 0) {\i};
\draw (v0) -- (v1) (v2) -- (v3);
\draw (0.6, 0) ellipse (1.1 and 0.5); \draw (3.0, 0) ellipse (1.1 and 0.5); \end{tikzpicture}
```
-/

/-!
@problem two_edges_component_zero_eq_one
@title 0 and 1 Lie in One Component
@concept component
@difficulty easy
@preamble
In Mathlib a component of `G` is a value of the type `G.ConnectedComponent`, not the set of its
vertices, and `G.connectedComponentMk v` is the component of `v`. Mathlib's theorem says when two
vertices have the same component:
```lean
#check SimpleGraph.ConnectedComponent.eq
  -- G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable u v
```
The instance given below lets `decide` prove an adjacency of `twoEdges`.
@description
Show that 0 and 1 lie in the same component of `twoEdges`.
-/

/-- @given -/
instance : DecidableRel twoEdges.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem twoEdges_component_zero_eq_one :
    twoEdges.connectedComponentMk 0 = twoEdges.connectedComponentMk 1 := by
  rw [SimpleGraph.ConnectedComponent.eq]
  exact ⟨.cons (by decide : twoEdges.Adj 0 1) .nil⟩

/-! @end -/

/--
@problem two_edges_component_zero_ne_two
@title 0 and 2 Lie in Different Components
@concept component
@difficulty medium
@preamble
The components of 0 and 1 in `twoEdges` are the same. Those of 0 and 2 are not. That takes an
argument about every walk, which `reachable_closed` gives once more.
@description
Show that 0 and 2 lie in different components of `twoEdges`.
-/
theorem twoEdges_component_zero_ne_two :
    twoEdges.connectedComponentMk 0 ≠ twoEdges.connectedComponentMk 2 := by
  intro h
  rw [SimpleGraph.ConnectedComponent.eq] at h
  have hS : ∀ u v, twoEdges.Adj u v → u.val < 2 → v.val < 2 := by
    intro u v h hu
    simp only [twoEdges] at h
    omega
  have h2 := reachable_closed (fun v => v.val < 2) hS h (by omega)
  omega

/--
@problem star_component_eq
@title The Vertices of a Star Lie in One Component
@concept component
@kind example
@difficulty easy
@preamble
A graph is connected exactly when it has one component. The star network is connected.
@description
Show that any two vertices of `star n` lie in the same component.
-/
theorem star_component_eq {n : ℕ} (u v : Fin (n + 2)) :
    (star n).connectedComponentMk u = (star n).connectedComponentMk v := by
  rw [SimpleGraph.ConnectedComponent.eq]
  exact (star_connected n).preconnected u v

/-!
@problem three_parts
@title A Network That Is Not Connected
@concept component
@kind example
@difficulty hard
@preamble
This problem draws on the whole section. `threeParts`, given below with its instance, is a network
of six machines: 0, 1 and 2 in a row, a link from 3 to 4, and 5 on its own.
```tikz Six circles: 0, 1, 2 joined in a row; 3 joined to 4; and 5 alone.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 0) {0}; \node[v] (v1) at (1.1, 0) {1}; \node[v] (v2) at (2.2, 0) {2};
\node[v] (v3) at (3.6, 0) {3}; \node[v] (v4) at (4.7, 0) {4}; \node[v] (v5) at (6.1, 0) {5};
\draw (v0) -- (v1) -- (v2); \draw (v3) -- (v4); \end{tikzpicture}
```
@description
Show that 0 reaches 2, that 0 and 3 lie in different components, that `threeParts` is not
connected, and that 5 does not reach 0.
-/

/-- @given -/
def threeParts : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1 = j.val ∧ j.val ≤ 2) ∨ (j.val + 1 = i.val ∧ i.val ≤ 2) ∨
    (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance : DecidableRel threeParts.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem threeParts_parts : threeParts.Reachable 0 2 ∧
    threeParts.connectedComponentMk 0 ≠ threeParts.connectedComponentMk 3 ∧
    ¬ threeParts.Connected ∧ ¬ threeParts.Reachable 5 0 := by
  have h02 : threeParts.Reachable 0 2 :=
    ⟨.cons (by decide : threeParts.Adj 0 1) (.cons (by decide : threeParts.Adj 1 2) .nil)⟩
  have hS : ∀ u v, threeParts.Adj u v → u.val < 3 → v.val < 3 := by
    intro u v h hu
    simp only [threeParts] at h
    omega
  have h03 : ¬ threeParts.Reachable 0 3 := by
    intro h
    have h3 := reachable_closed (fun v => v.val < 3) hS h (by omega)
    omega
  have hc : threeParts.connectedComponentMk 0 ≠ threeParts.connectedComponentMk 3 := by
    intro h
    rw [SimpleGraph.ConnectedComponent.eq] at h
    exact h03 h
  have hconn : ¬ threeParts.Connected := fun h => h03 (h.preconnected 0 3)
  have hv5 : ∀ w, ¬ threeParts.Adj 5 w := by
    intro w h
    simp only [threeParts] at h
    omega
  have h50 : ¬ threeParts.Reachable 5 0 := not_reachable_of_forall_not_adj _ hv5 (by decide)
  exact ⟨h02, hc, hconn, h50⟩

/-! @end -/

end GraphTheory
