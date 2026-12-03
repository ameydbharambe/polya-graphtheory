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
import MyContent.GraphTheory.Trees
/-! @section Euler Trails and Hamilton Paths -/

namespace GraphTheory

/-!
@concept hamilton
@title Hamilton Paths and Cycles
@kind theorem
A technician who must visit every server of a data center once, and only once, needs a route through
all the vertices of the network. A *Hamilton path* is a path, a walk that repeats no vertex, that
visits every vertex of the graph, each exactly once; a *Hamilton cycle* is a cycle that does,
returning to where it began. Not every graph has one, and no quick test says which do: deciding it
is one of the hard problems of computer science. In this graph, a square with a roof, the thick
edges form a Hamilton cycle, 4, 0, 3, 2, 1 and back to 4:
```tikz A square 0, 1, 2, 3 with a roof 4 joined to 0 and 1; the cycle 4, 0, 3, 2, 1, 4 thick.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 1.4) {0}; \node[v] (v1) at (1.4, 1.4) {1};
\node[v] (v2) at (1.4, 0) {2}; \node[v] (v3) at (0, 0) {3}; \node[v] (v4) at (0.7, 2.4) {4};
\draw (v0) -- (v1);
\draw[line width=1.6pt] (v4) -- (v0) -- (v3) -- (v2) -- (v1) -- (v4); \end{tikzpicture}
```
-/

/--
@problem p4_exists_hamilton_path
@title The Path Graph Has a Hamilton Path
@concept hamilton
@kind example
@difficulty medium
@preamble
Mathlib says that a walk `p` is Hamiltonian, `p.IsHamiltonian`, when every vertex `a` appears
exactly once in `p.support`, the list of vertices it passes through: `p.support.count a = 1`. Here
`l.count a` is the number of times `a` occurs in the list `l`. A Hamiltonian walk is a Hamilton
path. `p.IsHamiltonian` speaks of every vertex `a`, so `decide` cannot take it whole; once `a` is a
named vertex and `p` a walk built from `.cons` and `.nil`, that count is a computation.
@description
Show that some walk from 0 to 3 in `P4` is Hamiltonian.
-/
theorem P4.exists_isHamiltonian : ∃ p : P4.Walk 0 3, p.IsHamiltonian := by
  have h : (SimpleGraph.Walk.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2)
      (.cons (by decide : P4.Adj 2 3) .nil))).IsHamiltonian := by
    intro a
    fin_cases a <;> rfl
  exact ⟨_, h⟩

/-!
@problem ring4_is_cycle
@title The Walk Around a Cycle Graph Is a Cycle
@concept hamilton
@difficulty medium
@preamble
`ring4`, given below with the instance that decides adjacency in `cycle 1`, is the walk 0, 1, 2, 3
and back to 0 around the cycle graph on four vertices. Mathlib unfolds a cycle into simpler checks:
```lean
#check SimpleGraph.Walk.isCycle_def
  -- p.IsCycle ↔ p.IsTrail ∧ p ≠ nil ∧ p.support.tail.Nodup
#check SimpleGraph.Walk.isTrail_def
  -- p.IsTrail ↔ p.edges.Nodup
```
`p.edges` lists the edges `p` takes, each written `s(u, v)`, its ends in no order; `l.tail` is the
list `l` without its first entry, and `l.Nodup` says that the list `l` repeats nothing. `p ≠ nil`
says that `p` is not the walk that stays at its first vertex. `decide` checks each of these for a
walk of named vertices.
@description
Show that `ring4` is a cycle.
-/

/-- @given -/
instance : DecidableRel (cycle 1).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- @given -/
def ring4 : (cycle 1).Walk 0 0 :=
  .cons (by decide : (cycle 1).Adj 0 1) (.cons (by decide : (cycle 1).Adj 1 2)
    (.cons (by decide : (cycle 1).Adj 2 3) (.cons (by decide : (cycle 1).Adj 3 0) .nil)))

theorem ring4_isCycle : ring4.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by decide, by decide⟩

/-! @end -/

/--
@problem ring4_is_hamiltonian_cycle
@title The Walk Around a Cycle Graph Is a Hamilton Cycle
@concept hamilton
@difficulty medium
@preamble
A cycle passes its first vertex twice, at its start and at its end, so Mathlib asks the cycle's
*tail*, the walk after its first step, to be Hamiltonian. `p.IsHamiltonianCycle` has two parts,
`p.IsCycle` and `p.tail.IsHamiltonian`. A proof of it is a pair of proofs of these two parts: the
first is your `ring4_isCycle`. The tail is checked as in `P4.exists_isHamiltonian`.
@description
Show that `ring4` is a Hamilton cycle of `cycle 1`.
-/
theorem ring4_isHamiltonianCycle : ring4.IsHamiltonianCycle := by
  have h : ring4.tail.IsHamiltonian := by
    intro a
    fin_cases a <;> rfl
  exact ⟨ring4_isCycle, h⟩

/-!
@concept euler_trails
@title Euler Trails
@kind theorem
A snowplow that must clear every street of a town once, and only once, needs a route through all
the edges. An *Euler trail* is a walk that takes every edge of the graph exactly once, so a
trail in the sense of the connectivity section; an
*Euler circuit* is a closed one. Degrees rule many graphs out. A trail enters and leaves each
vertex it passes through, using two of its edges each time. So every vertex other than the
two ends has even degree, and along an Euler circuit every vertex does. In the square with a roof,
0 and 1 have degree 3 and the others degree 2, so an Euler trail must run between 0 and 1.
```tikz A square 0, 1, 2, 3 with a roof 4 joined to 0 and 1, each vertex labeled with its degree.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v, label=left:3] (v0) at (0, 1.4) {0}; \node[v, label=right:3] (v1) at (1.4, 1.4) {1};
\node[v, label=right:2] (v2) at (1.4, 0) {2}; \node[v, label=left:2] (v3) at (0, 0) {3};
\node[v, label=above:2] (v4) at (0.7, 2.4) {4};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v0); \draw (v0) -- (v4) -- (v1); \end{tikzpicture}
```
-/

/--
@problem top_four_not_is_eulerian
@title The Complete Graph on Four Vertices Has No Euler Trail
@concept euler_trails
@kind example
@difficulty medium
@preamble
Mathlib writes `p.IsEulerian` for a walk `p` that is an Euler trail: it takes every edge exactly
once, and Mathlib proves the parity of the degrees along it. `Even k` says that `k` is even, and
`decide` settles it for a number.
```lean
#check SimpleGraph.Walk.IsEulerian.even_degree_iff
  -- {x : V} (ht : p.IsEulerian) : Even (G.degree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v)
```
Here `p` runs from `u` to `v`. The vertex `x` is implicit; to name it, write `(x := a)`, as in
`hp.even_degree_iff (x := a)`.
@description
Show that no walk in Mathlib's complete graph `⊤` on `Fin 4` is an Euler trail.
-/
theorem top_four_not_isEulerian {u v : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk u v) :
    ¬ p.IsEulerian := by
  intro hp
  have hx : ∀ u v : Fin 4, ∃ x, x ≠ u ∧ x ≠ v := by decide
  obtain ⟨x, hxu, hxv⟩ := hx u v
  have h3 : ∀ y : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree y = 3 := by decide
  have he := (hp.even_degree_iff (x := x)).mpr (fun _ => ⟨hxu, hxv⟩)
  rw [h3 x] at he
  exact absurd he (by decide)

/--
@problem star_two_not_is_eulerian
@title The Star With Three Leaves Has No Euler Trail
@concept euler_trails
@kind example
@difficulty medium
@preamble
`star 2`, from the degree section, is the star network with the hub 0 and the three leaves 1, 2
and 3. Lean also has a `star` of its own, so a statement writes `SimpleGraph.Walk (star 2) u v`
where `(star 2).Walk u v` would leave it unsure which is meant.
@description
Show that no walk in `star 2` is an Euler trail.
-/
theorem star_two_not_isEulerian {u v : Fin 4} (p : SimpleGraph.Walk (star 2) u v) :
    ¬ p.IsEulerian := by
  intro hp
  have hx : ∀ u v : Fin 4, ∃ x, x ≠ u ∧ x ≠ v ∧ x ≠ 0 := by decide
  obtain ⟨x, hxu, hxv, hx0⟩ := hx u v
  have h1 : ∀ y : Fin 4, y ≠ 0 → (star 2).degree y = 1 := by decide
  have he := (hp.even_degree_iff (x := x)).mpr (fun _ => ⟨hxu, hxv⟩)
  rw [h1 x hx0] at he
  exact absurd he (by decide)

/-!
@problem house_has_euler_trail
@title The House Has an Euler Trail
@concept euler_trails
@kind example
@difficulty medium
@preamble
`house`, given below with the instance that decides its adjacency, is the square with a roof of
the figure: the square 0, 1, 2, 3, and the roof 4 joined to 0 and 1. `p.IsEulerian` says that
every edge `e` of the graph, `e ∈ G.edgeSet` (the set of the edges of `G`), occurs exactly once
in `p.edges`: `p.edges.count e = 1`. It speaks of every edge, so `decide` cannot take it whole;
`rw [SimpleGraph.Walk.IsEulerian]` writes it out, and then it is a computation. For the walk
along the one edge of `⊤` on `Fin 2`:
```lean
example : (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    .nil).IsEulerian := by
  rw [SimpleGraph.Walk.IsEulerian]
  decide
```
A walk of your own is written out inside the claim about it, as in `P4.exists_isHamiltonian`.
@description
Show that some walk from 0 to 1 in `house` is an Euler trail.
-/

/-- @given -/
def house : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1 = j.val ∧ j.val ≤ 3) ∨ (j.val + 1 = i.val ∧ i.val ≤ 3) ∨
    (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) ∨ (i.val = 4 ∧ j.val ≤ 1) ∨
    (j.val = 4 ∧ i.val ≤ 1)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance : DecidableRel house.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem house_exists_isEulerian : ∃ p : house.Walk 0 1, p.IsEulerian := by
  have h : (SimpleGraph.Walk.cons (by decide : house.Adj 0 4) (.cons (by decide : house.Adj 4 1)
      (.cons (by decide : house.Adj 1 0) (.cons (by decide : house.Adj 0 3)
      (.cons (by decide : house.Adj 3 2) (.cons (by decide : house.Adj 2 1)
      .nil)))))).IsEulerian := by
    rw [SimpleGraph.Walk.IsEulerian]
    decide
  exact ⟨_, h⟩

/-! @end -/

/-!
@problem house_hamilton_not_euler
@title The House Has a Hamilton Cycle and No Euler Circuit
@concept euler_trails
@kind example
@difficulty hard
@preamble
This problem draws on the whole section. `tour`, given below, is the walk 4, 0, 3, 2, 1 and back
to 4 around `house`, the thick cycle in the figure of Hamilton paths and cycles. A Hamilton cycle
visits every vertex once, an Euler circuit takes every edge once, and the house has the one and
not the other. An Euler circuit is an Eulerian walk `p : house.Walk u u`, one that returns to
where it began.
@description
Show that `tour` is a Hamilton cycle of `house`, and that no closed walk in `house` is an Euler
circuit.
-/

/-- @given -/
def tour : house.Walk 4 4 :=
  .cons (by decide : house.Adj 4 0) (.cons (by decide : house.Adj 0 3)
    (.cons (by decide : house.Adj 3 2) (.cons (by decide : house.Adj 2 1)
    (.cons (by decide : house.Adj 1 4) .nil))))

theorem tour_isHamiltonianCycle_and_not_isEulerian :
    tour.IsHamiltonianCycle ∧ ∀ (u : Fin 5) (p : house.Walk u u), ¬ p.IsEulerian := by
  have hc : tour.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, by decide, by decide⟩
  have ht : tour.tail.IsHamiltonian := by
    intro a
    fin_cases a <;> rfl
  constructor
  · exact ⟨hc, ht⟩
  · intro u p hp
    have he := (hp.even_degree_iff (x := 0)).mpr (fun h => absurd rfl h)
    have h3 : house.degree 0 = 3 := by decide
    rw [h3] at he
    exact absurd he (by decide)

/-! @end -/

end GraphTheory
