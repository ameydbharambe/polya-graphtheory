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
import MyContent.GraphTheory.Euler
import MyContent.GraphTheory.Counting
/-! @section Coloring -/

namespace GraphTheory

/-!
@concept too_few_colors
@title The Chromatic Number
@kind theorem
In the bipartite section, two time slots were two colors. Often more are needed, and the question
becomes how few suffice. The fewest colors a graph needs is its *chromatic number*. One coloring
shows that its colors suffice; to show that fewer do not, we must argue about every coloring. In the
complete graph on four vertices every two vertices are adjacent, and four colors color it properly,
one for each vertex. The figure writes each vertex's color, `0` to `3`, beside it:
```tikz The complete graph on four vertices: four circles, each with its color 0 to 3 beside it.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=3pt}]
\node[v, label=left:0] (v0) at (0, 1.4) {}; \node[v, label=right:1] (v1) at (1.4, 1.4) {};
\node[v, label=right:2] (v2) at (1.4, 0) {}; \node[v, label=left:3] (v3) at (0, 0) {};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v0) (v0) -- (v2) (v1) -- (v3); \end{tikzpicture}
```
-/

/--
@problem card_le_of_is_proper_coloring_top
@title A Proper Coloring of the Complete Graph Needs a Color per Vertex
@concept too_few_colors
@difficulty medium
@preamble
In Mathlib's complete graph `⊤`, two vertices are adjacent exactly when they differ:
`⊤.Adj a b` unfolds to `a ≠ b`. Your `IsProperColoring G k c`, from the bipartite section, says
that `c u ≠ c v` whenever `G.Adj u v`. An injective map from `α` to `β` shows that `β` has at
least as many elements as `α`. Mathlib states this for finite types,
where `Fintype.card α` is the number of elements of `α`, as `#s` is for a finite set:
```lean
#check Fintype.card_le_of_injective
  -- (f : α → β) → Function.Injective f → Fintype.card α ≤ Fintype.card β
```
`Fin n` is finite, and `Fintype.card_fin` says that `Fintype.card (Fin n)` is `n`.
@description
Show that a proper coloring of the complete graph on `Fin n` with `k` colors has `n ≤ k`.
-/
theorem card_le_of_isProperColoring_top {n k : ℕ} {c : Fin n → Fin k}
    (h : IsProperColoring ⊤ k c) : n ≤ k := by
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    exact h a b hne hab
  have hle := Fintype.card_le_of_injective c hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/--
@problem top_fin_succ_chromatic
@title The Complete Graph on n + 1 Vertices Has Chromatic Number n + 1
@concept too_few_colors
@kind example
@difficulty medium
@preamble
Here fewer colors cannot do: n + 1 exams that all conflict need n + 1 slots. A coloring `col` in
Mathlib's sense is a proper coloring in yours, by `col.valid`, and your `toColoring` turns one of
yours into Mathlib's, both as in the bipartite section.
@description
Show that the complete graph on `Fin (n + 1)` is colorable with `n + 1` colors and not with `n`,
in Mathlib's sense.
-/
theorem top_fin_succ_colorable_and_not_colorable (n : ℕ) :
    (⊤ : SimpleGraph (Fin (n + 1))).Colorable (n + 1) ∧
      ¬ (⊤ : SimpleGraph (Fin (n + 1))).Colorable n := by
  have hc : IsProperColoring (⊤ : SimpleGraph (Fin (n + 1))) (n + 1) (fun v => v) :=
    fun u v huv => huv
  have hn : ¬ (⊤ : SimpleGraph (Fin (n + 1))).Colorable n := by
    intro h
    obtain ⟨col⟩ := h
    have hle := card_le_of_isProperColoring_top (fun u v huv => col.valid huv)
    omega
  exact ⟨⟨toColoring _ hc⟩, hn⟩

/--
@problem cycle_two_chromatic_three
@title The Cycle Graph on Five Vertices Needs Three Colors
@concept too_few_colors
@kind example
@difficulty medium
@preamble
Five exams sit in a ring, each sharing a student with the next: their conflicts form `cycle 2`. Its
chromatic number is 3: three colors suffice and two do not. That two do not, the bipartite section
proved, in `cycle_two_not_isBipartition` and `not_colorable_two_of_forall_not_isBipartition`.
`decide` checks a proposed `IsProperColoring` of `cycle 2` only once the definition is unfolded.

Mathlib writes the chromatic number of `G` as `G.chromaticNumber`. Its theorem
`SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable` says that `G.chromaticNumber = n + 1`
exactly when `G.Colorable (n + 1)` and `¬ G.Colorable n`: what your last theorem proved for the
complete graph, and what this one proves for `cycle 2`.
@description
Show that `cycle 2` is colorable with three colors and not with two, in Mathlib's sense.
-/
theorem cycle_two_colorable_three_not_two :
    (cycle 2).Colorable 3 ∧ ¬ (cycle 2).Colorable 2 := by
  have hc : IsProperColoring (cycle 2) 3
      (fun v => if v.val = 4 then 2 else if v.val % 2 = 0 then 0 else 1) := by
    rw [IsProperColoring]
    decide
  have h2 : ¬ (cycle 2).Colorable 2 :=
    not_colorable_two_of_forall_not_isBipartition cycle_two_not_isBipartition
  exact ⟨⟨toColoring _ hc⟩, h2⟩

end GraphTheory
