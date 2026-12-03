import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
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
import MyContent.GraphTheory.Coloring
import MyContent.GraphTheory.SpecialGraphs
/-! @section Isomorphism Invariants -/

namespace GraphTheory

open Finset

/-!
@concept degree_invariant
@title Degree as an Invariant
@kind theorem
Isomorphic graphs have the same degrees: each vertex has the degree of its image. The isomorphism
section cited this from Mathlib. Here we prove it for your own `Iso`, from neighborhoods, since the
degree of a vertex is the size of its neighborhood. Two graphs are not isomorphic when one has a
vertex whose degree no vertex of the other has. In the figure, the vertex `0` of `star 2` has
degree 3, and every vertex of `P4` has degree at most 2.
```tikz Left, star 2: 0 joined to 1, 2 and 3. Right, P4: 0 to 3 in a row, each joined to the next.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (h) at (0, 0) {0};
\node[v] (l1) at (90:1.3) {1}; \node[v] (l2) at (210:1.3) {2}; \node[v] (l3) at (330:1.3) {3};
\draw (h) -- (l1) (h) -- (l2) (h) -- (l3);
\foreach \i in {0, 1, 2, 3} \node[v] (p\i) at (2.6 + 1.2*\i, 0) {\i};
\draw (p0) -- (p1) -- (p2) -- (p3); \end{tikzpicture}
```
-/

/--
@problem iso_injective
@title An Isomorphism Is Injective
@concept degree_invariant
@difficulty easy
@preamble
Your `Iso` from the isomorphism section has five fields. For `e : Iso G H`, one of them says:
```lean
#check Iso.left_inv  -- ∀ v, e.invFun (e.toFun v) = v
```
As in the finite sets section, `Function.Injective f` says that `f a = f b` gives `a = b`.
@description
Show that the map `e.toFun` of an isomorphism `e` is injective.
-/
theorem Iso.injective {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) :
    Function.Injective e.toFun := by
  intro a b h
  rw [← e.left_inv a, h, e.left_inv b]

/--
@problem iso_neighborhood_eq
@title An Isomorphism Carries Neighborhoods
@concept degree_invariant
@difficulty medium
@preamble
We first ask what an isomorphism does to a neighborhood. `neighborhood` was defined for graphs
on `Fin n`, so here `G` is a graph on `Fin m` and `H` one on `Fin n`, each with its instance. Two
more fields of `Iso` say:
```lean
#check Iso.right_inv  -- ∀ w, e.toFun (e.invFun w) = w
#check Iso.map_adj  -- ∀ u v, G.Adj u v ↔ H.Adj (e.toFun u) (e.toFun v)
```
@description
Show that the neighborhood of `e.toFun v` in `H` is the image under `e.toFun` of the
neighborhood of `v` in `G`.
-/
theorem Iso.neighborhood_eq {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : Iso G H) (v : Fin m) :
    neighborhood H (e.toFun v) = (neighborhood G v).image e.toFun := by
  ext w
  rw [mem_image, neighborhood, mem_filter]
  constructor
  · intro h
    have hu : e.invFun w ∈ neighborhood G v := by
      rw [neighborhood, mem_filter, e.map_adj, e.right_inv]
      exact ⟨mem_univ _, h.2⟩
    exact ⟨e.invFun w, hu, e.right_inv w⟩
  · intro h
    obtain ⟨u, hu, hw⟩ := h
    rw [neighborhood, mem_filter, e.map_adj] at hu
    rw [← hw]
    exact ⟨mem_univ _, hu.2⟩

/--
@problem iso_card_neighborhood_eq
@title An Isomorphism Keeps Degrees
@concept degree_invariant
@difficulty easy
@preamble
With neighborhoods carried across an isomorphism, we can count them. The isomorphism section
cited the result as Mathlib's `f.degree_eq`.
@description
Show that `e.toFun v` has the same degree in `H` as `v` has in `G`.
-/
theorem Iso.card_neighborhood_eq {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : Iso G H) (v : Fin m) :
    #(neighborhood H (e.toFun v)) = #(neighborhood G v) := by
  rw [e.neighborhood_eq v, card_image_of_injective _ e.injective]

/--
@problem star_two_not_iso_p4_neighborhoods
@title Degrees Separate the Star from the Path Graph
@concept degree_invariant
@kind example
@difficulty medium
@preamble
The isomorphism section showed that `star 2` and `P4` are not isomorphic, with Mathlib's
`f.degree_eq`. Here your own `Iso.card_neighborhood_eq` does the work. On a small graph with its
instance, `decide` computes the size of a named vertex's neighborhood, as it computed degrees
there.
@description
Show that there is no isomorphism from `star 2` to `P4`: from one, derive `False`.
-/
theorem star_two_not_iso_p4_neighborhoods (e : Iso (star 2) P4) : False := by
  have h1 : #(neighborhood (star 2) 0) = 3 := by decide
  have h2 := e.card_neighborhood_eq 0
  have h3 : ∀ v, #(neighborhood P4 v) ≤ 2 := by decide
  have h4 := h3 (e.toFun 0)
  omega

/--
@problem star_succ_not_iso_cycle
@title A Star Is Not a Cycle Graph
@concept degree_invariant
@kind example
@difficulty medium
@preamble
`star (n + 1)` and `cycle n` both have n + 3 vertices; for n = 1 they are `star 2` and the
cycle graph on four vertices. Equal numbers of vertices do not separate them, so we look at
degrees. The hub does not separate them for every `n`: for n = 0 the hub of `star 1` has degree 2,
as every vertex of `cycle 0` does. Your `card_neighborhood_star_leaf`, from the degree section, and
`cycle_degree`, from the special graphs section, are in the context.
@description
Show that there is no isomorphism from `star (n + 1)` to `cycle n`: from one, derive `False`.
-/
theorem star_succ_not_iso_cycle (n : ℕ) (e : Iso (star (n + 1)) (cycle n)) : False := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 3), u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 3), v.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h1 := card_neighborhood_star_leaf u v hu (by omega)
  have h2 := e.card_neighborhood_eq v
  have h3 := cycle_degree n (e.toFun v)
  omega

end GraphTheory
