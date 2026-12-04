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
/-! @section Special Graphs -/

namespace GraphTheory

open Finset

/-!
@concept cycle_family
@title The Cycle Graphs as a Family
@kind theorem
A ring network joins each machine to the next and the last back to the first. A statement about
every cycle graph at once speaks of `cycle n` for a variable `n`, a graph on n + 3 vertices. Its
proof cannot try the vertices one by one. Here is `cycle 3`, the cycle graph on six vertices:
```tikz The cycle graph on six vertices 0 to 5, each joined to the next and 5 to 0.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, ..., 5} \node[v] (v\i) at ({90 - 60*\i}:1.3) {\i};
\draw (v0) -- (v1) -- (v2) -- (v3) -- (v4) -- (v5) -- (v0); \end{tikzpicture}
```
-/

/--
@problem cycle_adj_last_first
@title The Last Vertex of a Cycle Graph Is Joined to the First
@concept cycle_family
@kind example
@difficulty easy
@preamble
A statement about `cycle n` for every `n` names its vertices by their values, here `v` of value
n + 2 and `w` of value 0. Two tools help. `simp only [cycle]` states adjacency in `cycle n` as a
statement about values. `omega` proves statements about values, among them that two named vertices
are equal or different, from hypotheses on their values.
@description
Show that in `cycle n` the vertex of value n + 2 is adjacent to the vertex of value 0.
-/
theorem cycle_adj_last_first (n : ℕ) (v w : Fin (n + 3)) (hv : v.val = n + 2)
    (hw : w.val = 0) : (cycle n).Adj v w := by
  simp only [cycle]
  omega

/--
@problem cycle_two_neighbors
@title Every Vertex of a Cycle Graph Has Two Neighbors
@concept cycle_family
@difficulty hard
@preamble
To name a vertex by its value, prove that one exists, as in `star_connected`: for a number `k`,
`⟨⟨k, by omega⟩, rfl⟩` proves `∃ a : Fin (n + 3), a.val = k` once `omega` can show `k < n + 3`.
@description
Show that every vertex `v` of `cycle n` has exactly two neighbors: two different vertices `a`
and `b` such that `v` is adjacent to `w` exactly when `w` is `a` or `b`.
-/
theorem cycle_two_neighbors (n : ℕ) (v : Fin (n + 3)) :
    ∃ a b, a ≠ b ∧ ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b := by
  by_cases h0 : v.val = 0
  · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 3), a.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 3), b.val = n + 2 := ⟨⟨n + 2, by omega⟩, rfl⟩
    have hab : a ≠ b := by omega
    have hw : ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b := by
      intro w
      simp only [cycle]
      omega
    exact ⟨a, b, hab, hw⟩
  · by_cases hl : v.val = n + 2
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 3), a.val = n + 1 := ⟨⟨n + 1, by omega⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 3), b.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
      have hab : a ≠ b := by omega
      have hw : ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b := by
        intro w
        simp only [cycle]
        omega
      exact ⟨a, b, hab, hw⟩
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 3), a.val = v.val - 1 := ⟨⟨v.val - 1, by omega⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 3), b.val = v.val + 1 := ⟨⟨v.val + 1, by omega⟩, rfl⟩
      have hab : a ≠ b := by omega
      have hw : ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b := by
        intro w
        simp only [cycle]
        omega
      exact ⟨a, b, hab, hw⟩

/-!
@problem cycle_degree
@title Every Vertex of a Cycle Graph Has Degree 2
@concept cycle_family
@kind example
@difficulty medium
@preamble
The instance given below decides adjacency in every cycle graph, so that `neighborhood (cycle n) v`
is defined. Your `cycle_two_neighbors` gives the two neighbors. Mathlib counts a set `{a, b}` and
says when `x` lies in it:
```lean
#check Finset.card_pair  -- a ≠ b → #({a, b}) = 2
#check Finset.mem_insert  -- x ∈ insert a s ↔ x = a ∨ x ∈ s
#check Finset.mem_singleton  -- x ∈ {a} ↔ x = a
```
@description
Show that every vertex of `cycle n` has degree 2.
-/

/-- @given -/
instance (n : ℕ) : DecidableRel (cycle n).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem cycle_degree (n : ℕ) (v : Fin (n + 3)) : #(neighborhood (cycle n) v) = 2 := by
  obtain ⟨a, b, hab, hw⟩ := cycle_two_neighbors n v
  have h : neighborhood (cycle n) v = {a, b} := by
    ext w
    rw [neighborhood, mem_filter, mem_insert, mem_singleton, ← hw]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ w, h⟩⟩
  rw [h, card_pair hab]

/-! @end -/

/-!
@concept complete_bipartite
@title Complete Bipartite Graphs
@kind definition
In a network of servers and clients, every server serves every client and no two servers or two
clients are linked. The *complete bipartite graph* on m + n vertices has a side of m vertices and
a side of n. Two vertices are adjacent exactly when they lie on different sides. Here m is 3 and n
is 2:
```tikz Three vertices 0, 1, 2 above and two vertices 3, 4 below, each above joined to each below.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 1.2) {0}; \node[v] (v1) at (1.2, 1.2) {1}; \node[v] (v2) at (2.4, 1.2) {2};
\node[v] (v3) at (0.6, 0) {3}; \node[v] (v4) at (1.8, 0) {4};
\foreach \a in {0, 1, 2} \foreach \b in {3, 4} \draw (v\a) -- (v\b); \end{tikzpicture}
```
-/

/-!
@problem define_complete_bipartite
@title The Complete Bipartite Graphs
@concept complete_bipartite
@difficulty easy
@preamble
In the figure, the first side is the vertices of value below 3. Build the graph as you built
`cycle n`.
@description
Define `completeBipartite m n`, Mathlib's simple graph on `Fin (m + n)` in which two vertices are
adjacent exactly when one has value below `m` and the other does not.
-/

def completeBipartite (m n : ℕ) : SimpleGraph (Fin (m + n)) where
  Adj u v := (u.val < m ∧ m ≤ v.val) ∨ (v.val < m ∧ m ≤ u.val)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @spec -/
example (m n : ℕ) (u v : Fin (m + n)) :
    (completeBipartite m n).Adj u v ↔ (u.val < m ∧ m ≤ v.val) ∨ (v.val < m ∧ m ≤ u.val) := by
  grind [completeBipartite]

/-! @end -/

/--
@problem complete_bipartite_is_bipartition
@title A Complete Bipartite Graph Is Bipartite
@concept complete_bipartite
@difficulty easy
@preamble
`IsBipartition` is your definition from the bipartite section.
@description
Show that the vertices of value below `m` form a bipartition of `completeBipartite m n`.
-/
theorem completeBipartite_isBipartition (m n : ℕ) :
    IsBipartition (completeBipartite m n) (fun v => v.val < m) := by
  intro u v h
  simp only [completeBipartite] at h
  omega

/-!
@problem define_iso_cycle_one_complete_bipartite
@title The Cycle Graph on Four Vertices as a Complete Bipartite Graph
@concept complete_bipartite
@kind example
@difficulty medium
@spec none
@preamble
Here is `completeBipartite 2 2`, with the vertices 0 and 1 on one side and 2 and 3 on the other:
```tikz Two vertices 0, 1 above and two vertices 2, 3 below, each above joined to each below.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 1.2) {0}; \node[v] (v1) at (1.4, 1.2) {1};
\node[v] (v2) at (0, 0) {2}; \node[v] (v3) at (1.4, 0) {3};
\draw (v0) -- (v2) (v0) -- (v3) (v1) -- (v2) (v1) -- (v3); \end{tikzpicture}
```
The instance given below decides adjacency in every complete bipartite graph. The one for every
`cycle n` was given with `cycle_degree`. As in the isomorphism section, an `Iso` is built field by
field, and on vertices of `Fin 4` `decide` settles each field about every vertex.
@description
Define `isoCycleOneCompleteBipartite`, an isomorphism from `cycle 1` to `completeBipartite 2 2`.
-/

/-- @given -/
instance (m n : ℕ) : DecidableRel (completeBipartite m n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def isoCycleOneCompleteBipartite : Iso (cycle 1) (completeBipartite 2 2) where
  toFun v := if v.val = 1 then 2 else if v.val = 2 then 1 else v
  invFun w := if w.val = 1 then 2 else if w.val = 2 then 1 else w
  left_inv := by decide
  right_inv := by decide
  map_adj := by decide

/-! @end -/

/--
@problem define_iso_star_complete_bipartite
@title A Star as a Complete Bipartite Graph
@concept complete_bipartite
@kind example
@difficulty medium
@spec none
@preamble
`star n` lives on `Fin (n + 2)` and `completeBipartite 1 (n + 1)` on `Fin (1 + (n + 1))`, two
types of n + 2 vertices each. For a variable `n`, `decide` cannot try the vertices, so the fields
are proved for every vertex, through values. `omega` knows that the value of a vertex of
`Fin (n + 2)` is below n + 2.
@description
Define `isoStarCompleteBipartite n`, an isomorphism from `star n` to `completeBipartite 1 (n + 1)`.
-/
def isoStarCompleteBipartite (n : ℕ) : Iso (star n) (completeBipartite 1 (n + 1)) where
  toFun v := ⟨v.val, by omega⟩
  invFun w := ⟨w.val, by omega⟩
  left_inv v := rfl
  right_inv w := rfl
  map_adj u v := by
    simp only [star, completeBipartite]
    omega

/--
@problem card_neighborhood_complete_bipartite
@title Every Vertex of a Complete Bipartite Graph with Equal Sides Has Degree n
@concept complete_bipartite
@kind example
@difficulty hard
@preamble
In `completeBipartite n n` the two sides have n vertices each. Mathlib counts the vertices of
value below `m`, and counts a finite set as the part where a property holds and the part where it
fails:
```lean
#check Fin.card_filter_val_lt
  -- #(univ.filter (fun i : Fin n => i.val < m)) = min n m
#check Finset.card_filter_add_card_filter_not
  -- #(s.filter p) + #(s.filter (fun a => ¬ p a)) = #s
```
Here `n` and `m` are implicit, and so is `s`: name one as you named `x` in
`hp.even_degree_iff (x := a)`.
@description
Show that every vertex of `completeBipartite n n` has degree n.
-/
theorem card_neighborhood_completeBipartite (n : ℕ) (v : Fin (n + n)) :
    #(neighborhood (completeBipartite n n) v) = n := by
  have h1 := Fin.card_filter_val_lt (n := n + n) (m := n)
  have h2 := card_filter_add_card_filter_not (s := univ) (fun w : Fin (n + n) => w.val < n)
  rw [card_fin] at h2
  by_cases hv : v.val < n
  · have h : neighborhood (completeBipartite n n) v = univ.filter (fun w => ¬ w.val < n) := by
      ext w
      rw [neighborhood, mem_filter, mem_filter]
      simp only [completeBipartite]
      constructor
      · intro h
        exact ⟨mem_univ w, by omega⟩
      · intro h
        exact ⟨mem_univ w, by omega⟩
    rw [h]
    omega
  · have h : neighborhood (completeBipartite n n) v = univ.filter (fun w => w.val < n) := by
      ext w
      rw [neighborhood, mem_filter, mem_filter]
      simp only [completeBipartite]
      constructor
      · intro h
        exact ⟨mem_univ w, by omega⟩
      · intro h
        exact ⟨mem_univ w, by omega⟩
    rw [h]
    omega

/-!
@concept compl_regular
@title Complements and Regular Graphs
@kind theorem
Complementing a graph, as in the graphs section, turns a vertex's neighbors into the other
vertices, so degrees change in a simple way. A graph is *k-regular* when every vertex has degree
k: in a ring network every machine has two links.
The cycle graph on six vertices is 2-regular; its complement is drawn beside it:
```tikz Left, the six-cycle. Right, its complement: each vertex joined to the others not beside it.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=1.5pt}]
\foreach \x/\g in {0/a, 3.4/b} \foreach \i in {0, ..., 5}
  \node[v] (\g\i) at ([xshift=\x cm] {90 - 60*\i}:1.2) {\i};
\draw (a0) -- (a1) -- (a2) -- (a3) -- (a4) -- (a5) -- (a0);
\draw (b0) -- (b2) -- (b4) -- (b0) (b1) -- (b3) -- (b5) -- (b1) (b0) -- (b3) (b1) -- (b4)
  (b2) -- (b5); \end{tikzpicture}
```
-/

/--
@problem disjoint_neighborhood_compl
@title The Neighbors in a Graph and in Its Complement Are Disjoint
@concept compl_regular
@difficulty easy
@preamble
Mathlib's `SimpleGraph.compl_adj`, from the simple graphs section, gives the adjacency of a
complement:
```lean
#check SimpleGraph.compl_adj  -- Gᶜ.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v
```
Lean decides adjacency in `Gᶜ` from the instance for `G`, so `neighborhood Gᶜ v` is defined.
`disjoint_left`, from the finite sets section, says what disjointness asks of each element.
@description
Show that the neighborhoods of `v` in `G` and in `Gᶜ` are disjoint.
-/
theorem disjoint_neighborhood_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Disjoint (neighborhood G v) (neighborhood Gᶜ v) := by
  rw [disjoint_left]
  intro w h1 h2
  rw [neighborhood, mem_filter] at h1 h2
  rw [SimpleGraph.compl_adj] at h2
  exact h2.2.2 h1.2

/--
@problem neighborhood_union_compl
@title The Neighbors in a Graph and in Its Complement Are All the Others
@concept compl_regular
@difficulty medium
@preamble
Your `ne_of_adj` from the graphs section, through `toGraph G`, says that adjacent vertices
differ. `mem_union`, from the finite sets section, and `mem_erase`, from the degree section, take
a union and an erased set apart.
@description
Show that the neighborhoods of `v` in `G` and in `Gᶜ` together are `univ.erase v`.
-/
theorem neighborhood_union_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : neighborhood G v ∪ neighborhood Gᶜ v = univ.erase v := by
  ext w
  rw [mem_union, neighborhood, neighborhood, mem_filter, mem_filter, mem_erase,
    SimpleGraph.compl_adj]
  constructor
  · intro h
    obtain h | h := h
    · exact ⟨fun e => (toGraph G).ne_of_adj h.2 e.symm, mem_univ w⟩
    · exact ⟨fun e => h.2.1 e.symm, mem_univ w⟩
  · intro h
    by_cases hg : G.Adj v w
    · left
      exact ⟨mem_univ w, hg⟩
    · right
      exact ⟨mem_univ w, fun e => h.1 e.symm, hg⟩

/--
@problem card_neighborhood_add_compl
@title The Degrees in a Graph and in Its Complement
@concept compl_regular
@difficulty medium
@preamble
Your `disjoint_neighborhood_compl` and `neighborhood_union_compl` are facts about the
neighborhoods of `v` in `G` and in `Gᶜ`. The finite sets section counted a disjoint union with
`card_union_of_disjoint`, and the degree section counted `univ.erase v` with `card_erase_of_mem`.
@description
Show that the degree of `v` in `G` and its degree in `Gᶜ` add up to `n - 1`.
-/
theorem card_neighborhood_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : #(neighborhood G v) + #(neighborhood Gᶜ v) = n - 1 := by
  rw [← card_union_of_disjoint (disjoint_neighborhood_compl G v), neighborhood_union_compl,
    card_erase_of_mem (mem_univ v), card_fin]

/--
@problem card_neighborhood_compl_star_hub
@title In the Complement of a Star, the Hub Is Alone
@concept compl_regular
@kind example
@difficulty easy
@preamble
The complement of `star 3` is drawn here: the hub 0 has lost every edge, and the leaves 1 to 4
are joined to one another.
```tikz The complement of star 3: circle 0 alone, and circles 1 to 4 each joined to the other three.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (h) at (0, 0) {0};
\foreach \i/\a in {1/45, 2/135, 3/225, 4/315} \node[v] (v\i) at ([xshift=2.8cm] \a:1.2) {\i};
\draw (v1) -- (v2) -- (v3) -- (v4) -- (v1) (v1) -- (v3) (v2) -- (v4); \end{tikzpicture}
```
Your `card_neighborhood_star_hub` gives the hub of `star n`, a vertex of value 0, the degree
n + 1, and your `card_neighborhood_add_compl` is in the context too.
@description
Show that the hub has no neighbor in the complement of `star n`.
-/
theorem card_neighborhood_compl_star_hub (n : ℕ) (u : Fin (n + 2)) (hu : u.val = 0) :
    #(neighborhood (star n)ᶜ u) = 0 := by
  have h1 := card_neighborhood_add_compl (star n) u
  have h2 := card_neighborhood_star_hub n u hu
  omega

/--
@problem compl_regular
@title The Complement of a Regular Graph Is Regular
@concept compl_regular
@difficulty easy
@preamble
Here `h` says that `G` is k-regular. Mathlib writes this `G.IsRegularOfDegree k`, with its
`G.degree v` for your `#(neighborhood G v)`. It proves this theorem as
`SimpleGraph.IsRegularOfDegree.compl`, and your `card_neighborhood_add_compl` as
`SimpleGraph.degree_compl`.
@description
Show that the complement of a k-regular graph on `n` vertices is (n - 1 - k)-regular.
-/
theorem compl_regular {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ v, #(neighborhood G v) = k) : ∀ v, #(neighborhood Gᶜ v) = n - 1 - k := by
  intro v
  have hv := card_neighborhood_add_compl G v
  rw [h v] at hv
  omega

/--
@problem complete_bipartite_compl_regular
@title The Complement of a Complete Bipartite Graph with Equal Sides Is Regular
@concept compl_regular
@kind example
@difficulty easy
@preamble
In the complement of `completeBipartite n n`, a vertex is joined to the other vertices of its own
side. Your `compl_regular` turns a degree that every vertex of a graph has into one for its
complement, and `completeBipartite n n` has 2n vertices.
@description
Show that the complement of `completeBipartite n n` is (n - 1)-regular.
-/
theorem completeBipartite_compl_regular (n : ℕ) :
    ∀ v, #(neighborhood (completeBipartite n n)ᶜ v) = n - 1 := by
  intro v
  have h := compl_regular (completeBipartite n n) (card_neighborhood_completeBipartite n) v
  omega

/--
@problem cycle_compl_regular
@title The Complement of a Cycle Graph Is Regular
@concept compl_regular
@kind example
@difficulty medium
@preamble
This problem emphasizes the cycle graphs and complements. `cycle n` has n + 3 vertices.
@description
Show that the complement of `cycle n` is n-regular.
-/
theorem cycle_compl_regular (n : ℕ) : ∀ v, #(neighborhood (cycle n)ᶜ v) = n := by
  intro v
  have h := compl_regular (cycle n) (cycle_degree n) v
  omega

end GraphTheory
