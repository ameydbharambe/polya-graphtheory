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
/-! @section Isomorphism -/

namespace GraphTheory

/-!
@concept isomorphism
@title Isomorphism
@kind definition
Two networks may be wired the same way and differ only in the names of their machines. Graphs `G`
and `H` are *isomorphic* when the vertices of `G` can be renamed as those of `H`, each vertex of `H`
used exactly once. The renaming must keep adjacency: two vertices are adjacent in `G` exactly when
their new names are adjacent in `H`. Such a renaming is an *isomorphism*. In the figure, the upper
drawing is `P4`, the path graph on four vertices, your `path4` translated to Mathlib: its only edges
join each vertex to the next. The lower drawing is a graph `otherPath` on the same four vertices,
whose edges join 0 to 1, 0 to 2 and 1 to 3. Drawn differently, `otherPath` is a path graph too, and
the two are isomorphic.
```tikz Two rows of 0 to 3: above, each joined to the next; below, 0 joined to 1 and 2, 1 to 3.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3} \node[v] (a\i) at (1.2*\i, 1.6) {\i};
\draw (a0) -- (a1) -- (a2) -- (a3);
\foreach \i in {0, 1, 2, 3} \node[v] (b\i) at (1.2*\i, 0) {\i};
\draw (b0) -- (b1); \draw (b0) to[bend left=45] (b2); \draw (b1) to[bend right=45] (b3);
\end{tikzpicture}
```
-/

/-!
@problem define_iso
@title Isomorphisms
@concept isomorphism
@difficulty medium
@preamble
A renaming that uses each vertex of `H` exactly once can be undone: it has an inverse, a function
back from the vertices of `H` that returns each vertex where it came from. We give an isomorphism
as the pair of functions together with the facts that each undoes the other, and that adjacency is
kept.
@description
Define the structure `Iso G H`. Its first two fields are the functions `toFun`, from `V` to `W`,
and `invFun`, back. Then `left_inv` says that `invFun` undoes `toFun` at every `v`, and
`right_inv` that `toFun` undoes `invFun` at every `w`. Last, `map_adj` says that `u` and `v` are
adjacent in `G` exactly when their images under `toFun` are adjacent in `H`, stated with `↔`.
Make the variables explicit in every field.
-/

structure Iso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_adj : ∀ u v, G.Adj u v ↔ H.Adj (toFun u) (toFun v)

/-- @spec -/
example {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) (u v : V) (w : W) :
    e.invFun (e.toFun v) = v ∧ e.toFun (e.invFun w) = w ∧
      (G.Adj u v ↔ H.Adj (e.toFun u) (e.toFun v)) := by
  refine ⟨?_, ?_, ?_⟩
  · grind [e.left_inv, Function.LeftInverse]
  · grind [e.right_inv, Function.RightInverse]
  · simp [e.map_adj]

/-- @spec -/
example {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : V → W := e.toFun

/-- @spec -/
example {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : W → V := e.invFun

/-- @spec -/
example : Nonempty (Iso (⊤ : SimpleGraph Bool) (⊤ : SimpleGraph Bool)) := by
  refine ⟨{ toFun := fun b => !b
            invFun := fun b => !b
            left_inv := ?_
            right_inv := ?_
            map_adj := ?_ }⟩
  all_goals (intros; grind [Function.LeftInverse, Function.RightInverse, SimpleGraph.top_adj])

/-! @end -/

/-!
@problem define_iso_p4
@title The Path Graph Drawn Another Way
@concept isomorphism
@kind example
@difficulty medium
@spec none
@preamble
`otherPath`, given below, is the lower graph of the concept's figure: two vertices of `Fin 4` are
adjacent when their values differ by 2, and 0 and 1 are adjacent. Its instance lets `decide` settle
its adjacency, as for `P4`. `decide` also checks a statement about every vertex of `Fin 4`, by
trying each one.
@description
Define `isoP4`, an isomorphism from `P4` to `otherPath`.
-/

/-- @given -/
def otherPath : SimpleGraph (Fin 4) where
  Adj i j := i.val + 2 = j.val ∨ j.val + 2 = i.val ∨ i.val + j.val = 1
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance : DecidableRel otherPath.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def isoP4 : Iso P4 otherPath where
  toFun v := if v.val = 0 then 2 else if v.val = 1 then 0 else if v.val = 2 then 1 else 3
  invFun w := if w.val = 2 then 0 else if w.val = 0 then 1 else if w.val = 1 then 2 else 3
  left_inv := by decide
  right_inv := by decide
  map_adj := by decide

/-! @end -/

/-!
@problem define_iso_pentagram
@title The Pentagram Is the Pentagon
@concept isomorphism
@kind example
@difficulty medium
@spec none
@preamble
`pentagram`, given below with its instance, joins each vertex of `Fin 5` to the two vertices two
steps round from it, as the lines of a five-pointed star do. It looks nothing like the cycle graph
on five vertices, `cycle 2`, of the bipartite section. On `Fin 5`, arithmetic wraps round: `4 + 3`
is `2`.
```tikz The pentagram: five vertices 0 to 4 round a circle, each joined to those two steps round.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\foreach \i in {0, 1, 2, 3, 4} \node[v] (v\i) at (90 - 72*\i:1.3) {\i};
\draw (v0) -- (v2) -- (v4) -- (v1) -- (v3) -- (v0); \end{tikzpicture}
```
@description
Define `isoPentagram`, an isomorphism from `cycle 2` to `pentagram`.
-/

/-- @given -/
def pentagram : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 2) % 5 = j.val ∨ (j.val + 2) % 5 = i.val
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance : DecidableRel pentagram.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def isoPentagram : Iso (cycle 2) pentagram where
  toFun v := 2 * v
  invFun w := 3 * w
  left_inv := by decide
  right_inv := by decide
  map_adj := by decide

/-! @end -/

/-!
@concept invariant
@title Invariants
@kind theorem
An isomorphism carries every feature of a graph that does not depend on the names of its
vertices: the number of vertices, the number of edges, being connected, being bipartite. Such a
feature is an *invariant*. An isomorphism also keeps degrees: each vertex has the degree of its
image. Two graphs that differ in an invariant are not isomorphic. The star on four vertices,
`star 2`, and the path graph `P4` agree in both counts, with four vertices and three edges:
```tikz Left, 0 joined to 1, 2 and 3. Right, 0 to 3 in a row, each joined to the next.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (h) at (0, 0) {0};
\node[v] (l1) at (90:1.3) {1}; \node[v] (l2) at (210:1.3) {2}; \node[v] (l3) at (330:1.3) {3};
\draw (h) -- (l1) (h) -- (l2) (h) -- (l3);
\foreach \i in {0, 1, 2, 3} \node[v] (p\i) at (2.6 + 1.2*\i, 0) {\i};
\draw (p0) -- (p1) -- (p2) -- (p3); \end{tikzpicture}
```
-/

/-!
@problem star_two_not_iso_p4
@title The Star Is Not the Path Graph
@concept invariant
@kind example
@difficulty medium
@preamble
Mathlib writes an isomorphism from `G` to `H` as `f : G ≃g H`, and applies it to a vertex like a
function. It proves that `f` keeps degrees: the degree of `f v` in `H` is that of `v` in `G`, by
`f.degree_eq v`. Your `Iso` becomes one by `Iso.toRelIso`, given below, whose fields are your own.
Applied to a vertex, `e.toRelIso v` is `e.toFun v` by definition, but `omega` treats the two as
different terms. On a small graph with its instance, `decide` computes the degree of a named
vertex.
@description
Show that there is no isomorphism from `star 2` to `P4`: from one, derive `False`.
-/

/-- @given -/
def Iso.toRelIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : G ≃g H where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := (e.map_adj _ _).symm

theorem star_two_not_iso_p4 (e : Iso (star 2) P4) : False := by
  have h := e.toRelIso.degree_eq 0
  have h3 : (star 2).degree 0 = 3 := by decide
  have hle : ∀ v, P4.degree v ≤ 2 := by decide
  have := hle (e.toRelIso 0)
  omega

/-! @end -/

/--
@problem iso_is_bipartition
@title An Isomorphism Carries a Bipartition
@concept invariant
@difficulty medium
@preamble
Being bipartite is an invariant, and this problem proves it. For a vertex `w` of `H`,
`e.invFun w` is the vertex of `G` that `e` renames as `w`. We cite the theorem as
`e.isBipartition hP`.
@description
Show that if `P` is a bipartition of `G` and `e` is an isomorphism from `G` to `H`, then placing
each vertex `w` of `H` on the side of `e.invFun w` gives a bipartition of `H`.
-/
theorem Iso.isBipartition {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H)
    {P : V → Prop} (hP : IsBipartition G P) : IsBipartition H (fun w => P (e.invFun w)) := by
  intro u v h
  apply hP
  rw [e.map_adj, e.right_inv, e.right_inv]
  exact h

/-!
@problem cycle_three_not_iso_two_triangles
@title The Cycle Graph on Six Vertices Is Not Two Triangles
@concept invariant
@kind example
@difficulty hard
@preamble
`twoTriangles`, given below, is the graph on `Fin 6` made of two triangles, one on 0, 1, 2 and one
on 3, 4, 5: two different vertices are adjacent when both are below 3 or neither is.
```tikz Two triangles side by side, one on 0, 1, 2 and one on 3, 4, 5.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] (v0) at (0, 1.2) {0}; \node[v] (v1) at (-0.7, 0) {1}; \node[v] (v2) at (0.7, 0) {2};
\node[v] (v3) at (3, 1.2) {3}; \node[v] (v4) at (2.3, 0) {4}; \node[v] (v5) at (3.7, 0) {5};
\draw (v0) -- (v1) -- (v2) -- (v0); \draw (v3) -- (v4) -- (v5) -- (v3); \end{tikzpicture}
```
Like the cycle graph on six vertices, `cycle 3`, it has six vertices and six edges, and every
vertex has degree 2, so no degree tells the two apart. Being connected is an invariant too, and
`twoTriangles` has two components. We have no theorem, though, that carries a walk across an
isomorphism. Lean reads `cycle (2 * 1 + 1)` as `cycle 3`.
@description
Show that there is no isomorphism from `cycle 3` to `twoTriangles`.
-/

/-- @given -/
def twoTriangles : SimpleGraph (Fin 6) where
  Adj i j := i.val ≠ j.val ∧ (i.val < 3 ↔ j.val < 3)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- @given -/
instance : DecidableRel twoTriangles.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem cycle_three_not_iso_twoTriangles (e : Iso (cycle 3) twoTriangles) : False := by
  have hP := e.isBipartition (cycle_two_mul_add_one_isBipartition 1)
  have h02 := hP.iff_of_adj_of_adj (by decide : twoTriangles.Adj 0 1)
    (by decide : twoTriangles.Adj 1 2)
  have h20 := hP 2 0 (by decide)
  by_cases h0 : (e.invFun 0).val % 2 = 0
  · exact h20.mp (h02.mp h0) h0
  · exact h0 (h02.mpr (h20.mpr h0))

/-! @end -/

/--
@problem pentagram_not_is_bipartition
@title The Pentagram Has No Bipartition
@concept invariant
@kind example
@difficulty hard
@preamble
This problem draws on the whole section. The isomorphism of the first concept ran from
`cycle 2` to the pentagram; a bipartition of the pentagram would have to travel the other way.
@description
Show that no `P` is a bipartition of `pentagram`.
-/
theorem pentagram_not_isBipartition (P : Fin 5 → Prop) : ¬ IsBipartition pentagram P := by
  intro hP
  have e : Iso pentagram (cycle 2) :=
    ⟨fun v => 3 * v, fun w => 2 * w, by decide, by decide, by decide⟩
  exact cycle_two_not_bipartite _ (e.isBipartition hP)

end GraphTheory
