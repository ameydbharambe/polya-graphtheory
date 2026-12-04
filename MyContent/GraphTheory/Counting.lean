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
/-! @section Finite Sets and Counting -/

namespace GraphTheory

open Finset

/-!
@concept images
@title Images
@kind theorem
The handshaking theorem of the degree section says that the degrees add up to twice the number of
edges. To prove it we must count finite sets, and to count a set, we match it with one we have
counted. A map `f` is *injective* when it sends different elements to different values. The
*image* of a finite set `s` is the set of the values `f a` for `a` in `s`. When `f` is injective,
the image has exactly as many elements as `s`.
Tripling is injective, and it carries the numbers below 3 onto the multiples of 3 below 9:
```tikz Two rows: 0, 1, 2 above and 0, 3, 6 below, an arrow from each number above to its triple.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}, >=stealth]
\foreach \i in {0, 1, 2} \node[v] (a\i) at (1.4*\i, 1.2) {\i};
\node[v] (b0) at (0, 0) {0}; \node[v] (b1) at (1.4, 0) {3}; \node[v] (b2) at (2.8, 0) {6};
\draw[->] (a0) -- (b0); \draw[->] (a1) -- (b1); \draw[->] (a2) -- (b2); \end{tikzpicture}
```
So there are 3 multiples of 3 below 9.
-/

/--
@problem double_injective
@title Doubling Is Injective
@concept images
@difficulty easy
@preamble
Mathlib writes `Function.Injective f` for "`f a = f b` implies `a = b`, for all `a` and `b`", with
`a` and `b` in braces `⦃ ⦄`, as in the simple graphs section. Adding 3 is injective:
```lean
example : Function.Injective (fun j : ℕ => j + 3) := by
  intro a b h
  simp only at h
  omega
```
`intro a b h` takes `a`, `b` and the hypothesis that the function agrees at them, and
`simp only at h` computes the function at `a` and `b`.
@description
Show that doubling, from the natural numbers to the natural numbers, is injective.
-/
theorem double_injective : Function.Injective (fun j : ℕ => 2 * j) := by
  intro a b h
  simp only at h
  omega

/--
@problem evens_below_eq_image
@title The Even Numbers Are the Doubles
@concept images
@difficulty medium
@preamble
For a finite set `s` and a map `f`, Mathlib writes `s.image f` for the image. A value lies in it
exactly when some element of `s` is sent to it:
```lean
#check Finset.mem_image  -- b ∈ s.image f ↔ ∃ a ∈ s, f a = b
```
`evensBelow n` is the set of the even numbers below `n`, from the degree section. Two finite sets
are equal when they have the same members: `ext k` turns `s = t` into `k ∈ s ↔ k ∈ t` for an
arbitrary `k`. Here it is on two filters:
```lean
example : (range 6).filter (fun k => k < 2) = range 2 := by
  ext k
  rw [mem_filter, mem_range, mem_range]
  omega
```
To use a hypothesis `∃ j ∈ s, f j = k`, `rintro ⟨j, hj, rfl⟩` takes `j` and `hj : j ∈ s`, and puts
`f j` for `k` everywhere. On `ℕ`, `/` is division with the remainder dropped, and `omega` reads it
as it reads `%`.
@description
Show that the even numbers below `2 * n` are the doubles of the numbers below `n`.
-/
theorem evensBelow_eq_image (n : ℕ) :
    evensBelow (2 * n) = (range n).image (fun j => 2 * j) := by
  ext k
  rw [evensBelow, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hk, h2⟩
    have hm : k / 2 ∈ range n := by
      rw [mem_range]
      omega
    exact ⟨k / 2, hm, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    omega

/--
@problem card_evens_below
@title There Are n Even Numbers Below 2n
@concept images
@difficulty easy
@preamble
An injective map changes no count. Mathlib's theorem says so:
```lean
#check Finset.card_image_of_injective
  -- (s : Finset α) : Function.Injective f → #(s.image f) = #s
```
`card_range n` says that `range n` has `n` elements, as in the degree section.
@description
Show that there are exactly `n` even numbers below `2 * n`.
-/
theorem card_evensBelow (n : ℕ) : #(evensBelow (2 * n)) = n := by
  rw [evensBelow_eq_image, card_image_of_injective _ double_injective, card_range]

/-!
@problem odds_below_eq_image
@title The Odd Numbers Are the Evens Shifted by One
@concept images
@difficulty medium
@preamble
`oddsBelow n`, given in the problem, is the finite set of the odd numbers below `n`, defined as
`evensBelow` was, with remainder 1.
@description
Show that the odd numbers below `2 * n` are the image of the even numbers below `2 * n` under
`fun k => k + 1`.
-/

/-- @given -/
def oddsBelow (n : ℕ) : Finset ℕ := (range n).filter (fun k => k % 2 = 1)

theorem oddsBelow_eq_image (n : ℕ) :
    oddsBelow (2 * n) = (evensBelow (2 * n)).image (fun k => k + 1) := by
  ext k
  rw [oddsBelow, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hk, h1⟩
    have hm : k - 1 ∈ evensBelow (2 * n) := by
      rw [evensBelow, mem_filter, mem_range]
      omega
    exact ⟨k - 1, hm, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    rw [evensBelow, mem_filter, mem_range] at hj
    omega

/-! @end -/

/-!
@concept disjoint_unions
@title Disjoint Unions
@kind theorem
Two finite sets are *disjoint* when no element lies in both. We write `s ∪ t` for the *union* of
`s` and `t`, the elements in `s` or in `t`. The union of two disjoint sets has as many elements as
the two together, since nothing is counted twice. Of the numbers below 6, the multiples of 3 are 0
and 3, and the others are 1, 2, 4 and 5. The two sets are disjoint, and their union is all six
numbers. In the figure the multiples of 3 are above and the others below:
```tikz Two rows of circles: 0, 3 above and 1, 2, 4, 5 below, with a box around all six.
\begin{tikzpicture}[v/.style={circle, draw, inner sep=2pt}]
\node[v] at (0, 1) {0}; \node[v] at (1.2, 1) {3};
\node[v] at (0, 0) {1}; \node[v] at (1.2, 0) {2};
\node[v] at (2.4, 0) {4}; \node[v] at (3.6, 0) {5};
\draw (-0.5, -0.5) rectangle (4.1, 1.5); \end{tikzpicture}
```
-/

/--
@problem disjoint_evens_odds
@title The Evens and the Odds Are Disjoint
@concept disjoint_unions
@difficulty easy
@preamble
Mathlib writes `Disjoint s t` for disjoint finite sets, and says what it means:
```lean
#check Finset.disjoint_left  -- Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t
```
@description
Show that the even numbers below `n` and the odd numbers below `n` are disjoint.
-/
theorem disjoint_evens_odds (n : ℕ) : Disjoint (evensBelow n) (oddsBelow n) := by
  rw [disjoint_left]
  intro k he ho
  rw [evensBelow, mem_filter] at he
  rw [oddsBelow, mem_filter] at ho
  omega

/--
@problem card_range_eq_evens_add_odds
@title The Numbers Below n, Split by Parity
@concept disjoint_unions
@difficulty medium
@preamble
Mathlib counts a disjoint union, and `mem_union` says what membership in a union means:
```lean
#check Finset.card_union_of_disjoint  -- Disjoint s t → #(s ∪ t) = #s + #t
#check Finset.mem_union  -- a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t
```
@description
Show that the numbers below `n` are as many as the even ones and the odd ones together.
-/
theorem card_range_eq_card_evensBelow_add_card_oddsBelow (n : ℕ) :
    #(range n) = #(evensBelow n) + #(oddsBelow n) := by
  have h : range n = evensBelow n ∪ oddsBelow n := by
    ext k
    rw [mem_union, evensBelow, oddsBelow, mem_filter, mem_filter, mem_range]
    omega
  rw [h, card_union_of_disjoint (disjoint_evens_odds n)]

/-!
@problem card_range_eq_three_residues
@title The Numbers Below n, Split by Remainder
@concept disjoint_unions
@kind example
@difficulty hard
@preamble
`mod3Below r n`, given below, is the finite set of the numbers below `n` whose remainder on
division by 3 is `r`. Every number has remainder 0, 1 or 2, so the numbers below `n` fall into
three disjoint sets. A union of three sets is a union of two, one of them itself a union:
`(s ∪ t) ∪ u`.
@description
Show that the numbers below `n` are as many as those with remainder 0, 1 and 2 together.
-/

/-- @given -/
def mod3Below (r n : ℕ) : Finset ℕ := (range n).filter (fun k => k % 3 = r)

theorem card_range_eq_card_mod3Below (n : ℕ) :
    #(range n) = #(mod3Below 0 n) + #(mod3Below 1 n) + #(mod3Below 2 n) := by
  have h : range n = (mod3Below 0 n ∪ mod3Below 1 n) ∪ mod3Below 2 n := by
    ext k
    simp only [mod3Below, mem_union, mem_filter, mem_range]
    omega
  have h01 : Disjoint (mod3Below 0 n) (mod3Below 1 n) := by
    rw [disjoint_left]
    intro k h0 h1
    simp only [mod3Below, mem_filter] at h0 h1
    omega
  have h2 : Disjoint (mod3Below 0 n ∪ mod3Below 1 n) (mod3Below 2 n) := by
    rw [disjoint_left]
    intro k h01 h2
    simp only [mod3Below, mem_union, mem_filter] at h01 h2
    omega
  rw [h, card_union_of_disjoint h2, card_union_of_disjoint h01]

/-! @end -/

/-!
@concept pairs_and_swapping
@title Pairs and Swapping
@kind theorem
An edge joins two vertices, so to count edges we count pairs of vertices. For two types, `α × β`
is the type of the ordered pairs `(a, b)`, with `a` in `α` and `b` in `β`; `p.1` and `p.2` are the
entries of a pair `p`. *Swapping* exchanges them: `Prod.swap (a, b)` is `(b, a)`. On the pairs of
numbers below 2, swapping fixes `(0, 0)` and `(1, 1)` and exchanges `(0, 1)` with `(1, 0)`. In the
grid, `a` runs across and `b` up:
```tikz A 2 by 2 grid of dots for the pairs (a, b), a double arrow between (0, 1) and (1, 0).
\begin{tikzpicture}[o/.style={circle, draw, inner sep=1.6pt}, >=stealth]
\foreach \a in {0, 1} \foreach \b in {0, 1} \node[o] (p\a\b) at (\a, \b) {};
\draw[<->] (p01) to[bend left=30] (p10); \end{tikzpicture}
```
-/

/-!
@problem image_swap_above
@title The Swap of the Pairs Above the Diagonal
@concept pairs_and_swapping
@difficulty medium
@preamble
`above n` and `below n`, given below, are the finite sets of the pairs `(a, b)` of elements of
`Fin n` with `a < b` and with `b < a`. In the grid of pairs, `a` across and `b` up, the pairs
`(a, a)` form the *diagonal*; those with `a < b` lie above it. `mem_filter` and `mem_univ`, from
the degree section, take apart a filter of `univ`. Two pairs are equal when their entries are:
```lean
#check Prod.mk.injEq  -- ((a, b) = (c, d)) = (a = c ∧ b = d)
#check Prod.swap_prod_mk  -- Prod.swap (a, b) = (b, a)
```
A pattern `⟨a, b⟩` takes a pair apart wherever a pattern goes: `ext ⟨a, b⟩` names the entries of
the arbitrary pair at once, and a pattern inside `rintro` does the same for a pair a hypothesis
gives.
@description
Show that swapping carries `above n` onto `below n`.
-/

/-- @given -/
def above (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

/-- @given -/
def below (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.2 < p.1)

theorem image_swap_above (n : ℕ) : (above n).image Prod.swap = below n := by
  ext ⟨a, b⟩
  rw [mem_image, below, mem_filter]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rw [above, mem_filter] at hxy
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨mem_univ _, hxy.2⟩
  · rintro ⟨_, h⟩
    have hm : (b, a) ∈ above n := by
      rw [above, mem_filter]
      exact ⟨mem_univ _, h⟩
    exact ⟨(b, a), hm, rfl⟩

/-! @end -/

/--
@problem card_below_eq_card_above
@title As Many Pairs Below the Diagonal as Above
@concept pairs_and_swapping
@difficulty easy
@preamble
Swapping is injective, since swapping twice gives the pair back; Mathlib calls the fact
`Prod.swap_injective`.
@description
Show that `below n` and `above n` have the same number of pairs.
-/
theorem card_below_eq_card_above (n : ℕ) : #(below n) = #(above n) := by
  rw [← image_swap_above, card_image_of_injective _ Prod.swap_injective]

/--
@problem image_swap_adj_pairs
@title Swapping Maps the Adjacent Pairs of a Graph onto Themselves
@concept pairs_and_swapping
@kind example
@difficulty medium
@preamble
For a simple graph `G` on `Fin n`, the ordered pairs `(a, b)` with `G.Adj a b` are the *adjacent
pairs* of `G`: an edge between `u` and `v` gives two of them, `(u, v)` and `(v, u)`. As in the
degree section, `h.symm` turns `h : G.Adj u v` around; `SimpleGraph`'s fields are not named as
those of your `Graph` were.
@description
Show that swapping carries the adjacent pairs of `G` onto themselves.
-/
theorem image_swap_adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).image Prod.swap =
      univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) := by
  ext ⟨a, b⟩
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rw [mem_filter] at hxy
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨mem_univ _, hxy.2.symm⟩
  · rintro ⟨_, h⟩
    have hm : (b, a) ∈ univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) := by
      rw [mem_filter]
      exact ⟨mem_univ _, h.symm⟩
    exact ⟨(b, a), hm, rfl⟩

/-!
@concept splitting_by_order
@title Splitting by Order
@kind theorem
An edge joins two different vertices `u` and `v`, and gives two ordered pairs, `(u, v)` and
`(v, u)`. We split the pairs `(a, b)` with `a ≠ b` by which entry is smaller: those above the
diagonal, and their swaps. In the figure the first are filled and the second marked x:
```tikz A 3 by 3 grid of dots: the diagonal open, three above it filled, three below it marked x.
\begin{tikzpicture}[f/.style={circle, fill, inner sep=1.6pt},
  o/.style={circle, draw, inner sep=1.6pt}]
\foreach \i in {0, 1, 2} \node[o] at (\i, \i) {};
\node[f] at (0, 1) {}; \node[f] at (0, 2) {}; \node[f] at (1, 2) {};
\node at (1, 0) {x}; \node at (2, 0) {x}; \node at (2, 1) {x};
\end{tikzpicture}
```
-/

/--
@problem mem_above_or_swap
@title One of a Pair and Its Swap Lies Above the Diagonal
@concept splitting_by_order
@difficulty easy
@preamble
`above n`, from the problems on swapping, is the finite set of the pairs `(a, b)` of `Fin n`
with `a < b`.
@description
Show that for elements `a ≠ b` of `Fin n`, the pair `(a, b)` or the pair `(b, a)` lies in
`above n`.
-/
theorem mem_above_or_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (a, b) ∈ above n ∨ (b, a) ∈ above n := by
  rw [above, mem_filter, mem_filter]
  obtain h | h : a < b ∨ b < a := by omega
  · left
    exact ⟨mem_univ _, h⟩
  · right
    exact ⟨mem_univ _, h⟩

/--
@problem off_diagonal_subset
@title The Pairs Off the Diagonal Are Above It or Swapped
@concept splitting_by_order
@difficulty medium
@preamble
Membership in a union is `mem_union`, as before.
@description
Show that every pair `(a, b)` of elements of `Fin n` with `a ≠ b` lies in `above n` or in the image
of `above n` under swapping.
-/
theorem offDiagonal_subset (n : ℕ) :
    univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) ⊆ above n ∪ (above n).image Prod.swap := by
  intro ⟨a, b⟩ hp
  rw [mem_filter] at hp
  rw [mem_union, mem_image]
  obtain h | h := mem_above_or_swap hp.2
  · left
    exact h
  · right
    exact ⟨(b, a), h, rfl⟩

/--
@problem off_diagonal_eq
@title The Pairs Off the Diagonal
@concept splitting_by_order
@difficulty medium
@preamble
Two finite sets are equal when each is a subset of the other:
```lean
#check Finset.Subset.antisymm  -- s ⊆ t → t ⊆ s → s = t
```
`(x, y).1` is `x`; `simp only at` a hypothesis computes such a projection in it, as it computed a
function.
@description
Show that the pairs `(a, b)` of elements of `Fin n` with `a ≠ b` are exactly those of `above n`
and their swaps.
-/
theorem offDiagonal_eq (n : ℕ) :
    univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) = above n ∪ (above n).image Prod.swap := by
  apply Subset.antisymm (offDiagonal_subset n)
  intro ⟨a, b⟩ hp
  rw [mem_union, mem_image] at hp
  rw [mem_filter]
  obtain h | ⟨⟨x, y⟩, hxy, h⟩ := hp
  · rw [above, mem_filter] at h
    exact ⟨mem_univ _, by omega⟩
  · rw [above, mem_filter] at hxy
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
    simp only at hxy
    have hab : a ≠ b := by omega
    exact ⟨mem_univ _, hab⟩

/--
@problem card_off_diagonal
@title The Ordered Pairs of Different Elements
@concept splitting_by_order
@kind example
@difficulty hard
@preamble
This problem draws on the whole section.
@description
Show that the pairs `(a, b)` of elements of `Fin n` with `a ≠ b` are twice as many as the pairs
of `above n`.
-/
theorem card_offDiagonal_eq_two_mul (n : ℕ) :
    #(univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) = 2 * #(above n) := by
  have hd : Disjoint (above n) ((above n).image Prod.swap) := by
    rw [disjoint_left]
    intro p ha hb
    rw [mem_image] at hb
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hb
    rw [above, mem_filter, Prod.swap_prod_mk] at ha
    rw [above, mem_filter] at hxy
    simp only at ha hxy
    omega
  rw [offDiagonal_eq, card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective]
  omega

end GraphTheory
