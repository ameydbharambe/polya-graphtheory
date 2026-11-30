# Graph Theory: concept sizes

The size of each concept's introduction, for the whole subject at once, in the order a student
meets the concepts [R: polya-subject `reference/concepts.md`, "The sizing table"]. The author's
commit of this file is its approval. The blind concept writer writes each introduction to its
size, after the section's reviews (`reference/section.md` step 11a).

- **Short**: a fact, or a small variation on notions the student has.
- **Standard**: a new definition or construction built from known ones.
- **Major**: a notion the subject is organized around, which a textbook would open a chapter
  with.

Slugs of §1 are as built; the others follow `plans/GRAPHTHEORY_PLAN.md` and are fixed at each
section's build. Since 2026-11-26 (`STYLE.md`, plan decision 23) every introduction in this repository gives the
mathematics, its definition, an example and its figure, and the problems' preambles give the Lean;
the sizes below no longer govern the introductions.

| § | concept | kind | size | why |
|---|---|---|---|---|
| 1 | `adjacency` | definition | Standard | a graph described by its adjacency relation, a relation as a two-input proposition; names neighbors |
| 1 | `graph` | definition | Major | the subject's central notion: a simple graph, symmetric and loopless, defined by the student |
| 1 | `finite_graph` | definition | Short | small graphs on `Fin n`, a variation on `graph` with numbered vertices |
| 1 | `complete_empty` | definition | Short | the two extreme graphs on any vertex type, each a direct instance of `graph` |
| 1 | `subgraph` | definition | Standard | a new relation between graphs, the one later sections compare graphs by |
| 1 | `complement` | definition | Standard | a new construction, edges and non-edges exchanged |
| 2 | `simple_graph` | definition | Standard | Mathlib's `SimpleGraph` and its correspondence with the student's `Graph` |
| 3 | `finite_sets` | definition | Short | `Finset`, `filter` and `#` on numbers, the tools to count neighbors |
| 3 | `neighborhoods` | theorem | Standard | a vertex's neighbors as a finite set, and Mathlib's version |
| 3 | `degree` | theorem | Major | a chapter-opening notion; states the handshaking theorem and its double count, proved in §14 |
| 4 | `walks` | theorem | Major | walks, reachability, and Rosen's names for trails, paths, circuits and cycles beside Mathlib's |
| 4 | `connected_graphs` | theorem | Standard | connectedness, built from reachability |
| 4 | `components` | theorem | Standard | components, the classes of reachability |
| 5 | `bipartite_graphs` | definition | Standard | a bipartition, built from adjacency; read along walks of two steps |
| 5 | `two_colorings` | theorem | Standard | proper colorings, Mathlib's version, and their equivalence with bipartitions |
| 5 | `odd_cycles` | theorem | Short | a fact: the five-cycle is not bipartite |
| 6 | `isomorphism` | definition | Major | when two graphs are the same up to relabeling; a chapter-opening notion |
| 6 | `invariants` | theorem | Standard | properties isomorphisms carry, and why agreeing invariants are not enough |
| 7 | `distance` | theorem | Standard | distance as the least walk length, with its convention for unreachable pairs |
| 7 | `shortest_walks` | theorem | Standard | the method of an upper bound by a route and a lower bound against every shorter walk |
| 8 | `trees` | definition | Major | acyclic graphs and trees, defined by the student; a chapter-opening notion (Rosen 11) and core in every CS curriculum |
| 8 | `spanning_trees` | definition | Short | a tree inside a graph on all its vertices, a variation on `trees` and §1's subgraphs |
| 8 | `rooted_trees` | theorem | Short | a tree with a chosen root, whose levels are §7's distances |
| 8 | `directed_graphs` | definition | Standard | a new definition built from §1's `Graph` without its axioms; in-neighborhoods as §3's filters |
| 9 | `hamilton` | theorem | Standard | Hamilton paths and cycles, built from §4's paths and cycles |
| 9 | `euler_trails` | theorem | Standard | Euler trails and circuits, and the parity of degrees they force |
| 10 | `images` | theorem | Standard | the image of a finite set under a map, and injectivity |
| 10 | `disjoint_unions` | theorem | Short | a fact: disjoint sets add their sizes |
| 10 | `pairs_and_swapping` | theorem | Standard | ordered pairs and the swap, new to the student |
| 10 | `splitting_by_order` | theorem | Short | a fact: distinct pairs split by which end is smaller |
| 11 | `colors_that_cannot_suffice` | theorem | Short | a fact: the complete graph needs a color per vertex, by injectivity |
| 12 | `cycles` | theorem | Short | a fact about the cycle family of §5: two neighbors at every vertex |
| 12 | `complete_bipartite` | definition | Short | a variation on §5's bipartite graphs |
| 12 | `complements_and_regular` | theorem | Standard | the degrees of a graph and its complement, and regular graphs |
| 13 | `degree_invariant` | theorem | Short | a fact: degree is an isomorphism invariant, proved for the student's `Iso` |
| 14 | `calc` | theorem | Short | a chain of equalities, a device on counts already proved |
| 14 | `indicators` | theorem | Short | a count written as a sum of ones |
| 14 | `double_sums` | theorem | Standard | sums over pairs as sums of sums, new to the student |
| 14 | `edges_as_pairs` | definition | Standard | an edge represented by an ordered pair with its smaller end first |
| 14 | `handshaking` | theorem | Major | the handshaking theorem, proved by double counting; the subject's culminating proof |
| 14 | `consequences` | theorem | Short | facts from the handshaking theorem: evenness and regular graphs; the `@goal` |

41 concepts: 6 Major, 20 Standard, 15 Short; 15 asking mainly for definitions, 26 for theorems
(§8's four added, and §13's three concepts moved into §14, by plan decision 29).
