# Style for this repository

polya-author's rules and `reference/style.md` hold for every subject here; this file holds what
only this repository needs. Read both before writing.

- Example graphs have vertices `Fin n`; adjacency is stated over `.val` so `omega` decides it.
- A walk is built one step at a time with each adjacency's type written,
  `.cons (by decide : G.Adj 0 1) …`: without it Lean cannot find the middle vertex.
- Every section file of a subject carries the same imports, the subject's whole fence (the
  author's guide §3); the tools merge them anyway, so an import added for one section is in the
  context of all. Graph Theory never imports `Mathlib.Combinatorics.SimpleGraph.Bipartite`: it
  loads `DegreeSum`, Mathlib's handshaking theorem, which the student proves; neither does the
  library module `MyContent.GraphLemmas`, whose imports reach every section's environment too.
- A cycle's adjacency is written without `%` by a variable (`omega` cannot reason about it): the
  path plus the closing edge, on `Fin (n + 3)`.
- Bipartitions and closed sets of vertices are predicates `V → Prop`, never `Set V`.
- `push_neg` is deprecated in this Mathlib: write `push Not`, or avoid it. `interval_cases` is
  outside the fence; split small cases with `obtain h | h : … := by omega`.
- A fact about one named vertex of a small graph is checked by `revert`, `generalize`, then
  `decide` over the vertex; a problem never consists of that alone (rule 16).
- `G.dist u v` is `0` when `v` cannot be reached from `u`: say so before a problem could trip on
  it.
