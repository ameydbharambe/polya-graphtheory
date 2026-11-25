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
- A route the prose offers is compiled exactly as the prose states it, with nothing added: "`simp
  only [SuccAdj] at h`" offered alone failed before `omega`, because the goal also needed unfolding
  (§1, 2026-11-15).
- Where a proof relies on Lean seeing through a definition (`intro` on a goal `G.IsSubgraph H`, `h.1` on a
  hypothesis `h : G.compl.Adj u v`, `simp only [d]` unfolding a structure built with `where`), the
  first problem that relies on it says so, once.
- A structure's spec also proves that some instance with an edge exists, so a field stated too
  strongly (`loopless : ∀ u v, ¬ Adj u v`) is rejected, and it pins each field's type
  (`example (G : Graph V) : V → V → Prop := G.Adj`), so a Bool-valued field is rejected.
- A definition whose fields are each one token, or a theorem that is the subject's own earlier
  theorem applied, is not a problem (rule 16): it is given, or said in prose.
- Student prose uses American spelling: neighbor, color.
- `grind` given a problem's own definitions or key lemma (`grind [path4, SuccAdj]`) is not a
  rule-16 shortcut: rule 16 names `simp`, `rfl`, `decide`, `exact?`, `aesop`, `inferInstance`
  closing alone, plain `grind` fails, and the hint is the problem's idea (§1 review, 2026-11-15).
- A reference reuses an earlier result only through what the student has met by then, and the
  prose never announces the reuse field by field: "so its symmetry and looplessness are already
  proved", after "Lean sees through `succGraph`", paired each field of `path4` with the term that
  closes it (rule 15) and leaned on "sees through", taught five problems later (§1 fresh review,
  2026-11-17, reverted).
- A theorem's name writes a predicate `IsX` as `isX`, as Mathlib does: `Graph.IsSubgraph` gives
  `Graph.compl_isSubgraph_compl` (plan decision 16).
