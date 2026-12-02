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
  path graph plus the closing edge, on `Fin (n + 3)`.
- Bipartitions and closed sets of vertices are predicates `V → Prop`, never `Set V`.
- `push_neg` is deprecated in this Mathlib: write `push Not`, or avoid it. `interval_cases` is
  outside the fence; split small cases with `obtain h | h : … := by omega`.
- A fact about every vertex of a small graph is checked by `decide` on the statement with the
  vertex bound, `∀ m, …` (taught in §6's `define_iso_p4`), not by `revert` and `generalize`,
  which no problem teaches; a problem never consists of that alone (rule 16; §7 round 1).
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
- A concept's introduction carries the mathematics: why the subject wants the notion, its
  definition in words, an example, and its figure. The preamble of a problem that defines the
  notion or applies it in Lean carries the Lean: how the definition is written, and each new Lean
  device, never the mathematics again (the author, 2026-11-26, the last of that day's three
  arrangements: the concept is the page the parser requires, so it teaches the idea, and the
  problem teaches the programming). A theorem's preamble may still say, in a sentence, what the
  theorem means. This overrides polya-author's concept sizes for this repository: an
  introduction is as long as its definition, example and figure need.
- Every concept's introduction has a figure, of any size (the author, 2026-11-25: the student has
  never met graph theory, and a graph is a picture); polya-author's other figure rules hold, and a
  problem's preamble has none, with one exception: an application problem (`@kind example`)
  that brings in a graph or a notion not drawn before draws it in its preamble, after the sentence
  that names it, so the student sees what they are working with (the author, 2026-11-28: the
  triangle of `succ_graph_no_triangle`, the complement of `succ_graph_compl_triangle`, the star
  of `star_leaf_neighbor`). Each idea is drawn once in a section, so a particular graph that
  shows the notion (the successor row shows adjacency, `path4` a finite graph) is its figure, and
  no general one is added beside it. `define_is_adjacency`, split from `define_graph` when the
  figure stood in the problems, stays: it is the step from the two properties to Lean, before
  `structure` (rule 14).
- An edge between drawn nodes is an explicit `--` between named nodes, as in
  `\draw (v0) -- (v1) -- (v2)`. A `\foreach` inside a `\draw` path, `(v0) \foreach \i in {1, ..., 5}
  {-- (v\i)}`, joins the nodes' centers, so the line crosses each circle after the first (§1's
  successor row, published so, 2026-11-26). A figure is checked from the bundle's SVG drawn
  large (900 px), where a line inside a circle shows; a review's small screenshot hid it.
- Every problem has a preamble (the author, 2026-11-24). A preamble for a short theorem says why the
  fact is worth stating and how it is cited, never the field or case that proves it: "that is its
  field `loopless`" in `ne_of_adj` was rule 15 (§1 round 9).
- A figure goes after the sentence that names what it draws, never between a pronoun and the noun
  it refers to: inserted after `emptyGraph`'s sentence, the complete graph's figure made "In its
  fields" read as `completeGraph`'s (§1 round 9).
- A concept brief (`brief.py`) lists no earlier subject here, since the student's first course is
  outside this library: add `plans/STUDENT_BACKGROUND.md`'s Assumed list to every brief before a
  writer reads it, or the writer teaches `Prop`, `def` and `fun` from scratch (§1, 2026-11-24).
- A theorem of the library module `MyContent.GraphLemmas` is named, where a problem first needs it,
  with where it comes from ("This subject's library proves the theorem `reachable_closed`, which
  you use and never prove"): shown as a bare statement, it left two students unsure whether to
  prove it, which needs induction on walks (§4 round 1).
- A `@given` goes in the block of the first problem whose *reference* uses it, since a problem's
  context holds only what its reference uses: `twoEdges`'s `DecidableRel` instance, given with
  `twoEdges_not_connected`, whose reference never calls `decide`, was missing from the context of
  `twoEdges_component_zero_ne_two`, where the route by `decide` the prose offered failed (§4
  round 1; it is now given with `twoEdges_component_zero_eq_one`).
- A problem inserted among published ones may become the first to rely on a device a later
  problem explains: move the explanation into the inserted problem, and leave the later one a
  back-reference. `succ_graph_no_triangle`, placed before `path4_adj_zero_iff`, was the first to
  unfold a graph built with `where` (decision 28, review of the application problems).
- An application problem (plan decision 28) carries `@kind example`: Polya infers `example` only
  for a block with a `@given`, several targets, or directives alone.
- A definition problem whose check accepts several forms says in its description which form to
  write, when later problems rely on the reference's form: `IsBipartition` stated with `↔` and
  explicit `u v`, since later references apply `h u v huv` and take `.mp` (§5 round 1, where two
  students wrote a disjunction and failed later).
- A term the course has fixed in one sense keeps it everywhere a student reads: prose, titles,
  and compounds. §4 made a *cycle* a walk, so the graphs are *cycle graphs*, and neither "Even
  Cycles Are Bipartite" nor "the five-cycle" may name one (§5 vibe-proving review, after round 1
  of §5's review fixed the prose and missed three titles and three compounds). The same holds of
  *path*: §4 made a path a walk, so `path4`, `P4` and `otherPath` are *path graphs*, the term §1's
  `finite_graph` introduction defines, and every title says "The Path Graph …" (§6 round 1, the
  editor; the author, 2026-11-29). Where a term changes, the prose says so at the change, naming
  the Lean the student can look back at: §4's `walk` introduction says that `path4` and `P4` keep
  the name *path graph* now that a path is a walk, and §6 calls `P4` "your `path4` translated to
  Mathlib".
- A theorem's name claims no more than its statement: `cycle_isBipartition`, stated for
  `cycle (2 * m + 1)` only, read as every cycle graph, false for the triangle; it is
  `cycle_two_mul_add_one_isBipartition` (§5 vibe-proving review, BP3).
- A family of graphs whose vertex count is not its parameter (`cycle n` on n + 3 vertices,
  `star n` on n + 2) is defined with a worked instance and the rule for the count: `star 3` with
  its figure; `cycle 0` the triangle, `cycle 3` the cycle graph on six vertices, and the cycle
  graph on k vertices is `cycle (k - 3)`. A later problem on a member such as
  `cycle (2 * m + 1)` then states its vertex count in a sentence of its own (the author, after
  §5's review, found problem 51's description unclear without one).
- A `@given` declaration's name ends in a letter or a digit, never a prime: the grader finds a given
  in the student's answer by a pattern ending in a word boundary, which never matches after
  `'`, so a given named `P4'` failed every answer, the reference among them ("the problem provides
  `P4'` in its starting code"; §6, renamed `otherPath`; the fix to the publisher was handed over).
- A reference proof uses only devices the student has met, since the reveal shows it as the proof to
  write: `refine` is on `STUDENT_BACKGROUND.md`'s "not assumed" list and no problem has taught it, so
  a reference builds a conjunction with `have` and `⟨…, …⟩`; the tactic `;` and a vertex written
  `⟨k, h⟩` inside an `omega` step are avoided too (name the vertex first, §4's
  `star_connected`). Specs, which the student never sees, may use anything (§8 round 2, four
  references).
- A statement never leaves a course name that Lean also has at its root to be resolved without an
  expected type: `star` is also `Star.star`, and with a numeral argument (`star 2`, not `star n`)
  nothing rules the root one out, so `(star 2).Walk u v` elaborates in the build but
  fails Polya's re-read of the statement ("failed to synthesize instance"); write
  `SimpleGraph.Walk (star 2) u v`, where a graph is expected (§9's `star_two_not_is_eulerian`,
  2026-11-30). `Iso (star 2) P4` and `(star 2).degree` inside a proof are safe.
- A concrete member of a family that has its own `DecidableRel` instance from an earlier section
  and the family's generic one (`cycle 1`, `cycle 2` and `cycle 3`, given in §5 and §9, and
  `cycle n` in §12) has two instances. A theorem stated with the generic one (`cycle_degree 1 v`)
  and a term the student elaborates with the specific one (`e.card_neighborhood_eq 0` for
  `e : Iso P4 (cycle 1)`) give two `#(neighborhood (cycle 1) _)` that `omega` and `rw` treat as
  different, with no message a student can read. No problem combines the two: state it for the
  variable `n`, or pick a graph with one instance (§13's draft `p4_not_iso_cycle_one`,
  2026-12-01, replaced by `star_two_not_iso_p4_neighborhoods`).
- A worked example in a preamble compiles in **that problem's context**, which holds only what its
  reference uses, not the whole section: `ring4.IsEulerian` in `house_has_euler_trail`'s preamble
  was "Unknown identifier" there (§9 re-read, 2026-11-30). Grade a preamble's `lean` block with
  `check.py` against the problem, or build it from Mathlib and the problem's givens alone. The same
  holds of a name the prose offers as a tool: §6's capstone pointed to `isoPentagram`, which its
  context does not hold, and a student who used it failed (decision-30 batch, 2026-11-30). A name
  outside the context may be mentioned only as a pattern to repeat, and `checks.py names` with its
  `_ok.txt` reason is where that is decided.
