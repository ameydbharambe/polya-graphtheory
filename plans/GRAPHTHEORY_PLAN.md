# Graph Theory: the plan

The subject `graphtheory` (`MyContent/GraphTheory.lean`), titled "Graph Theory", in the
repository titled `polya-graphtheory`.

**How this plan marks its claims.** **[R]** is a requirement of the authoring rules, the tools or
the process, with its source: polya-author's `SKILL.md` (rules 1–17) and `reference/*.md`, the
author's guide `polya/docs/authoring.md` in polya-publisher ("guide §N"), polya-subject's
`SKILL.md` and `reference/*.md`, or the tools' code. **[P]** is this plan's recommendation, which
the author may overrule without breaking a rule. **Compiled** means checked by a file under
`plans/probes/`; **scratch-compiled** means checked on 2026-11-24 by a scratch file outside the
repository, under the same imports ("Evidence"); **proposed** means not yet checked. Whether a compiled exercise suits a beginner
is a separate question, answered by the blind student reviews, never by a compile.

## The process this plan feeds

Checked against polya-subject's `SKILL.md`, `reference/plan.md`, `reference/section.md`,
`reference/reviews.md`, `reference/final.md`, against `scripts/state.py`'s code, and by running
`state.py` on throwaway copies of this repository in each git state below.

- **Plan approval** [R: SKILL.md, "The author's gates" 1; plan.md, "Writing it" 4] is the
  author's *commit* of this file, after every open decision is answered and written into
  **Decisions** (plan.md, "Writing it" 3) and every assumption is compiled ("Writing it" 2).
- **What `state.py` actually checks** [R: its code]: it calls the plan approved when
  `git ls-files` lists it, and `git ls-files` lists a staged file too. Staging alone therefore
  reads as approval (run: the plan staged, nothing committed, `state.py` moves on to §1). The
  approval is the commit; nothing should be staged before the author commits.
- **Section files and git** [R: its code, run]: a section file it finds untracked is "drafted,
  never committed"; committed and unchanged, "committed" (finished); staged or changed after a
  commit, "modified", which reads as `reopened` when no section is in progress. So the empty
  `MyContent/GraphTheory/Graphs.lean` must never be committed or staged before §1 is built:
  committed with the plan, `state.py` skips §1 (run: `next … §2 … not started`). The author's
  choice (decision 12): the file stays untracked and its import is removed from the subject root
  until §1 is committed, so `state.py` reports §1 as drafted, never committed, lacking an import
  in the subject root, and §1 resumes at the first step whose trace is missing.
- **After the approval commit**, the next session starts §1 with `reference/section.md`'s twelve
  steps: probe the fence, the Lean, the specs tested against variants, rules 14–17 problem by
  problem, the prose, the wiring (root import, `@goal`, the README row, this plan's
  **As built**), extract with 0 errors, `checks.py all`, the prose's claims compiled, then the
  editor and blind student reviews until a round is clean or three have run.
- **Concept introductions** [R: polya-subject `reference/section.md` step 11a and
  `reference/concepts.md`, from polya-publisher v0.9.6]: after a section's reviews, each of its
  concepts gets its introduction from a blind writer, an editor and a trim, at the size
  `plans/CONCEPT_SIZES.md` gives it (Short, Standard or Major), a table the author approves by
  committing it (decision 19).
- **Section approval** [R: SKILL.md gate 2; section.md step 12] is the author's commit of that
  section, after its summary. The agent commits only when told to in that session.
- **Testing in the app** [R: SKILL.md gate 3; section.md step 12]: the first section that uses a
  running example's encoding names three of its problems for the author to solve in the app
  before that section's commit: §1, §4, §5, §8 and §14 here (decisions 18, 29). How (decision 11,
  settled): the author publishes the subject privately, as it stands. Verified, by reading the guide and the
  tools' code (not by publishing):
  - **Uncommitted drafts publish.** `polya publish` reads the working tree; git only supplies the
    commit hash it records beside the bundle (`polya/project.py`, `commit`; the check for
    uncommitted files is used by `polya migrate` alone). What publish does require [R: guide §7]:
    `about.yaml`'s title and description, an `@author`, the license and its `LICENSE` file,
    exactly one `@goal` (each section build moves it to its last concept, section.md step 7),
    the pins, every problem extracting clean, the author role and an API key.
  - **It stays private until shared** [R: guide §7, "Sharing"]: "A subject you publish is yours
    alone until you share it", and publish says so on its `shared` line.
  - **Publishing again** [R: guide §7]: a change to what a check sees (a stub, a spec, a
    reference) makes a new version of that problem, a wording edit refreshes it in place, a
    dropped problem is hidden with its history; a student keeps the version they hold until they
    move, and their solves are then re-verified against the new check. While the subject is
    private the only progress involved is the author's. A slug, once published, is the key
    progress hangs on [R: rule 8]: renaming one leaves the old problem hidden and makes a new one.
    Before sharing, `polya unpublish graphtheory --delete` would start the subject over at
    version 1, with every test solve gone [R: guide §9]; that is optional.
- **The three moments, kept apart**: a *testing publication* is private and repeatable, at each
  gate-3 section, before its commit; *section approval* is the author's commit; *final sharing*
  comes after the whole-subject passes [R: final.md] and the author's publish (gate 4), when the
  author asks to share from the app's library and an admin approves [R: guide §7, "Sharing"].
  The agent publishes nothing.

## What the subject is

A first course in graph theory on simple graphs, ordered for an undergraduate in computer science
(decisions 18, 21, 29). Every section is part of the course, and the order is the priority. The
first part, §1–§8, is what a computer science student needs first: what a graph is (the student's
own `Graph`), Mathlib's `SimpleGraph`, neighborhoods and degree, walks and connectivity, bipartite
graphs and two-colorings, isomorphism, distance, and trees, with spanning trees, rooted trees and
directed graphs (decision 29; every CS curriculum puts trees in its core). The second part,
§9–§14, comes after it: Euler and Hamilton paths, counting, coloring, the special families of
graphs, isomorphism invariants, and, in one long last section, finite sums and the student's proof
of the handshaking theorem, whose last concept is the goal ("Order and the goal", below).
Planarity, matching and hypercubes are left out (decision 29). "Thorough" (decision 4) means the selected foundations treated thoroughly,
not every result of Rosen's chapter: a topic whose mathematics or Lean needs substantial machinery,
long proofs or extra lessons is left out, with at most a sentence where it would naturally arise
(decision 10). It is this library's first subject.

## Who the student is

A student who knows basic Lean and no graph theory (decision 2). `plans/STUDENT_BACKGROUND.md`'s
**Assumed** list is authoritative; everything else a problem uses is taught before it is needed
[R: rule 14]. Besides the Lean particular to graphs, the first part (§1–§8) teaches general Lean
the background does not hold: `structure`, `Fin n`, finite sets (`Finset`, `filter`, `#`, `⊆`,
`erase`), `if … then … else`, `by_cases`, decidability arguments, `Iff.trans`, `fin_cases`. The
second part adds images, injective maps, disjoint unions, pairs and `Prod.swap`, order case
analysis on `Fin n`, finite sums, double sums, indicator sums and `calc`. The **Prerequisite
ledger** has each.

## The source

Kenneth H. Rosen, *Discrete Mathematics and Its Applications*, 8th ed. (McGraw-Hill, 2019),
Chapter 10, Graphs, and Chapter 11, Trees (11.1 and 11.4 only, decision 29), as a syllabus
only [R: polya-author, "Sources and licenses"]. The subject's
`@reference` line carries the citation and the publisher's URL (decision 8).

| Rosen | topic | here |
|---|---|---|
| 10.1 | graphs and graph models | §1 (the student's `Graph`), §2 (Mathlib's `SimpleGraph`); multigraphs and directed graphs mentioned only |
| 10.2 | neighbors, degree | §3 |
| 10.2 | the handshaking theorem | stated, with the idea of its proof, in §3; proved by the student in §14 |
| 10.2 | bipartite graphs | §5 |
| 10.2 | C_n | defined in §5; every vertex has two neighbors, §12 |
| 10.2 | K_n, K_{m,n}, regular graphs, complements' degrees | K_n defined in §1, its degrees in §3; the rest §12 |
| 10.2 | subgraphs, complements | §1; neighborhoods in a subgraph, §3; complements' degrees, §12 |
| 10.3 | isomorphism, invariants | §6; the student's proof that degree is an invariant, §13 |
| 10.4 | walks (Rosen's paths), connectedness, components | §4 |
| 10.5 | Euler and Hamilton paths | §9; the vocabulary of trails, paths, circuits and cycles, §4 |
| 10.6 | distance, unweighted | §7 (decision 5) |
| 10.8 | coloring | two-colorings, §5; fewer colors that cannot suffice, §11 |
| 10.1 | directed graphs | §8's last concept, brief (decision 29): the student's `Digraph`, in-neighborhoods and in-degree |
| 11.1 | trees, rooted trees | §8 (decision 29); the facts that need induction or edge counting (n − 1 edges, unique paths) explained |
| 11.4 | spanning trees | §8, the definition and an example; existence explained (decision 29) |
| omitted | representations and matrices (10.3), counting walks (10.4), cut vertices and bridges (10.4), the odd-degree corollary (10.2), the converse Euler theorem and Dirac/Ore (10.5), weighted shortest paths (10.6), planarity (10.7), matching (10.2), hypercubes Q_n (10.2), m-ary trees and tree traversal (11.1–11.3), minimum spanning trees (11.5) | decisions 4, 10 and 29 |

## The environment: one fence for the whole subject

[R: guide §3, "Sections, Concepts, and Problems": "Every section file of a subject carries the
same imports; a section may also import the sections before it."] The tools agree: extraction
gathers every section's outside imports into one fence (`_parse_root`, `_section_imports` in
`polya/annotate.py`), and every check runs in an environment whose header is exactly those
imports (`import_header` in `polya/check/service.py`; guide §7, "The environment"), with all
they import in turn. So whatever any section imports, every section's problems compile against.

Every section file's imports, from §1:

```lean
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
```

**`MyContent.GraphLemmas`** [R: guide §3, "The library"] is a library module: under `MyContent/`,
imported by the library root `MyContent.lean` before `MyContent.GraphTheory`, with no
annotations. It holds `reachable_closed` (§4) and, from §8's build, `noCycle_of_rank` (§8: no walk is a cycle
when each vertex has at most one neighbor of smaller rank; compiled in `plans/probes/Trees.lean`),
each with a docstring, and imports only `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`. It is written in §1's build, so that
every section carries the same imports from the start [P]; adding it only at §4 would mean either
§1–§3 carrying different imports from §4–§14, against the guide's sentence, or reopening
committed sections. Being in the environment from §1 is harmless: the student meets a library
name only in a statement, in hover, and in the Tools tab, which lists what the section's
solutions use [R: guide §3, "The library"], and nothing before §4 uses it. Publish checks it for
`sorry` and stray axioms and sends its compiled file [R: guide §7].

**The whole environment, audited** (compiled, `plans/probes/Isolation.lean`): these Mathlib
imports load 2568 modules, none of this project's; `GraphLemmas`'s one import is among them, so it
adds itself and nothing else. The library root's other module, `MyContent.Basic` (Lake's
template, `def hello`), is imported by no section and so is not in the environment.

**Mathlib's handshaking theorem is never in it** [P, following decision 7]: the module that
proves it, `Mathlib.Combinatorics.SimpleGraph.DegreeSum`, is not loaded; a scan of every
`SimpleGraph` declaration whose name joins degree with sums, darts, parity or edge counts finds no
sum-of-degrees theorem (the only degree-parity facts are the Euler lemmas, which need an Eulerian
walk). Of the modules this subject could use, only `Mathlib.Combinatorics.SimpleGraph.Bipartite`
loads `DegreeSum` (compiled, module by module), and `Mathlib.Combinatorics.SimpleGraph.Acyclic`,
Mathlib's trees, which imports `Bipartite` and `DegreeSum` both (read, 2026-11-29): §8's trees are
the student's own (decision 29). Policy: **no section and no library module ever
imports `Bipartite` or `DegreeSum`**, so the theorem stays out of every section, the section
that proves it (§14) included. The parity-of-sums lemma behind Rosen's odd-degree corollary
(`Mathlib.Algebra.BigOperators.Ring.Nat`) is not loaded either, which is why that corollary is
omitted (decision 10).

## Running examples and their encodings

Compiled in `plans/probes/Course.lean`. The cost is what the student touches per problem.

| example | encoding | first used | cost to the student |
|---|---|---|---|
| the successor graph | the student's `Graph ℕ`, `m + 1 = n ∨ n + 1 = m` | §1 | `omega` |
| the student's `Graph` | `structure Graph (V : Type)` with `Adj`, `symm`, `loopless` | §1 | none beyond the structure |
| small graphs on `Fin n` | `path4 : Graph (Fin 4)` over `.val`; as a `SimpleGraph`, `P4 := path4.toSimpleGraph`, given in §4 P1 with its `DecidableRel` instance | §1; as `SimpleGraph` §4 | `.val`, and `omega` comparing `Fin n` by value; `decide` on named vertices |
| walks | Mathlib's `G.Walk u v`; each step's adjacency written with its type, `(by decide : P4.Adj 0 1)` | §4 | the ascription; `⟨w⟩` for reachability |
| the cycle `C_{n+3}` | `cycle n : SimpleGraph (Fin (n + 3))`: the path `0 … n+2` and the edge from `n+2` back to `0` | §5 | `omega`; case split on the vertex |
| rank functions | `f : V → ℕ` changing by one along each edge, at most one lower neighbor per vertex, for `noCycle_of_rank` | §8 | `omega`; `by_cases` and `if_pos` for a rank by cases |
| the directed path | `dpath n : Digraph (Fin (n + 1))`, `i.val + 1 = j.val`, on the student's `Digraph` | §8 | `.val`, `omega` |
| edges as ordered pairs | `edges G` = adjacent pairs `(u, v)` with `u < v`, on `Fin n` | §14 | `Prod.swap`, membership bookkeeping |

Gate 3 falls on the first section of each: §1, §4, §5, §8, §14.

Encodings rejected [P]: a cycle's adjacency by `%` (`omega` cannot reason about `%` by a
variable); `K_{m,n}` on `Fin m ⊕ Fin n` (sum types are new Lean for no mathematics; decision 6
prefers `Fin`); a general `[Fintype V] [LinearOrder V]` in §14 (three instance arguments in the
hardest section, all of which `Fin n` has).

## Rule 17: what the student defines, and what is handed over

[R: rule 17, in full] "A structure the subject teaches is the student's to define first. A
concept that introduces a topology, a group, a homomorphism opens with the student defining it;
Mathlib's version arrives afterwards, by a handoff the prose explains. A subject that only uses a
structure it does not teach takes Mathlib's directly." Where a correspondence holds by definition
(`rfl`), its proof is not lengthened into a problem: the prose shows it, and the problem is a use
of it [P, at the author's request].

| notion | the student defines | the correspondence, proved by the student | supplied | Mathlib's used later? |
|---|---|---|---|---|
| graph (§1–§2) | `Graph` (structure), `completeGraph`, `emptyGraph`, `Graph.IsSubgraph`, `Graph.compl` | `toSimpleGraph`, `toGraph` (definitions); a graph is determined by its adjacency. `compl ↦ ᶜ`, `completeGraph ↦ ⊤`, `IsSubgraph ↦ ≤` hold by `rfl`: named in §2's introduction and practised in §2's applications (decision 25); no later preamble shows the `rfl`, since no proof needs it; the round trips are not shown (§2 As built) | `SimpleGraph`, `⊤ ᶜ ≤`, `Adj.symm`, `Adj.ne` | yes, from §3; the first use of a §1 theorem on a `SimpleGraph` is `(toGraph S).ne_of_adj`, in §3 P6 |
| neighborhood (§3) [P: a definition, not a structure] | `neighborhood G v := univ.filter (G.Adj v)` | `neighborhood_eq_neighborFinset` (§3 P3); the degree `#(neighborhood G v)` is Mathlib's `G.degree v` by `card_neighborFinset_eq_degree`, shown in prose | `neighborFinset_eq_filter`, `card_neighborFinset_eq_degree` | yes |
| bipartite (§5) | `IsBipartition G P` | §5 P8–P9: a proper two-coloring gives a bipartition; a bipartition with decidable sides gives a proper two-coloring | `Colorable`, `Coloring.mk` | as `Colorable 2`, in §5's prose |
| coloring (§5) | `IsProperColoring G k c` | `toColoring` (§5 P6) | `Coloring.mk`, `Colorable` | yes, §11 |
| isomorphism (§6) | `structure Iso G H` | `Iso.toRelIso` to Mathlib's `≃g`, given in §6 P3 (each field one term [R: STYLE.md]) and explained | `≃g`, `SimpleGraph.Iso.degree_eq` | yes, in §6 P3; the student proves the invariant for their own `Iso` in §13 |
| tree (§8) | `IsAcyclic`, `IsTree`, `IsSpanningTree` | none: Mathlib's `IsAcyclic` and `IsTree` are in `Acyclic`, which the fence never loads (it imports `DegreeSum`) | `noCycle_of_rank` (library module); Mathlib's `Walk.IsCycle`, `IsCycle.mapLe` | no |
| directed graph (§8) | `structure Digraph`, `inNeighborhood` | none: Mathlib's `Digraph` is not in the fence, and the brief topic needs no handoff | — | no |
| edges (§14) | `adjPairs G`, `edges G` | none: Mathlib's `edgeFinset` is never used | — | no |
| walk (§4) | — (see below) | — | `Walk`, `nil`, `cons`, `reverse`, `append`, `length`, `getVert`, `Reachable`, `Connected` | yes |
| trail, path, circuit, cycle (§4, vocabulary; §9, problems) | — (see below) | — | the predicates, `isTrail_def`, `isCycle_def` | yes |

**Walks** (decision 9). The rule's subject is *a structure*, and its examples, a topology, a group,
a homomorphism, are structures: data with axioms. Mathlib's `G.Walk u v` is not a structure but an
inductive type, a list of steps; so on the rule's words it does not require a student definition,
and §4 uses Mathlib's `Walk` directly, opening with exercises that build, reverse and join walks.
This is a reading of the rule, not an exception to it. For the record, the smallest student
definition and handoff, should the author read the rule more widely: a warm-up on recursion over
`ℕ`, the walk as an `inductive` (Polya poses an `inductive` as a problem: the student gets its head
with an empty `where`, tags.md), its length by recursion, and `toWalk` by recursion: about four
problems and two new pieces of Lean (`inductive` families, recursion), neither in the background.

**Trails, paths, circuits, cycles**, assessed separately. Mathlib writes each as a `structure` of
type `Prop`, so they are structures in Lean's sense, but properties of a walk rather than
structures the subject teaches in the rule's sense; §4 explains them, with Rosen's names, and §9
poses no problem whose answer is one of them except the Hamilton cycle, which unfolds
`isCycle_def` and `isTrail_def`.
- *Path* (no repeated vertex, `p.support.Nodup`): the cheapest to define, one problem plus
  `support` and `List.Nodup`. Not defined [P]: no exercise needs it, since the Hamilton problems use
  `IsHamiltonian`, which counts each vertex once.
- *Trail* (no repeated edge, `p.edges.Nodup`): a student definition needs `Sym2`, the unordered
  pairs §14 avoids. Mathlib's is used.
- *Circuit*, *cycle*: defined from trails, so the same; Mathlib's are used through `isCycle_def`.

**Bipartitions, exactly.** Mathlib's `G.IsBipartiteWith s t`: `s` and `t` disjoint, every edge
with one end in each; a vertex may lie in neither. The student's `IsBipartition G P`: every vertex
has a side, every edge crosses. Compiled (`plans/probes/Bipartition.lean`, which imports
`Bipartite` for this alone, outside the fence): `IsBipartition G P → IsBipartiteWith {v | P v}
{v | ¬ P v}`; `IsBipartiteWith s t → IsBipartition G (· ∈ s)`, whose other side is the complement
of `s`, not `t`; and for fixed parts the converse fails (`⊥` on one vertex with `∅` and `∅`). The
student never meets `IsBipartiteWith`; the handoff is to `Colorable 2`, in §5.

## Prerequisite ledger

Everything a reference uses beyond `STUDENT_BACKGROUND.md`'s **Assumed** list [R: rule 14]. The
columns: **shown**, a worked example in a problem's prose, the device on a parallel case [R: rule
15]; **practised**, an exercise whose prose names the device; **required**, the first exercise
whose prose does not. Pn is the section's nth problem below. A row whose practice comes after its
first required use is a defect; there are none. No row of the first part (§1–§8) depends on the
second (decisions 18, 21).
Each row is checked again against the Lean at the
section's step 5 [R: section.md].

The first part (§1–§8):

| item | shown | practised | required |
|---|---|---|---|
| `structure`, `where` instances; type parameters and implicit arguments | §1 P1a (`{V : Type}`, braces); §1 P2 (`structure`, field binders; `where`: §1 P3) | §1 P3 | §1 P5; §6 P1 |
| `simp only [d] at h ⊢`, `⊢`; a negation as a function to `False` | §1 P3 | §1 P3 | §1 P5 |
| `simp only [d]` unfolding a graph built with `where` | §1 E1 (`succ_graph_no_triangle`, decision 28; it was §1 P6's before decision 28) | §1 P6 | §2 P3b (`path4_ne_top`) |
| `intro` and `.1`/`.2` through a definition | §1 P10, P11 | §1 P11 | §3 P4 |
| two-input proposition-valued functions `ℕ → ℕ → Prop` (a relation) | §1 P1 preamble, on `≤` | §1 P1 | §1 P1 |
| relation properties, symmetric and irreflexive; a simple graph | §1, the `graph` concept's introduction, with loops, multiple edges and *simple* | §1 P1a (`IsAdjacency`); §1 P2 (the structure's fields) | §1 P3 |
| `Fin n`, its fields `val` and `isLt`, numerals in `Fin n`, the display `↑i` of `i.val`, `omega` over `.val` | §1 P5 (the `structure Fin` block) | §1 P6 | §5 P2 |
| `cases` on a structure and on an equation between structures; equal proofs | §2 P3 (the pattern on `Fin 4`) | §2 P3 | — |
| `SimpleGraph`, the `Std.Symm`/`Std.Irrefl` fields (`class` blocks), a field of a field | §2 P1 (P2: `.irrefl`) | §2 P2 | §3 P3 |
| `SimpleGraph.Adj.symm`, `.ne` (`h.symm`, `h.ne` on an adjacency) | §3 P6's preamble | §3 P6 | §3 P6 |
| `⊤ ᶜ ≤` as Mathlib's names for §1's constructions | §2's introduction | §2 P1b (`≤`, `∀ ⦃u v⦄`), P1c (`ᶜ`, `SimpleGraph.compl_adj`), P3b (`⊤`, `SimpleGraph.top_adj`), E1 (`ᶜ`, `compl_adj`, decision 28) | §3 P4 (`≤`); §3 P8 (`⊤`) |
| `toGraph G`, to use a §1 theorem on a `SimpleGraph` | §2 P2 | §3 P6 | §12 P5; §14 P3 |
| `Finset`, `range`, `filter`, `mem_filter`, `#(s)` (the grader refuses `#` before a bare name) | §3 P1 | §3 P2 | §3 P5 |
| `rw [d]` unfolding a definition | §3 P1 (on `atLeastThreeBelow`) | §3 P2–P5 | §3 P4 |
| `univ`; `mem_univ` | §3 P2; §3 P5 | §3 P5 | §3 P6 |
| `⊆` on finite sets, proved by membership | §3's `finite_set` introduction (`A ⊆ B`); §3 P1 (preamble, `atLeastThreeBelow n ⊆ range n`) | §3 P4 | §3 P6 |
| `[DecidableRel G.Adj]` arguments; a given `instance` for a concrete graph | §3, prose; the instance first in §3 E1 (`star n`, decision 28), then §4 P1 | §3 P2 | §6 P2 |
| `neighborFinset_eq_filter` | §3 P3 | §3 P3 | — |
| `G.degree v` as `#(neighborhood G v)` (`card_neighborFinset_eq_degree`, by name only in §14) | §3 P7, in words | §14 P6 | §14 P6 |
| `#check`; `card_le_card`, `card_range` | §3 P1b (decision 26) | §3 P1b | §3 P7 |
| `mem_erase`, `card_erase_of_mem`, `card_fin` (`Finset.card_fin`, decision 26) | §3 P6–P7 (prose names them) | §3 P7 | §3 P8 |
| `decide` for a fact about named vertices | §4 P1 (adjacency steps) | §4 P1 | §4 P5b |
| `Walk.nil`, `Walk.cons`, type ascriptions | §4 P1 | §4 P1 | §4 P5b |
| `Nonempty`; `Reachable` as `Nonempty (Walk …)`: `⟨w⟩` | §4 P1 | §4 P1 | §4 P5b |
| `obtain ⟨w⟩` on a reachability | §4 P2 | §4 P2 | §4 P5 |
| `Walk.reverse` | §4 P2 | §4 P2 | §4 P3 |
| `Walk.append`, `length_append`, `length_reverse` | §4 P3 | §4 P3 | §7 P1 |
| `getVert`, `getVert_zero`, `adj_getVert_succ` | §4 P4 | §4 P4 | §4 P5 |
| `decide` on a statement about every vertex of `Fin 4` (`revert` and `generalize` never needed: §7 P5 decides `∀ m, …` directly) | §6 E1 (`define_iso_p4`, preamble) | §6 E1 | §7 P5 |
| `Walk.eq_of_length_eq_zero` (supplied) | §4 P5, prose | §4 P5 | §7 P5 |
| `Reachable.refl` (supplied) | §4 P5b, prose | §4 P5b | §4 E3 (`star_connected`) |
| `Reachable.symm`, `.trans` (supplied) | §4 P6, prose | §4 P6 | §4 E3 (`star_connected`) |
| `fin_cases` | §4 P5b | §9 P1 | §9 P2 |
| `reachable_closed` (library module) | §4 P7 (prose, docstring) | §4 P7 | §4 P9 |
| `connectedComponentMk`, `ConnectedComponent.eq` | §4 P8 | §4 P8 | §4 P9 |
| trail, path, circuit, cycle, with Rosen's names (the words: §4's `walk` introduction); `IsTrail`, `IsPath`, `IsCircuit`, `IsCycle` (the Lean: a §9 preamble, decision 23) | §4, prose; §9 | §9 P2 | — |
| `if … then … else`, `by_cases`, `if_pos`, `if_neg`, through `simp only` inside a `fun` applied to a vertex (where `rw` does not find the `if`) | §5 P7 (a parallel case in its preamble) | §5 P7 | §5 P9 |
| `not_not` | §5 P4 (preamble) | §5 P4 | — |
| `Colorable` (Mathlib's definition shown), `⟨col⟩` | §5 E3 (`p4_colorable_two`) | §5 E3 | §11 P1 |
| `Fin.ext_iff`; `isLt` as a hypothesis | §12, before P1 (§5 does not need them: `omega` reads `Fin 2` directly, §5 round 1) | §12 P1 | §12 P1 |
| `IsProperColoring`, `Coloring.mk` | §5 P5–P6 | §5 P6 (`Coloring.mk`), P9 (`IsProperColoring`) | §11 P1 |
| `Coloring.valid` (`col.valid h`) | §5 P10b (`not_colorable_two_of_forall_not_is_bipartition`) | §5 P10b | §11 P1 |
| `[DecidablePred P]` | §5 P9 (the `DecidableRel` of §3, for a predicate) | §5 P9 | — |
| `Iff.trans` | §5 P10 (preamble) | §5 P10 | §6 P5 |
| `Iso.toRelIso`, `≃g`, `SimpleGraph.Iso.degree_eq` (supplied) | §6 P3 preamble | §6 P3 | — |
| `e.invFun`, `right_inv`, rewriting with `map_adj` | §6 P2 (the fields the student fills) | §6 P4 | §13 P2 |
| `dist` and its supplied lemmas; `Walk.adj_of_length_eq_one` (supplied) | §7, prose | §7 P1–P2, P5 | §7 P6 |
| `Walk.IsCycle` (the student never proves a walk a cycle: the library's `isCycle_triangle` does, §8 As built) | §8 P1 preamble | §8 P3 | §8 P5 |
| `Walk.mapLe`, `IsCycle.mapLe` (a walk carried into a larger graph) | §8 P5 preamble | §8 P5 | — |
| `noCycle_of_rank` (library module) | §8 P6 (prose, docstring) | §8 P6 | §8 P7 |
| `Fin.ext` (two vertices equal by value) | §8 P7 preamble | §8 P7 | §12 P1 |
| a one-field `structure` (`Digraph`), a filter on its relation | §8 P11–P12 (§1 `Graph`, §3 `neighborhood`) | §8 P12 | §8 P13 |

The second part (§9–§14), which uses the rows above freely:

| item | shown | practised | required |
|---|---|---|---|
| `IsHamiltonian`, `IsHamiltonianCycle`; `isCycle_def`, `isTrail_def` | §9 P1 | §9 P1, P2 | — |
| `Even` (decided for a number by `decide`) | §9 P4 | §9 P4 | §14 P10 |
| `IsEulerian`, `even_degree_iff` (supplied; `card_filter_odd_degree` not used, §9 As built) | §9 P4 preamble | §9 P4 | — |
| `Function.Injective` | §10 P1 | §10 P3 | §11 P1 |
| `ext` on finite sets (shown on `filter` first), `rintro` with `rfl` | §10 P2 | §10 P4, P7 | §10 P10 |
| `image`, `mem_image`, `refine` with `?_` | §10 P2 | §10 P4, P7 | §13 P2 |
| `card_image_of_injective` | §10 P3 | §10 P8 | §13 P3; §14 P7 |
| `Disjoint`, `disjoint_left` | §10 P5 | §10 P6 | §12 P4 |
| `card_union_of_disjoint`, `mem_union` | §10 P6 | §14 S1 | §12 P6 |
| pairs `V × V`, `.1`/`.2`, `Prod.mk.injEq`, `Prod.swap`, `Prod.swap_prod_mk`, `Prod.swap_injective` | §10 P7 | §10 P8, P10 | §14 P4 |
| the case split `obtain h \| h : P ∨ Q := by omega` (on `u = v ∨ u ≠ v`, decision 28) | §4 E2 (`top_exists_walk_length_le_one`) | §4 E3 (`star_connected`) | — |
| order case split: from `a ≠ b`, `obtain h \| h : a < b ∨ b < a := by omega` | §10 P9 | §10 P10 | §14 P3 |
| `Or.inl`, `Or.inr` as terms | §10 P9 | §10 P10 | §14 P3 |
| `Finset.Subset.antisymm` | §10, prose after P11 | §14 P9 | — |
| `Fintype.card_le_of_injective` (supplied) | §11 P2 | §11 P2 | — |
| `compl_adj` | §2 P1c (block) | §2 E1; §12 P4 | §12 P5 |
| `calc` | §14 S1 | §14 S4 | §14 P6 |
| `∑` over a `Finset` and over `Fin n`; `if … then 1 else 0`; `card_filter` | §14 S2 | §14 S4 | §14 P6 |
| double sums: `Fintype.sum_prod_type` | §14 S3 | §14 S4 | §14 P6 |
| `congr 1` and `ext` under a sum | §14 S4 | §14 S4 | §14 P6 |
| sums of a constant (`simp [h]`) | §14, prose (closes by `simp`: never a problem) | §14 P11 | — |
| `[Fintype V]`, `Fintype.card` | §8 `define_in_neighborhood` preamble; §11 `card_le_of_is_proper_coloring_top` preamble | — | the same problems |

Never used [P]: `classical` (§5's bipartition direction takes `[DecidablePred P]` instead),
`Set` and set-builder notation (predicates `V → Prop` instead), `Fintype` or `LinearOrder` as
hypotheses (except `[Fintype V]`, above), `lt_trichotomy`, `Sym2`, `match` on walks, `induction` (only inside the supplied
`reachable_closed`), `interval_cases`, `push_neg`.

Hazards left for the section builds [P]: §3 P7 named four counting lemmas at once, on mathematics
P6 gives (met by §3 P1b, decision 26); §5 P7 brings `if`, `by_cases` and `if_pos`/`if_neg` together (no new mathematics); §5 needs
no `Fin.ext_iff` (`omega` reads `Fin 2`), so §12 P1 is its first use; §10 P2 meets `image` and
finite-set `ext` together (its preamble works an `ext` on `filter` first).

## The sections

Each problem is **[def]** a definition, **[warm-up]** a step whose mathematics the student has,
there to practise a device, or **[ex]** an exercise, with its difficulty. "Explained" items are
prose: each closes with one tactic (compiled, `plans/probes/onetactic.py`, or scratch-compiled for
the revision's new statements), so posing it would break rule 16 [R]. Difficulties are estimates
for the reviews to test.

**Order and the goal** [R: guide §3, "Concepts"; polya-author rule 6]. No section is optional
(decision 21). The `@goal` concept's path is its prerequisites, read off the code, together with
every concept declared before it (the syllabus rule), and the recommendation follows the
declaration order wherever the edges leave a choice. So the `@goal` is the last concept of §14,
every concept of the subject is on its path, and the student is led through §1–§8 before §9–§14:
the order is the priority. A concept declared after the goal would be extra credit, never
recommended; there is none. While the sections are built in order, each section's build moves the
`@goal` to its own last concept (section.md step 7), so the goal reaches §14 with the last
build. No exercise of §1–§8 uses §9–§14 (the ledger, and the dependency notes of each entry).

**Decomposition and bridges** [P, decisions 18, 21]: where a proof is split into lemmas, the entry
says so, and "Proofs split into lemmas", after §14, lists each with its dependencies and assembly;
"Bridges between topics" lists the exercises that relate a new topic to earlier ones. **Status**:
§1–§6 are built and published (their **As built**); §7–§14 are planned. "Compiled" refers to `plans/probes/`;
"scratch-compiled" to the revision's checks of 2026-11-24 ("Evidence"); neither shows that a
problem's starting code, its context in Polya, or its place in the order has been validated,
which only the section's build and reviews do.

### §1. Graphs

Rosen 10.1, on the student's own structure [R: rule 17]. Outcome: the student says what a simple
graph is, builds one, and proves facts from its two axioms.

- **adjacency**
  - P1 [def, easy] `succAdj : ℕ → ℕ → Prop`, the adjacency of "the numbers differ by one". Preamble:
    a short worked explanation of a two-input proposition, on `≤` on ℕ, which the student already
    uses (not the adjacency). Spec: the variants and wrong definitions listed under "Evidence" →
    "Proposed" (`succAdj` is named there). The rejection tests include incorrect definitions
    through ℕ subtraction, which truncates; a correct definition through subtraction is accepted.
    Subtraction is not a prerequisite: the Assumed list is unchanged. Symmetry and irreflexivity
    are not in this problem.
- **graph** — the concept's introduction gives symmetry, looplessness, the adjacency relation and
  the simple graph, with the figure of a loop and a double edge (decision 23).
  - P1a [def, easy] `IsAdjacency R`: a relation is symmetric and loopless, as the concept's
    introduction defines it (with `<` and `=`, loops, multiple edges, *simple graph* and the
    figure); its preamble gives the Lean, a `Prop`-valued property and `{V : Type}` (decision 23). Spec: `IsAdjacency R ↔ (∀ u v, R u v → R v u) ∧ ∀ v,
    ¬ R v v` by `unfold` and `grind`, which passes either binder style and either order.
  - P2 [def, medium] `structure Graph (V : Type)`: the new Lean, `structure`, on the mathematics
    its own preamble gives first. Spec accepts `symm` with explicit or implicit
    binders (compiled: both binder styles pass).
  - P3 [def, easy] `succGraph : Graph ℕ`.
  - P4 [ex, easy] `Graph.ne_of_adj`: adjacent vertices are distinct.
- **finite graphs**
  - P5 [warm-up, easy] `path4 : Graph (Fin 4)`, P3's formula over `.val`.
  - P6 [ex, easy] the neighbors of `0` in `path4`: `path4.Adj 0 w ↔ w = 1`, by unfolding and
    `omega`, which compares elements of `Fin n` by their values. Compiled.
- **complete and empty graphs**: P7 [def, easy] `completeGraph V`, with `emptyGraph V` given and shown as
  the worked parallel (decision 15).
- **subgraphs**: P8 [def, easy] `G.IsSubgraph H`. That every graph is a subgraph of the complete graph is
  said in the `subgraph` concept's introduction (decisions 15, 23).
- **complement**: P9 [def, medium] `G.compl`; P10 [ex, medium] the complement of the complement
  has `G`'s adjacency (by `by_contra`; `by_cases` moves to §5 P3); P11 [ex, medium] complementing
  reverses the subgraph relation (decision 15). Compiled.

Application (decision 28, `@kind example`): E1 `succ_graph_no_triangle`, after P4: the successor graph has
no triangle (the term defined in its preamble).

13 problems (11 before decision 22, which added P1a, and 12 before decision 28; the other numbers are unchanged). Gate 3:
P2, P6, P10. §1's build also writes
`MyContent/GraphLemmas.lean`.

**As built** (2026-11-15; P1a 2026-11-26). `MyContent/GraphTheory/Graphs.lean`, 13 problems in 6
concepts: `adjacency` (`define_succ_adj`: `SuccAdj`); `graph` (`define_is_adjacency`:
`IsAdjacency`; `define_graph`: `structure Graph (V : Type)`
with `Adj : V → V → Prop`, `symm : ∀ {u v : V}, Adj u v → Adj v u`, `loopless : ∀ v : V, ¬ Adj v
v`; `define_succ_graph`: `succGraph`; `ne_of_adj`: `Graph.ne_of_adj`); `finite_graph`
(`define_path4`: `path4`, adjacency `SuccAdj i.val j.val`; `path4_adj_zero_iff`);
`complete_empty` (`define_complete_graph`: `completeGraph V`, with `emptyGraph V` a `@given` of the same block);
`subgraph` (`define_is_subgraph`: `Graph.IsSubgraph`, `u` and `v` implicit); `complement`, the `@goal` until §2
(`define_compl`: `Graph.compl`; `compl_compl_adj`: `Graph.compl_compl_adj`; `compl_is_subgraph_compl`:
`Graph.compl_isSubgraph_compl`). There is no `Graph.le_complete`. Departures: P1 defines `SuccAdj`, not
`succAdj` (decision 14). Since 2026-11-26 (decision 23) each concept's introduction gives the
mathematics, its definition, an example and its figure, and each problem's preamble gives the
Lean. `define_empty` and `le_complete` were cut and `compl_le_compl` added (decision 15); decision 16 renamed it.
`Fin.ext_iff` is not used in §1: `omega` compares `Fin n` elements by value, so §7 introduces the
lemma if a rewrite is needed there. `MyContent.GraphLemmas` holds `GraphTheory.reachable_closed`
and is in every section's imports from §1; it sets `linter.style.header false`, since Mathlib's
header linter asks for a Mathlib copyright notice.
Decision 28 (2026-11-28) adds `succ_graph_no_triangle` (`succGraph_no_triangle`, `@kind example`) after `ne_of_adj`, in `graph`; it now carries the paragraph on `simp only [d]` unfolding a graph built with `where`, and `path4_adj_zero_iff` keeps a one-line back-reference to it.

### §2. Simple Graphs in Mathlib

The handoff [R: rule 17]. Outcome: the student reads Mathlib's `SimpleGraph` as their `Graph`.

- **Mathlib's simple graphs**
  - P1 [def, medium] `Graph.toSimpleGraph`; Mathlib's `Std.Symm` and `Std.Irrefl` fields shown.
  - P2 [def, easy] `toGraph : SimpleGraph V → Graph V`, from the `Std` fields of P1 (decision 24).
  - Explained: `compl ↦ ᶜ`, `completeGraph ↦ ⊤`, `IsSubgraph ↦ ≤` (each by
    `rfl`); named in the introduction, the `rfl` shown in §3 (As built below).
  - P1b [ex, easy] every graph is a subgraph of the complete graph, in Mathlib's `≤`
    (`Graph.toSimpleGraph_le_completeGraph`, by `intro` and `G.ne_of_adj`): §1's subgraph and complete
    graph, applied (decision 25).
  - P1c [ex, easy] in Mathlib's complement of `path4`, 0 is adjacent exactly to 2 and 3
    (`path4_compl_adj_zero`, by `SimpleGraph.compl_adj` and §1 P6's `path4_adj_zero_iff`): §1's
    complement, applied (decision 25).
  - P3 [ex, medium] a graph is determined by its adjacency (`toSimpleGraph_injective`). Compiled.
  - P3b [ex, medium] `path4` is not Mathlib's `⊤` (`path4_ne_top`, by an equation of graphs
    rewritten and `SimpleGraph.top_adj`): §1's complete graph and P3's equality of graphs, applied
    (decision 25).

Application (decision 28, `@kind example`): E1 `succ_graph_compl_triangle`, last: in Mathlib's complement of
the translated successor graph, 0, 2 and 4 form a triangle.

7 problems (3 before decision 25, 6 before decision 28).

**As built** (2026-11-26). `MyContent/GraphTheory/SimpleGraphs.lean`, 7 problems in one concept,
`mathlib_graph` ("Simple Graphs in Mathlib"), which now carries the `@goal` (moved from §1's
`complement`): `define_to_simple_graph` (`Graph.toSimpleGraph`, fields `⟨fun _ _ h => G.symm h⟩` and
`⟨fun v h => G.loopless v h⟩`); `define_to_graph` (`toGraph`, root namespace of the subject, argument
`S`, fields `S.symm.symm _ _ h` and `S.loopless.irrefl v h`, decision 24); `to_simple_graph_injective` (`Graph.toSimpleGraph_injective`, implicit
`{G H}`); and the applications of decision 25, `to_simple_graph_le_complete`
(`Graph.toSimpleGraph_le_completeGraph`), `path4_compl_adj_zero`, `path4_ne_top`, in the order P1, P1b,
P1c, P2, P3, P3b, E1 (`succ_graph_compl_triangle`, decision 28). Departures: P3's reference is `cases G`, `cases H`, `cases h`, `rfl`, shown once on a
parallel case over `Fin 4`, so P3 brings one new device (`cases` on a structure and on an equation
between structures) where the entry had three (`cases`, `subst`, `congrArg`). The parallel case
is an equation `Fin.mk a ha = Fin.mk b hb`, so `cases` on an equation between two structures is
shown, and the step of taking the graphs apart first is the student's (`cases h` alone fails). The
correspondences `ᶜ`, `⊤`, `≤` are named in the concept's introduction (`⊥` is not: no section uses it) (decision 23); their
`rfl` is not shown anywhere: §2's applications practise `≤`, `ᶜ` and `⊤` through Mathlib's theorems
(decision 25), and no proof in §3 needs the `rfl` (§3 round 1, F9). The round trips are not shown: no
problem needs them, and `toGraph` is not in P3's context. The specs of P1 and P2 accept the adjacency in
either order. The concept's figure is `Graph V` and `SimpleGraph V` with the two translations.
Decision 28 (2026-11-28) adds `succ_graph_compl_triangle` (`succGraph_compl_triangle`, `@kind example`), last.

### §3. Neighborhoods and Degree

Rosen 10.2. Outcome: the student describes a vertex's neighbors as a finite set, relates it to
Mathlib's, and bounds a degree by an argument about neighborhoods, a bound the complete graph of
§1 attains (decisions 18, 21). On `G : SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`, which
the prose explains: `filter` keeps the vertices for which it can decide adjacency. Only the
finite-set tools that define and count neighbors are taught here; the rest of the counting
preparation is §10 and §14, beside the proofs that use it.

Explained, never posed: `#(neighborhood G v)` is Mathlib's `G.degree v` (P3 with
`card_neighborFinset_eq_degree`); and the **handshaking theorem**, `∑ v, G.degree v = 2 · (number
of edges)`, with the double count behind it: summing the degrees counts every edge once from each
of its two ends. The student proves it in §14, the last section; nothing before §14 uses it. The
explanation lives in the `degree` concept's introduction (`plans/CONCEPT_SIZES.md`, a Major
concept).

- **finite sets**
  - P1 [warm-up, easy] `evensBelow n := (range n).filter (fun k => k % 2 = 0)` (§3 P1 before
    decision 18). Its preamble shows `#` and `⊆` on a parallel set, the case for P1b and P4.
  - P1b [ex, easy] `#(evensBelow n) ≤ n` (`card_evensBelow_le`, decision 26): a subset by
    membership, then `card_le_card` and `card_range`, the pattern of P7 on numbers. `simp
    [evensBelow]`, `aesop` and `exact?` fail; `grind [evensBelow]` closes it (STYLE.md: not a
    rule-16 shortcut).
- **neighborhoods**
  - P2 [def, easy] `neighborhood G v := univ.filter (fun w => G.Adj v w)`: Finset's `filter` on a
    notion the student has (§1's adjacency concept names neighbors, and §1 P6 finds the neighbors
    of `0` in `path4`).
  - P3 [ex, easy] `neighborhood G v = G.neighborFinset v`, the handoff to Mathlib's neighborhood.
    Scratch-compiled; `simp [neighborhood]` does not close it.
  - P4 [ex, easy] a subgraph has fewer neighbors: `G ≤ H → neighborhood G v ⊆ neighborhood H v`
    (§1's subgraph relation, as Mathlib's `≤` since §2, practised in §2 P1b). Scratch-compiled;
    `simp [neighborhood]` and `aesop` fail.
  - P5 [ex, medium] two vertices with the same neighborhood are not adjacent (one would be its
    own neighbor). Scratch-compiled; `simp [neighborhood]`, `aesop` and `grind [neighborhood]`
    fail. In computing terms: two machines with identical lists of links are not linked to each
    other.
- **degree**
  - P6 [ex, medium] no vertex is its own neighbor: `neighborhood G v ⊆ univ.erase v`, by §1's
    `Graph.ne_of_adj` through `toGraph`, the first use of a §1 theorem on a `SimpleGraph`. Its
    preamble shows Mathlib's `h.symm` and `h.ne` for `h : G.Adj u v` (decision 24).
  - P7 [ex, medium] so a vertex has degree at most `n - 1`: `#(neighborhood G v) ≤ n - 1`, from
    P6 by `card_le_card` (met in P1b) and the count of `univ.erase v` (`card_erase_of_mem`,
    `card_fin`). Scratch-compiled; `simp [neighborhood]` fails.
  - P8 [ex, medium] the bound is attained in the complete graph: `#(neighborhood ⊤ v) = n - 1`,
    P7 for one inequality and the reverse inclusion `univ.erase v ⊆ neighborhood ⊤ v` for the
    other. It returns to §1's `completeGraph`, which §2 names Mathlib's `⊤` (with
    `SimpleGraph.top_adj`, §2 P3b). Scratch-compiled; `simp [neighborhood]` fails.

Applications (decision 28, `@kind example`), after P8: `star n` (hub 0 joined to every other vertex of
`Fin (n + 2)`, Rosen 10.2 Example 16's star topology, K_{1,n+1}) and its `DecidableRel` instance are
`@given`s of E1 `star_leaf_neighbor` (a leaf's only neighbor is the hub); E2
`card_neighborhood_star_hub` (the hub, a vertex `u` with `u.val = 0`, has degree n + 1).

11 problems (9 before decision 28). Not posed [R: rule 16]: a vertex has degree 0 exactly when it has no neighbor (closes
by `simp [neighborhood]`, and by `simp` with Mathlib's `degree_eq_zero_iff_notMem_support`);
degree grows with the subgraph relation (Mathlib's `degree_le_of_le`, a one-token wrapper);
Mathlib's `degree` of `⊤` (closes by `simp`; P8 asks it of the student's `neighborhood`). The
hazard of P7 naming four counting lemmas at once is met by P1b (decision 26).

**As built** (2026-11-27). `MyContent/GraphTheory/Degree.lean`, 11 problems in three concepts,
with `open Finset` at file level (a student's `range`, `univ`, `#` pass `check.py` unprefixed):
`finite_set` (`define_evens_below`: `evensBelow`; `card_evens_below_le`: `card_evensBelow_le`),
`neighborhood` (`define_neighborhood`: `neighborhood`, on `G : SimpleGraph (Fin n)` with
`[DecidableRel G.Adj]`; `neighborhood_eq_neighbor_finset`: `neighborhood_eq_neighborFinset`;
`neighborhood_subset_of_le`; `not_adj_of_neighborhood_eq`), and `degree`, which carries the
`@goal` (moved from §2): `neighborhood_subset_erase`, `card_neighborhood_le`,
`card_neighborhood_top`. Under decision 23 each introduction gives the mathematics and a figure
(the evens circled among 0–9; a vertex `v` with neighbors `a`, `b`, `c` and a vertex `d` that is
not one; `path4` with its degrees), and the `degree` introduction gives Rosen's definition (the
edges at a vertex), its equality with the neighborhood's size in a simple graph, and the
handshaking theorem with its double count. Departures: P1's preamble shows `#`, `filter` and a
subset by membership on a parallel set, `atLeastThreeBelow n`, not on `evensBelow` (the answer); P1's
description takes the set from `range n`, so an `image` form, which no spec `grind` proves
accepts, is outside it (decision 26); P1b introduces `#check`, `card_le_card`, `card_range` and
the `#(s)` warning, so P7 shows only its two new lemmas (`card_fin` for `card_univ` and `Fintype.card_fin`, round 1); P3's preamble says that Lean displays
`univ.filter p` as `{w | p w}`, the form of `SimpleGraph.neighborFinset_eq_filter`; P6's
reference uses `(toGraph G).ne_of_adj`, so `toGraph` is in its context, and its preamble names
Mathlib's `h.symm`, `h.ne` as well (decision 24). Mathlib's `G.degree v` is named in P7, as
`#(neighborhood G v)`; the theorem `card_neighborFinset_eq_degree` waits for §14. The spec of P1
accepts `2 ∣ k`, `Even k` and `k % 2 ≠ 1`; that of P2 the adjacency in either order, Mathlib's
`G.neighborFinset v`, and a filter of `univ.erase v`.
Decision 28 (2026-11-28) adds, last, in `degree`: `star_leaf_neighbor` (a block whose `@given`s are `star n`, adjacency `(i.val = 0 ∨ j.val = 0) ∧ i.val ≠ j.val` on `Fin (n + 2)`, and its `DecidableRel` instance; `mem_neighborhood_star_leaf`) and `card_neighborhood_star_hub` (the hub as `u` with `hu : u.val = 0`), both `@kind example`. The `@goal` moved on to §4.

### §4. Connectivity

Rosen 10.4, moved ahead of bipartite graphs, isomorphism and the counting (decision 18). Outcome:
the student builds and combines walks, relates reachability to neighborhoods, proves a graph
connected, and proves vertices unreachable by an invariant.

Explained, the vocabulary of walks, as Mathlib defines it and as Rosen 10.4 (Definition 1 and
the remark after it) names it, since the two disagree on the word *path*:

| this course (Mathlib) | means | Rosen 10.4 |
|---|---|---|
| walk, `G.Walk u v` | a sequence of steps along edges; vertices and edges may repeat | path |
| closed walk | a walk that ends where it began | circuit (when its length is positive) |
| trail, `IsTrail` | a walk repeating no edge | simple path |
| circuit, `IsCircuit` | a closed trail with at least one edge | simple circuit |
| path, `IsPath` | a walk repeating no vertex | no name in Definition 1 (the remark says other books call it a path) |
| cycle, `IsCycle` | a circuit repeating no vertex but its ends | no name in Definition 1 |

So Rosen's "path" is the course's walk, and Rosen's "simple path" is a trail, not a path. These
predicates are vocabulary here; §9 poses the problems that use them. No problem is posed on the
vocabulary itself [P]: whether a named walk of `P4` is a trail or a path is a check over a finite
list, to be tested with `decide` at the build before any is posed.

- **walks** (`P4 := path4.toSimpleGraph` and its `DecidableRel` instance are given in P1's block,
  and `decide` on a named adjacency is shown there)
  - P1 [ex, easy] `P4.Reachable 0 3`, by building the walk. Compiled.
  - P2 [warm-up, easy] `P4.Reachable 3 0`, by reversing it. Compiled.
  - P3 [warm-up, easy] joining walks adds lengths: from `p : G.Walk u v` and `q : G.Walk v w`, a
    walk from `u` to `w` of length `p.length + q.length`. Compiled. Practice for §7 P1.
  - P4 [warm-up, medium] every walk out of `0` in `P4` with a step goes to `1` first:
    `w.getVert 1 = 1`. Compiled. The parallel of P5 and of §7 P4–P5.
  - P5 [ex, medium] a vertex with no neighbor reaches no other vertex: from
    `∀ w, ¬ G.Adj v w` and `v ≠ u`, `¬ G.Reachable v u`. A walk from `v` to `u` has a first step
    (by the supplied `Walk.eq_of_length_eq_zero`), and that step is an edge at `v` (P4's method).
    It ties §3's neighborhoods to reachability: in a network, a machine with no links reaches
    nobody. Scratch-compiled; `aesop` and `simp_all` fail.
- **connected graphs**
  - P6 [ex, medium] `P4` is connected (`fin_cases`; `Reachable.refl`, `.symm`, `.trans`
    explained here). Compiled.
  - P7 [ex, medium] `twoEdges` (edges `0 – 1`, `2 – 3`, given) is not connected, by
    `reachable_closed` with "`v < 2`". Compiled.
- **components**: P8 [ex, easy] `0` and `1` lie in the same component of `twoEdges`; P9 [ex,
  medium] `0` and `2` lie in different ones. Compiled.

Applications (decision 28, `@kind example`), after P7: E1 `empty_graph_fin_two_not_connected` (the translation of
§1's `emptyGraph (Fin 2)`, by P5); E2 `top_exists_walk_length_le_one` (in Mathlib's `⊤` on `Fin n`
every two vertices are joined by a walk of length at most 1; it introduces the split
`obtain h | h : P ∨ Q := by omega`); E3 `star_connected` (§3's star, through the hub).

13 problems (10 as first built; 9 in this entry before the build; decision 28 adds 3). Gate 3: P1, P6, P7.

**As built** (2026-11-27). `MyContent/GraphTheory/Connectivity.lean`, 13 problems in three
concepts. `walk` ("Walks"): `p4_reachable_zero_three` (a block: `P4 := path4.toSimpleGraph` and
its `DecidableRel` instance, `fun _ _ => inferInstanceAs (Decidable (_ ∨ _))`, are `@given`s;
`P4.reachable_zero_three`), `p4_reachable_three_zero` (`P4.reachable_three_zero`),
`exists_closed_walk_length_two_mul`, `p4_get_vert_one` (`P4.getVert_one`),
`not_reachable_of_forall_not_adj` (`G` explicit, `{u v}` implicit), and `p4_reachable_zero`
(`P4.reachable_zero`, P5b); `connected` ("Connected Graphs"): `p4_connected` (`P4.connected`),
`two_edges_not_connected` (a block: `twoEdges`, adjacency `i.val + j.val = 1 ∨ i.val + j.val = 5`,
is a `@given`; `twoEdges_not_connected`); `component` ("Components"), which carries the `@goal`
(moved from §3's `degree`): `two_edges_component_zero_eq_one` (a block, whose `@given` is `twoEdges`'s
`DecidableRel` instance: P8 is the first problem whose reference uses it, round 1),
`two_edges_component_zero_ne_two`. Each title states its fact (round 1). The vocabulary table (trail, circuit, path, cycle, with
Rosen's names) is in the `walk` introduction; the method of a property every edge carries over is
in the `connected` introduction, and `reachable_closed`'s statement in P7's preamble. Departures:
P3 asks for a closed walk of twice a walk's length (`p.append p.reverse`, with `length_append` and
`length_reverse`), not for the join of two walks, which named its own witness; P4 applies §1's
`path4_adj_zero_iff` (Lean sees through `P4`), so `revert`, `generalize` and `decide` over a vertex
wait for §7; P6 was split, since it brought connectedness and `fin_cases` together (rule 14): P5b
(`P4.reachable_zero`, every vertex reachable from 0, by `fin_cases` and `Reachable.refl`) is a
warm-up in `walk`, and P6 is `⟨h⟩` from `h : P4.Preconnected`, by `.symm` and `.trans` through 0;
P7's prose does not give the property (`v.val < 2`), which is the proof's idea (rule 15); P9 opens
with `intro h` and rewrites `at h`, so `Ne` is not needed. Gate 3: `p4_reachable_zero_three`,
`p4_connected`, `two_edges_not_connected`.
Decision 28 (2026-11-28) adds, in `connected` after `two_edges_not_connected`: `empty_graph_fin_two_not_connected` (`emptyGraph_fin_two_not_connected`), `top_exists_walk_length_le_one` (on `Fin n`; it introduces `obtain h | h : P ∨ Q := by omega`), `star_connected` (the hub named by `obtain ⟨u, hu⟩ : ∃ u : Fin (n + 2), u.val = 0`), all `@kind example`.

### §5. Bipartite Graphs and Two-Colorings

Rosen 10.2 (bipartite graphs) and 10.8 (two-colorings), decision 18. Outcome: the student builds
a bipartition, follows a bipartition along walks of two steps, proves that bipartitions and proper
two-colorings carry the same information, and proves that the five-cycle has neither. No general
fact about cycles is a prerequisite: the family is defined (P2) and used on its even members and
on `cycle 2`.

- **bipartite graphs**
  - P1 [def, easy] `IsBipartition G P`: every edge has one end where `P` holds and one where it
    fails (§7 P4 before decision 18).
  - P2 [def, medium] `cycle n : SimpleGraph (Fin (n + 3))`, the path `0 … n+2` and the edge back
    to `0`; the description says which form is expected, and the spec accepts the encodings
    `omega` relates to it (proposed) (§7 P1 before).
  - P3 [ex, medium] parity is a bipartition of the even cycle `cycle (2m + 1)`, on `2m + 4`
    vertices (§7 P6 before). Compiled.
  - P4 [ex, medium] two steps return to the same side: from `G.Adj u m` and `G.Adj m v`,
    `P u ↔ P v`. It reads a bipartition along the walks of §4, and is the step P10 repeats around
    an odd cycle. Scratch-compiled; `aesop` and `simp_all [IsBipartition]` fail. New, decision 21.
- **two-colorings**
  - P5 [def, easy] `IsProperColoring G k c` for `c : V → Fin k` (§12 P1 before).
  - P6 [def, easy] `toColoring`, the handoff to Mathlib's `G.Coloring (Fin k)` (§12 P2 before).
  - P7 [warm-up, medium] the parity coloring `fun v => if v.val % 2 = 0 then 0 else 1` of
    `cycle (2m + 1)` is proper. The mathematics is P3's; the new Lean is `if … then … else`,
    `by_cases` and `if_pos`/`if_neg`, shown on a parallel case in the preamble. Replaces §12 P3 before (even cycles `Colorable 2` through Mathlib).
    Scratch-compiled; `decide` and `simp [IsProperColoring, cycle]; omega` fail.
  - P8 [ex, medium] a proper two-coloring gives a bipartition:
    `IsProperColoring G 2 c → IsBipartition G (fun v => c v = 0)`, by `omega`, which reads
    `Fin 2` directly (as built; the entry had `Fin.ext_iff` and `isLt`). Scratch-compiled; it also closes by
    `grind [IsProperColoring, IsBipartition]`, which STYLE.md accepts (`grind` given the
    problem's own definitions).
  - P9 [ex, medium] a bipartition whose sides are decidable (`[DecidablePred P]`) gives the proper
    two-coloring `fun v => if P v then 0 else 1`. Scratch-compiled, no `classical`. Explained
    after it: Mathlib's `G.Colorable 2` follows by `toColoring` (one term: prose [R: STYLE.md,
    rule 16]), and from Mathlib's `Colorable 2` a bipartition is P8 applied to its coloring.
- **odd cycles**: P10 [ex, medium] the five-cycle `cycle 2` is not bipartite: P4 twice carries a
  side from `0` to `2` to `4`, and the edge from `4` back to `0` crosses, so `P 0 ↔ ¬ P 0`
  (`Iff.trans`, shown in the preamble). Scratch-compiled; `simp [IsBipartition, cycle]` fails.
  Explained after it: by P8, the five-cycle has no proper two-coloring either. Replaces §12 P6
  before (the coloring stated directly, compiled), which reached the same conclusion by a case
  check over the colors instead of the reason.

10 problems. Gate 3: P2, P3, P10 (the first section to use the cycle encoding). In §12: the
complete bipartite graphs and the fact that every vertex of a cycle has two neighbors; neither is
needed here. Hazards: P7 brings three pieces of Lean together, though no new mathematics; P8
closes by `omega` on `Fin 2` (round 1), so §5 needs no `Fin.ext_iff`.

**As built** (2026-11-28). `MyContent/GraphTheory/Bipartition.lean` (the name avoids Mathlib's
`…SimpleGraph.Bipartite`, which this subject never imports), 14 problems in three concepts.
`bipartite` ("Bipartite Graphs", the hexagon with its sides filled and open): `define_is_bipartition`
(`IsBipartition G P := ∀ u v, G.Adj u v → (P u ↔ ¬ P v)`; spec by `unfold` and `grind`, accepting
`¬ (P u ↔ P v)`, `(P u ∧ ¬ P v) ∨ (¬ P u ∧ P v)` and implicit binders, rejecting `P u → ¬ P v`),
`define_cycle` (`cycle n : SimpleGraph (Fin (n + 3))`, adjacency
`i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 2) ∨ (j.val = 0 ∧ i.val = n + 2)`;
spec `grind [cycle, SuccAdj]`, accepting the disjuncts in any order and a form through `SuccAdj`,
rejecting the path without its closing edge), `cycle_two_mul_add_one_is_bipartition` (`cycle_two_mul_add_one_isBipartition`; named `cycle_is_bipartition` until the vibe-proving review, BP3: the old name claimed every cycle graph),
E2 `star_is_bipartition` (`@kind example`), `is_bipartition_iff_of_adj_of_adj`
(`IsBipartition.iff_of_adj_of_adj`, P4, by `rw` and `not_not`); `two_coloring` ("Two-Colorings",
`path4` colored 0, 1, 0, 1): `define_is_proper_coloring` (`IsProperColoring`, spec as P1's),
`cycle_two_mul_add_one_is_proper_coloring` (P7, renamed with P3), `is_bipartition_of_is_proper_coloring` (P8, three lines, closed
by `omega`), `is_proper_coloring_of_is_bipartition` (P9, `[DecidablePred P]`),
`define_to_coloring` (P6, moved to just before its first use, round 1; `toColoring c h :=
SimpleGraph.Coloring.mk c (fun hadj => h _ _ hadj)`, spec `rfl` on a vertex), E3 `p4_colorable_two`
(`P4.colorable_two`, Mathlib's `Colorable 2` through `toColoring` and P9, `@kind example`);
`odd_cycle` ("Odd Cycles", the five-cycle), which carries the `@goal` (moved from §4's
`component`): `cycle_two_not_bipartite` (`cycle_two_not_isBipartition` since the 2026-12-03 vibe review; a block whose `@given` is `cycle 2`'s `DecidableRel`
instance), P10b `not_colorable_two_of_forall_not_is_bipartition` (a graph with no bipartition is
not `Colorable 2`, through `col.valid` and P8; added 2026-11-29 at the author's request so that every
student proves the bipartition argument: on a concrete graph counting colors with `omega` proves
the same, since a proper two-coloring and a bipartition carry the same information, while for an
abstract `G` known only to have no bipartition there is nothing to count), E1
`top_three_not_colorable_two` (Mathlib's `⊤` on `Fin 3` is not `Colorable 2`, through P10b and
P4; `@kind example`; counting colors still proves it, and is accepted; round 1 replaced
`top_three_not_bipartite`, which repeated P10's shape). The graphs are "cycle graphs" throughout, since §4 made a cycle a walk (round 1). The vibe-proving review (2026-11-29, `.lake/polya/reviews/graphtheory/vibe5/SCORES.md`, 139/139 after two rounds) renamed P3 and P7 (their names claimed every cycle graph), made the titles "Even Cycle Graphs …" and "The Cycle Graph on Five Vertices Is Not Bipartite", and E3's "The Path Is Two-Colorable in Mathlib"; P2 says `cycle 0` is the triangle. Departures:
P7 and P9 rewrite the `if` with `simp only [if_pos h, if_neg h']`, since `rw` does not see inside
`(fun v => …) u`, which P7's preamble says, and close with `omega`; P8 states `hne : ¬ c u = c v`
so that `Ne` is not needed; the descriptions of P1 and P5 name the expected form (`↔`, explicit
`u v`), which later problems rely on (round 1); P4 introduces `not_not`; three applications added (decision 28), none drawing a new graph
(the star, `P4` and the triangle are drawn in §1–§3).

### §6. Isomorphism

Rosen 10.3 (decisions 18, 21). Outcome: the student relabels a graph, and proves graphs different
by two invariants, degree and bipartiteness, the second where every degree agrees.

- **isomorphism**: P1 [def, medium] `structure Iso G H` (spec: both orientations of the `↔`, both
  binder styles; proposed). P2 [ex, medium] with `P4'` given (the path drawn `1 – 3 – 0 – 2`), an
  isomorphism `P4 ≅ P4'`: the student finds the relabeling, `decide` checks its fields. Compiled.
- **invariants**
  - P3 [ex, medium] with the star `K_{1,3}` given, it is not isomorphic to `P4`: its center has
    degree 3, an isomorphism would carry it to a vertex of degree 3, and every vertex of `P4` has
    degree at most 2.
    - **Given in P3's block**: `Iso.toRelIso`, the handoff from the student's `Iso` to Mathlib's
      `G ≃g H`. Its fields are each one term, so it is given, not posed [R: STYLE.md, rule 16];
      the preamble explains it.
    - **Supplied and explained**: Mathlib's `SimpleGraph.Iso.degree_eq`, "an isomorphism carries
      each vertex to one of the same degree", applied through the handoff. Degrees of named
      vertices by `decide`, shown in the preamble. The student proves the invariant for their own
      `Iso` in §13.
    - Scratch-compiled through the handoff (compiled before with the student's own invariant).
  - P4 [ex, medium] a bipartition travels across an isomorphism: from `e : Iso G H` and a
    bipartition `P` of `G`, `fun w => P (e.invFun w)` is one of `H`, by `map_adj` and
    `right_inv`. It returns to §5. Scratch-compiled; `aesop` fails. New, decision 21.
  - P5 [ex, medium] agreeing degrees do not make graphs isomorphic: with `twoTriangles` given (two
    disjoint triangles on `Fin 6`), it is not isomorphic to the hexagon `cycle 3`, though both
    have six vertices, six edges and every degree 2. The hexagon is bipartite (§5 P3), P4 would
    carry its bipartition across, and a triangle, like §5 P10's cycle graph on five vertices, has none (§5 P4).
    Scratch-compiled. New, decision 21; it makes an exercise of what decision 18 left to prose.

5 problems (§8 P1, P2 and P5 before, and two new; §8 P3–P4 there are now §13).

**As built** (2026-11-29). `MyContent/GraphTheory/Isomorphism.lean`, 5 problems in two concepts.
`isomorphism` ("Isomorphism", `P4` above `otherPath` drawn with its vertices in order):
`define_iso` (`structure Iso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)` with `toFun`,
`invFun`, `left_inv : ∀ v, invFun (toFun v) = v`, `right_inv : ∀ w, toFun (invFun w) = w`,
`map_adj : ∀ u v, G.Adj u v ↔ H.Adj (toFun u) (toFun v)`, all explicit; specs: the inverse laws
by `grind` (vibe-proving review: `apply` rejected the laws written `v = invFun (toFun v)`), `map_adj` by
`simp [e.map_adj]`, the two functions' types, and `Nonempty (Iso ⊤ ⊤)` on `Bool` by `grind`,
accepting implicit binders, the `↔` either way, the laws either way, `Function.LeftInverse`, reordered fields;
rejecting `→` for `↔` and a missing inverse), E1 `define_iso_p4` (`isoP4 : Iso P4 otherPath`,
`@spec none`: any term of the type is right; `otherPath` given, adjacency
`i.val + 2 = j.val ∨ j.val + 2 = i.val ∨ i.val + j.val = 1`, the path 2–0–1–3, with its instance;
the functions by `if … then … else`, the fields by `decide`). `invariant` ("Invariants", the
`@goal`, moved from §5's `odd_cycle`; `star 2` beside `P4`, without degrees, which would preview E2): E2
`star_two_not_iso_p4` (the plan's `K_{1,3}` is §3's `star 2`; `Iso.toRelIso` given in its block;
`e.toRelIso.degree_eq 0` and `decide` on degrees), `iso_is_bipartition` (`IsBipartition.of_iso`, cited `hP.of_iso e`; `Iso.isBipartition` until the 2026-12-03 vibe review;
P4: by `apply`, `rw [e.map_adj, e.right_inv, e.right_inv]`; also `grind` given the definitions,
accepted), E3 `cycle_three_not_iso_two_triangles` (`twoTriangles` given, adjacency
`i.val ≠ j.val ∧ (i.val < 3 ↔ j.val < 3)`, drawn in the preamble; the hexagon's parity bipartition
from §5's `cycle_two_mul_add_one_isBipartition 1`, carried across, and the triangle 0, 1, 2 by
§5's two-step lemma; a student's route pulls the triangle back into `cycle 3` by `map_adj`, "has a
triangle" being an invariant too, and is accepted (the author, 2026-11-29: "Accept both solutions
for problem 63"): no wording forces one route on concrete graphs, as in §5's triangle problem; `@difficulty hard`, not the entry's medium: three earlier results combined with no route named). Departures: the given path is `otherPath`, not `P4'`, since the grader
cannot match a given whose name ends in a prime (STYLE.md); "not isomorphic" is stated as
`(e : Iso G H) : False`. Graded alternatives and controls: `.lake/polya/reviews/graphtheory/iso6-alts/`; the spec's,
`.lake/polya/reviews/graphtheory/vibe6/alts/` (eight correct encodings PASS, four wrong FAIL).

### §7. Distance

Rosen 10.6, unweighted (decision 5); the last section of the course's first part until decision 29
put §8 Trees after it. Outcome: the
student proves a distance exactly, with a route for the upper bound and an argument against every
shorter walk for the lower.

Explained: `G.dist u v` is the least length of a walk from `u` to `v`, and **0 when there is
none**, so in `twoEdges`, `dist 0 2 = 0` although `0 ≠ 2` (§11 P1 before, now worked in the
prose: a convention, not an idea); `dist u v = 0` means `u = v` only for reachable pairs, the
triangle inequality needs the vertices reachable from one another, and `dist_comm` holds always.
Supplied: `dist_le`, `Reachable.exists_walk_length_eq_dist`, `dist_eq_zero_of_not_reachable`,
`dist_eq_one_iff_adj`, and the walk facts `Walk.eq_of_length_eq_zero` (a walk of length 0 starts
where it ends; met in §4 P5) and `Walk.adj_of_length_eq_one` (a walk of length 1 is an edge).
Mathlib has both of the last two in the environment, so neither is posed [R: rule 16].

- **distance**: P1 [ex, medium] in a connected graph, `dist u w ≤ dist u v + dist v w`, by joining
  shortest walks (§4 P3). P2 [ex, medium] without connectedness it fails, in `twoEdges`. Compiled.
- **shortest walks**
  - P3 [ex, easy] a route: `∃ w : P4.Walk 0 3, w.length = 3`. Scratch-compiled; `decide` and
    `simp` fail. The upper bound.
  - P4 [ex, medium] a walk of length 2 passes through a common neighbor of its ends:
    `w.length = 2 → ∃ m, G.Adj u m ∧ G.Adj m v`, for any graph, by `getVert` (§4 P4's method).
    Scratch-compiled; `simp_all` and `aesop` fail.
  - P5 [ex, medium] no walk from `0` to `3` in `P4` is shorter than 3: `3 ≤ w.length`, by the
    lengths 0, 1, 2 in turn (the two supplied walk facts, then P4 and `decide` over the middle
    vertex). Scratch-compiled; `simp` fails. The lower bound.
  - P6 [ex, medium] `P4.dist 0 3 = 3`, from P3 by `dist_le` and from P5 through a walk of length
    `dist`. Scratch-compiled; `decide` and `simp` fail.

6 problems (§11 before had 4; its P4 is split in four, its P1 is prose). See "Proofs split into
lemmas".

**As built** (2026-11-29). `MyContent/GraphTheory/Distance.lean`, 6 problems in two concepts.
`distance` ("Distance", the cycle graph on six vertices labeled with the distances from 0; the
convention of 0 for unreachable pairs, and breadth-first search, in prose): P1
`dist_le_dist_add_one_of_adj` (`G.Reachable u v → G.Adj v w → G.dist u w ≤ G.dist u v + 1`, by a
shortest walk, `append` and `dist_le`), P2 `two_edges_dist_not_triangle` (`twoEdges.dist 0 2 +
twoEdges.dist 2 1 < twoEdges.dist 0 1`, through §4's `twoEdges_component_zero_ne_two`);
`shortest_walks` ("Shortest Walks", the same cycle graph with a walk of three steps; the `@goal`,
moved from §6's `invariant`): E P3 `p4_dist_zero_three_le` (`P4.dist_zero_three_le`, the upper
bound `P4.dist 0 3 ≤ 3` by `dist_le` on a walk written with its type; it was a walk of length 3,
`p4_exists_walk_length_three`, until round 1, which never used distance),
P4 `exists_adj_adj_of_length_eq_two`, E P5 `p4_three_le_length` (`P4.three_le_length`, by cases on
the length and `decide` over every middle vertex), E P6 `p4_dist_zero_three` (`P4.dist_zero_three`).
Departures: P1 and P2 replace the entry's triangle inequality and its failure, since Mathlib proves
the triangle inequality outright (`Connected.dist_triangle`, and `Reachable.dist_triangle_left`
for reachable pairs), so `exact?` would close it [R: rule 16]; the prose states it, and P2 shows the
convention of 0 breaking it. Supplied in prose: `dist_le`, `Reachable.exists_walk_length_eq_dist`,
`dist_eq_zero_of_not_reachable`, `dist_eq_one_iff_adj`, `Walk.adj_of_length_eq_one`,
`Walk.getVert_length`. Graded alternatives and controls: `.lake/polya/reviews/graphtheory/dist7-alts/`
(every control fails); the restated P3's alternatives, `dist7-alts/p4_dist_zero_three_le__a_*`, and P6's
controls re-run on the current context, `Distance-72ce068e3ee5/scratch/editor/r04_*` (every one fails).

### §8. Trees

Rosen 11.1 (trees, rooted trees) and 11.4 (spanning trees), with directed graphs (Rosen 10.1) as
a brief closing topic (decision 29); the last section of the course's first part, since every
computer science curriculum puts trees in its core (CS2013 *Graphs and Trees*, Core-Tier1; CS2023
MSF-Discrete, outcome 7a). Outcome: the student defines trees and spanning trees, shows that a
graph with a triangle is no tree and that a subgraph of an acyclic graph is acyclic, proves that
the path graph and the star are trees by giving each vertex at most one parent, and orients a
rooted tree into a directed graph.

**Why the student's own definitions.** Mathlib's `IsAcyclic` and `IsTree` live in
`Mathlib.Combinatorics.SimpleGraph.Acyclic`, which imports `Bipartite` and `DegreeSum`, Mathlib's
handshaking theorem, so the fence never loads it ("The environment"); the student proves that
theorem in §14 (decision 7, kept by decision 29). So there is no handoff: the student defines
`IsAcyclic` (no walk is a cycle, Mathlib's own form) and `IsTree` (connected and acyclic, Rosen's
Definition 1 of 11.1), on Mathlib's walks and `IsCycle`, which the fence has (§4). A concrete
graph's acyclicity needs an argument about every walk, which no exercise can give by cases; the
library module supplies one criterion, `noCycle_of_rank`, a computer scientist's parent pointers:
if every edge changes a rank `f : V → ℕ` by one and no vertex has two neighbors of smaller rank,
no walk is a cycle. Its proof (16 lines: the cycle's vertex of greatest rank would have two
lower neighbors, its predecessor and its successor) is the author's, in `MyContent.GraphLemmas`,
named in the problem that first uses it [R: STYLE.md, library theorems].

**Explained, not posed** (each needs induction or edge counting beyond this section, decision 10):
a tree on n vertices has n − 1 edges (11.1, Theorem 2); between two vertices of a tree there is
exactly one path (11.1, Theorem 1); every connected graph has a spanning tree, which breadth-first
and depth-first search build (11.4, Theorem 1; the searches as algorithms stay out, decision 13);
the level of a vertex of a rooted tree is its distance from the root (§7).

- **trees**
  - P1 [def, easy] `IsAcyclic G := ∀ v (c : G.Walk v v), ¬ c.IsCycle`.
  - P2 [def, easy] `IsTree G := G.Connected ∧ IsAcyclic G`.
  - P3 [ex, medium] a triangle rules out acyclicity: `G.Adj a b → G.Adj b c → G.Adj c a →
    ¬ IsAcyclic G`, by the walk `a → b → c → a`, `cons_isCycle_iff` and `cons_isPath_iff`
    (shown in the preamble). Compiled.
  - P4 [ex, easy] (`@kind example`) the triangle, Mathlib's `⊤` on `Fin 3`, is not a tree, by P3
    and `decide`. Compiled.
  - P5 [ex, medium] a subgraph of an acyclic graph is acyclic: `G ≤ H → IsAcyclic H →
    IsAcyclic G`, by `Walk.mapLe` and `IsCycle.mapLe` (shown in the preamble). Compiled.
  - P6 [ex, medium] (`@kind example`) `P4` is a tree: §4's `P4.connected` and
    `noCycle_of_rank` with the rank `v.val`, each condition by `omega`. Compiled.
  - P7 [ex, medium] (`@kind example`) every `star n` is a tree: §4's `star_connected` and the
    rank 0 at the hub, 1 at the leaves, by `by_cases` and `if_pos`/`if_neg` (§5 P7); two leaves
    below no common vertex, by `Fin.ext` (new, said in the preamble). Compiled (through
    `split_ifs`, which the student has not met; the build writes it with `by_cases`).
- **spanning trees**
  - P8 [def, easy] `IsSpanningTree T G := T ≤ G ∧ IsTree T` (Rosen 11.4, Definition 1).
  - P9 [ex, easy] (`@kind example`) `P4` is a spanning tree of `⊤` on `Fin 4`: a network of four
    machines stays connected through three of its six links. Compiled.
- **rooted trees**: P10 [ex, medium] (`@kind example`) rooted at its hub, every leaf of `star n`
  is at level 1: `(star n).dist 0 v = 1` for `v.val ≠ 0`, by §7's `dist_eq_one_iff_adj`.
  Proposed (§7 is not built).
- **directed graphs**, the brief topic (decision 29)
  - P11 [def, easy] `structure Digraph (V : Type)` with one field `Adj : V → V → Prop`: §1's
    `Graph` without its two axioms, so an arrow from `u` to `v` need not come back, and a vertex
    may have a loop (Rosen 10.1). Mathlib's `Digraph` is not in the fence (checked);
    the student's is §1's pattern. Weak (one field); the review may fold it into P12's block as a
    `@given` [R: rule 16].
  - P12 [def, easy] `inNeighborhood D v := univ.filter (fun u => D.Adj u v)`, the parallel of §3's
    `neighborhood`; its size is the *in-degree* (Rosen 10.2), and `outNeighborhood`
    is said in prose. Compiled.
  - P13 [ex, medium] (`@kind example`) the directed path `dpath n : Digraph (Fin (n + 1))`, given,
    with `i → i + 1`, the rooted path graph with each edge pointing away from the root (a linked
    list, each node's parent pointer reversed): `u ∈ inNeighborhood (dpath n) v ↔ u.val + 1 =
    v.val`, so every vertex but the root has in-degree 1. Compiled.

13 problems, new (decision 29). Gate 3: P6, P7, P13 (the first section to use rank functions and
the student's `Digraph`). Probe: `plans/probes/Trees.lean`, which compiles every statement and
reference above except P10, and the library criterion's proof.

**As built** (2026-11-29). `MyContent/GraphTheory/Trees.lean`, 12 problems in four concepts; the
library module `MyContent.GraphLemmas` gains `noCycle_of_rank` and `isCycle_triangle`. `tree`
("Trees", a tree on six vertices): `define_is_acyclic` (`IsAcyclic G := ∀ v (c : G.Walk v v),
¬ c.IsCycle`; spec by `unfold` and `grind`, accepting `¬ ∃`, `→ False`, implicit `v`; rejecting
`IsPath` and `∃`), `define_is_tree` (`IsTree G := G.Connected ∧ IsAcyclic G`, either order),
`not_is_acyclic_of_triangle` (`not_isAcyclic_of_triangle`, through the library's
`isCycle_triangle`), E `top_three_not_is_tree`, `is_acyclic_of_le` (`IsAcyclic.of_le`, by
`Walk.mapLe` and `IsCycle.mapLe`), E `p4_is_tree` (`P4.isTree`, the rank `v.val`), E `star_is_tree`
(`star_isTree`, the rank `min v.val 1`, so no `if`; `omega` closes `a = b` in `Fin`); `spanning_tree`
("Spanning Trees", the cycle graph on four vertices with three edges thick): `define_is_spanning_tree`
(`IsSpanningTree T G := T ≤ G ∧ IsTree T`), E `p4_is_spanning_tree_cycle_one` (`P4` is a spanning tree
of `cycle 1`; it was `⊤` until round 1, where `⟨le_top, P4.isTree⟩` closed it); `rooted_tree` ("Rooted
Trees", the tree drawn in levels): E `star_dist_hub_leaf` (rooted at the hub, every other vertex is
at distance 1, by §7's `dist_eq_one_iff_adj`); `directed_graph` ("Directed Graphs", three vertices
with arrows and a loop; the `@goal`, moved from §7's `shortest_walks`): `define_in_neighborhood`
(`inNeighborhood D v := univ.filter (fun u => D.Adj u v)`, rejecting the out-neighborhood; the
one-field `structure Digraph` a `@given` of its block since round 1, its definition teaching
nothing [R: STYLE.md, one-token definitions]), E `dpath_unique_in_neighbor`
(`dpath_exists_unique_inNeighbor`: every vertex but the root has exactly one in-neighbor, its
parent; `dpath n` and its instance given; it was a membership `↔` until round 1, which `simp` with
the definitions closed).
Departures: P3's cycle check is the library's `isCycle_triangle`, since proving a walk a cycle by
`cons_isCycle_iff` shows the student `Sym2` edges, which the course never teaches; the star's rank
is `min v.val 1`, which `omega` reads, where an `if` left `True ∨ …` goals `omega` cannot close.
Graded alternatives and controls: `.lake/polya/reviews/graphtheory/trees8-alts/`.

### §9. Euler Trails and Hamilton Paths

Rosen 10.5, the first section of the course's second part (decision 21). Outcome: the student
builds Hamilton walks and uses the parity of degrees (§3) against Euler trails. The vocabulary of
trails, circuits, paths and cycles is §4's.

Explained: an *Euler trail* uses every edge exactly once (`IsEulerian`, any ends), an *Euler
circuit* is a closed one. Supplied: `IsEulerian.even_degree_iff` (for an Eulerian
`p : G.Walk u v`, a finite vertex type, decidable adjacency and equality:
`Even (G.degree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v)`) and `IsEulerian.card_filter_odd_degree` (the
odd-degree vertices number 0 or 2). Not supplied, not required: the converse Euler theorem, Dirac,
Ore (decision 10).

- **Hamilton paths and cycles**: P1 [ex, medium] a Hamilton path in `P4` (§4's walks); P2 [ex,
  hard] a Hamilton cycle in `cycle 1` (four vertices; `cycle` is §5's). Compiled.
- **Euler trails**: P3 [warm-up, easy] every vertex of a graph with an Euler circuit has even
  degree; `Even` is shown here. Compiled. Weak (it specializes a supplied theorem); kept only if
  the reviews find P4 needs it. P4 [ex, medium] `⊤` on `Fin 4` has no Euler trail at all: every
  degree is 3 (§3 P8), so four vertices have odd degree. Compiled.

4 problems (§10 before).

**As built** (2026-11-30). `MyContent/GraphTheory/Euler.lean`, 4 problems in two concepts.
`hamilton` ("Hamilton Paths and Cycles", a square with a roof and a Hamilton cycle thick):
E `p4_exists_hamilton_path` (`P4.exists_isHamiltonian`, a walk the student builds, its counts by
`fin_cases`), `ring4_is_cycle` (`ring4_isCycle`; `ring4`, the walk around `cycle 1`, and `cycle 1`'s
`DecidableRel` instance given; by `isCycle_def`, `isTrail_def` and `decide`, the edges shown as
`s(u, v)` in one sentence), `ring4_is_hamiltonian_cycle` (`ring4_isHamiltonianCycle`, by
`⟨ring4_isCycle, …⟩` and the tail's counts); `euler_trails` ("Euler Trails", the same graph with
its degrees and an Euler trail from 0 to 1 in prose; the `@goal`, moved from §8's `directed_graph`):
E `top_four_not_is_eulerian` (`top_four_not_isEulerian`). Departures: P3 (even degrees along an Euler
circuit) is cut, since `exact?` closes it [R: rule 16], and its fact is the concept's prose; P2 is
split in two, the cycle and then the Hamilton cycle, since together they brought the Hamilton
definition and the list checks at once [R: rule 14]; P4 uses `even_degree_iff` at a vertex that is
neither end of the trail, in place of `card_filter_odd_degree`, whose statement shows Mathlib's
`{v | …}` finite-set notation, which the course never uses. `decide` cannot check
`IsHamiltonian` or `IsCycle` directly (no instance); the counts and lists it can. Graded alternatives
and controls: `.lake/polya/reviews/graphtheory/euler9-alts/`.

### §10. Finite Sets and Counting

The counting the later sections use: §11's coloring bound, §12's complements, §13's invariant and
§14's theorem (decisions 7, 18). On numbers, no graph [P, decision 7]. Outcome: the student counts
a finite set by describing it as an image, a union or a filter. `evensBelow` is §3 P1.

- **images**
  - P1 [warm-up, easy] `k ↦ 2 * k`, from `ℕ` to `ℕ`, is injective.
  - P2 [ex, medium] `evensBelow (2 * n) = (range n).image (2 * ·)`.
  - P3 [ex, easy] `#(evensBelow (2 * n)) = n`.
  - P4 [ex, medium] with `oddsBelow` given: `k ↦ k + 1`, from `ℕ` to `ℕ`, carries the evens below
    `2n` (its domain here) onto the odds below `2n`: `oddsBelow (2 * n) = (evensBelow (2 *
    n)).image (· + 1)`.
- **disjoint unions**: P5 [ex, easy] the evens and odds below `n` are disjoint; P6 [ex, medium]
  `#(range n) = #(evensBelow n) + #(oddsBelow n)` (at the build: the entry's
  `#(evensBelow (2n) ∪ oddsBelow (2n)) = 2n` falls to `union = range (2n)` without disjointness).
- **pairs and swapping**, on `Fin n × Fin n`, with `above n` (`a < b`) and `below n` (`b < a`)
  given: P7 [ex, medium] `Prod.swap` carries `above n` onto `below n`; P8 [ex, easy]
  `#(below n) = #(above n)`.
- **splitting by order**: P9 [warm-up, easy] for `a ≠ b`, `(a, b) ∈ above n ∨ (b, a) ∈ above n`;
  P10 [ex, medium] every pair with `a ≠ b` lies in `above n ∪ (above n).image Prod.swap`; P11
  [ex, medium] the equality, by `Finset.Subset.antisymm` of P10 and the converse (every pair of
  that union has `a ≠ b`), proved in the problem (at the build: the entry's converse alone, with
  `antisymm` in prose, offered a lemma no problem used).

11 problems (§3 P2–P11 before; its P11, 21 lines, is now P10–P11). P9–P11 are the parallel of §14
P3–P5 [R: rule 15].

**As built** (2026-11-30). `MyContent/GraphTheory/Counting.lean`, 11 problems in four concepts, no
graph. `images` ("Images", tripling drawn from 0, 1, 2 onto 0, 3, 6): `double_injective`
(`double_injective`, `intro`, `simp only at h`, `omega`), `evens_below_eq_image`
(`evensBelow_eq_image`, `ext` shown on two filters, `rintro ⟨j, hj, rfl⟩` said in the preamble),
`card_evens_below` (`card_evensBelow`, by `card_image_of_injective` and §3's `card_range`), E
`odds_below_eq_image` (`oddsBelow_eq_image`; `oddsBelow` given); `disjoint_unions` ("Disjoint
Unions", the numbers below 6 boxed, the multiples of 3 above the others): `disjoint_evens_odds`, `card_range_eq_evens_add_odds`
(`card_range_eq_card_evensBelow_add_card_oddsBelow`, `range n` split by `ext` and `omega`, then
`card_union_of_disjoint`; `∪` and `mem_union` introduced); `pairs_and_swapping` ("Pairs and Swapping", swapping on the 2 by 2 grid of the pairs below
2): E `image_swap_above` (`above n`, `a < b`, and `below n`, `b < a`, given;
the *diagonal* defined there), `card_below_eq_card_above`; `splitting_by_order` ("Splitting by
Order", the 3 by 3 grid, the pairs above the diagonal filled and their swaps marked x; the `@goal`, moved from §9's `euler_trails`):
`mem_above_or_swap`, `off_diagonal_subset` (`offDiagonal_subset`), `off_diagonal_eq`
(`offDiagonal_eq`, by `Subset.antisymm` of `offDiagonal_subset` and the converse). Departures: the chosen pairs
(`a < b`, the smaller end first, as §14's `edges G`) are `above n`, renamed at the build from
the entry's `below n` (the entry now says `above n`), since in the grid and in a matrix they lie above the diagonal [R: rule 9]; references
use `have` and `⟨…⟩`, never `refine` (STYLE.md), and `left`/`right`, never `Or.inl`/`Or.inr` (not
assumed); P6 and P11 restated (the entry above says how) [R: rule 16]; the concepts' examples
(tripling, the multiples of 3) preview no problem [R: style.md]. Known routes, not one tactic:
`simp [above]` with `omega` for P7, P9, P10; Mathlib's `card_filter_add_card_filter_not` for P6.
Reviews: `.lake/polya/reviews/graphtheory/Counting-*`. Graded controls:
`.lake/polya/reviews/graphtheory/count10-alts/`.

### §11. Coloring

Rosen 10.8, after §10 so that the counting it needs is there (decision 21). Outcome: the student
proves that fewer colors cannot do, by relating a coloring of the complete graph to injectivity
(§10).

- **colors that cannot suffice**
  - P1 [warm-up, easy] a proper coloring of `⊤` is injective: two distinct vertices are adjacent
    in the complete graph (§1, §3 P8), so they get different colors. Scratch-compiled; `aesop` and
    `simp_all [IsProperColoring, Function.Injective]` fail.
  - P2 [ex, medium] `⊤` on `n + 1` vertices has no proper `n`-coloring: an injective map from
    `Fin (n + 1)` to `Fin n` cannot exist (`Fintype.card_le_of_injective`, supplied, the counting
    form of §10's injectivity). Scratch-compiled. Compiled before through the pigeonhole lemma
    `Fintype.exists_ne_map_eq_of_card_lt`, which the new route replaces.

2 problems (§12 P7 before, and the warm-up, decision 21).

**As built** (2026-12-01). `MyContent/GraphTheory/Coloring.lean`, 3 problems in one concept,
`too_few_colors` ("Colors That Cannot Suffice", the complete graph on four vertices with four
colors, each written beside its vertex; the `@goal`, moved from §10's `splitting_by_order`):
`card_le_of_is_proper_coloring_top` (`card_le_of_isProperColoring_top`: a proper coloring of `⊤` on
`Fin n` with `k` colors has `n ≤ k`, by injectivity, from `by_contra` and `⊤.Adj` unfolding as
`top_adj` states, and `Fintype.card_le_of_injective`, supplied), `top_fin_succ_chromatic`
(`top_fin_succ_colorable_and_not_colorable`: the complete graph on `n + 1` vertices is colorable
with `n + 1` colors, the identity being proper, and not with `n`, by the bound and `col.valid`;
round 2 replaced its first form, the bound applied alone), and, by plan decision 30, the capstone
`cycle_two_chromatic_three` (`cycle_two_colorable_three_not_two`: the five-cycle's chromatic number
is 3, a 3-coloring checked by `rw [IsProperColoring]` and `decide` over every pair, and §5's
odd-cycle results for two colors). Departure: the plan's warm-up P1 (a proper coloring of `⊤` is
injective) closes by `exact?` alone (`Function.injective_iff_pairwise_ne`) [R: rule 16], so it
became the bound `n ≤ k`, with the injectivity inside. Graded controls and alternatives:
`.lake/polya/reviews/graphtheory/coloring11-alts/` (the `r2_` lines are on the restated problems).

### §12. Special Graphs

Rosen 10.2. Outcome: the student proves the structure of the standard families for every size,
and relates the degrees of a graph and its complement, returning to §1's complement and §3's
neighborhoods (decisions 18, 21). Explained: Mathlib's degrees in `⊤` are `n - 1` (closes by
`simp`; §3 P8 proved it of `neighborhood`).

- **cycles**: P1 [ex, hard] every vertex of `cycle n` has exactly two neighbors, for all `n`, by
  cases on the vertex (first, last, between). Compiled (§7 P2 before).
- **complete bipartite graphs**: P2 [def, easy] `completeBipartite m n : SimpleGraph (Fin (m +
  n))`, one end below `m`, the other not; P3 [ex, easy] `P v := v.val < m` is a bipartition of
  it (§5's notion). Compiled (§7 P3 and P5 before).
- **complements and regular graphs** (§5 P3–P4 before, the first of them split)
  - P4 [ex, easy] the neighbors of `v` in `G` and in `Gᶜ` are disjoint.
  - P5 [ex, medium] together they are every vertex but `v`: their union is `univ.erase v` (by
    `by_cases`).
  - P6 [ex, medium] `G.degree v + Gᶜ.degree v = n - 1`, from P4 and P5 by
    `card_union_of_disjoint` and §3 P7's count of `univ.erase v`.
  - P7 [ex, easy] the complement of a `k`-regular graph on `n` vertices is `(n - 1 - k)`-regular.

  P6 and P7 compiled whole (`degree_add_degree_compl`, `compl_regular`); the split statements P4
  and P5 are proposed.
- Added by decision 31: P1b [ex, medium] every vertex of `cycle n` has degree 2 (from P1, its
  neighborhood the pair of its two neighbors); E [ex, medium, `@spec none`] an isomorphism from the
  cycle graph on four vertices to `completeBipartite 2 2` (§6's `Iso`; the generic instance for
  `completeBipartite`'s adjacency given); capstone [ex, medium] the complement of `cycle n` is
  `n`-regular, for every `n`, from P1b and P7.

10 problems (7, and 3 by decision 31).

**As built** (2026-12-01). `MyContent/GraphTheory/SpecialGraphs.lean`, 15 problems in three
concepts (the `@goal` moved here from §11's `too_few_colors`). `cycle_family` ("The Cycle Graphs as
a Family", the six-cycle): `cycle_adj_last_first` (warm-up, added at review: `simp only [cycle]` and
`omega` on values), `cycle_two_neighbors` (P1; vertices named by `obtain … := ⟨⟨k, by omega⟩, rfl⟩`,
three cases), `cycle_degree` (P1b, `#(neighborhood (cycle n) v) = 2` by `card_pair`; the generic
instance for `(cycle n).Adj` given). `complete_bipartite` ("Complete Bipartite Graphs", the graph on
3 + 2 vertices): `define_complete_bipartite` (P2; spec by `grind`, accepting `¬ (u < m ↔ v < m)` and
the swapped order), `complete_bipartite_is_bipartition` (P3), `define_iso_cycle_one_complete_bipartite`
(E; the instance for `completeBipartite`'s adjacency given), `define_iso_star_complete_bipartite`
(added at review: `star n` is `completeBipartite 1 (n + 1)` for every `n`, fields through values),
`card_neighborhood_complete_bipartite` (added at the gate, the author: every vertex of
`completeBipartite n n` has degree n, by `Fin.card_filter_val_lt` and
`card_filter_add_card_filter_not`; the section imports `Mathlib.Data.Fintype.Fin` for the first).
`compl_regular` ("Complements and Regular Graphs", the six-cycle and its complement):
`disjoint_neighborhood_compl` (P4), `neighborhood_union_compl` (P5, by §1's `ne_of_adj` through
`toGraph`), `card_neighborhood_add_compl` (P6), `card_neighborhood_compl_star_hub` (added at review:
the hub of a star is alone in the complement), `compl_regular` (P7),
`complete_bipartite_compl_regular` (added at the gate: the complement of `completeBipartite n n` is
(n - 1)-regular, from the last and P7, so that complete bipartite graphs feed the goal), and the
capstone `cycle_compl_regular` (the complement of `cycle n` is `n`-regular; its preamble says it
emphasizes the cycle graphs and complements). Degrees are sizes of the
student's `neighborhood`, as in §3, not Mathlib's `degree`. Reviews:
`.lake/polya/reviews/graphtheory/SpecialGraphs-*`; controls `special12-alts/`.

### §13. Isomorphism Invariants

Rosen 10.3. Outcome: the student proves for their own `Iso` the invariant §6 took from Mathlib
(decision 18).

- **degree is an invariant** (§8 P3–P4 before, the second split)
  - P1 [warm-up, easy] an isomorphism's map is injective. Compiled.
  - P2 [ex, medium] the neighbors of `e v` are the image of the neighbors of `v`:
    `neighborhood H (e.toFun v) = (neighborhood G v).image e.toFun` (§10 P2's method).
  - P3 [ex, easy] so the degrees agree, by `card_image_of_injective` with P1 and P2.

  The whole compiled as `Iso.degree_eq` (18 lines); the split statements are proposed. If the
  review finds P3 is one step, it becomes the prose after P2.
- Added by decision 31, the capstone [ex, medium]: `star 2` is not isomorphic to `P4`, by the
  student's own P3 (§6's `star_two_not_iso_p4` used Mathlib's `degree_eq`).

4 problems (3, and the capstone by decision 31).

**As built** (2026-12-01). `MyContent/GraphTheory/Invariants.lean`, 5 problems in one concept,
`degree_invariant` ("Degree as an Invariant", carrying the `@goal`, moved from §12's
`compl_regular`): `iso_injective` (P1, `Iso.injective`, by rewriting with `left_inv`),
`iso_neighborhood_eq` (P2, `Iso.neighborhood_eq`, for `G` on `Fin m` and `H` on `Fin n`; the witness
`e.invFun w`), `iso_card_neighborhood_eq` (P3, `Iso.card_neighborhood_eq`, §10's
`card_image_of_injective` with P1 and P2), `star_two_not_iso_p4_neighborhoods` (the entry's
capstone, `star 2` against `P4` by P3, now practice: added at review, when both students found the
family the only application), and the capstone `star_succ_not_iso_cycle`. A departure: the capstone
is `star (n + 1)` against `cycle n` for every `n`, both on n + 3 vertices: a leaf of degree 1 (§3's
`card_neighborhood_star_leaf`) against §12's `cycle_degree`, where `decide` cannot try the
renamings. A first draft of the practice problem, `P4` against `cycle 1`, met two instances for
`cycle 1` (§9's and §12's generic one), which `omega` treats as different terms: the class is in
STYLE.md. `Function.LeftInverse.injective` closes P1, but the student has not met it; kept as the
warm-up. Reviews: `.lake/polya/reviews/graphtheory/Invariants-*`.

### §14. The Handshaking Theorem

Rosen 10.2, proved by the student by double counting (decision 7). The last section, one long
module that builds the lemmas and assembles the theorem from them (decision 29): the `@goal` is
its last concept (decision 21). Outcome: the student turns counts into sums, then proves
`∑ v, G.degree v = 2 · (number of edges)` and uses it. §3 states the theorem and its idea; here
the student proves it, with §10's counting and the sums of this section's first concept.

**Finite sums**, the first three concepts, `calc`, indicators and double sums (a section of its
own, §13, until decision 29 merged it here; §4 before). The student turns a count into a sum and a sum over pairs into a sum of sums.
Explained: `∑` notation; the sum of a constant (closes by `simp [h]`); the rectangle
`∑ q : Fin m × Fin n, 1 = m * n` (closes by `simp`); `card_filter`, supplied. Numbered S1–S4 so
that the theorem's P1–P13, which the rest of this plan cites, keep their numbers.

- S1 [warm-up, easy] §10's counts as a `calc` chain, `#(evensBelow (2n)) + #(oddsBelow (2n)) = 2n`.
- S2 [ex, easy] `∑ k ∈ range (2n), (if k % 2 = 0 then 1 else 0) = n`, from §10 P3. Compiled.
- S3 [warm-up, easy] the diagonal of a square: `∑ q : Fin n × Fin n, (if q.1 = q.2 then 1
  else 0) = n`, by `Fintype.sum_prod_type`. Compiled.
- S4 [ex, medium] counting rows: `#{q | q.1 ≤ q.2} = ∑ i, #{j | i ≤ j}`, a `calc` through
  `card_filter`, `Fintype.sum_prod_type`, and `card_filter` under the sum. The parallel of P6.

**Why the order picks one pair per edge.** An edge joins `u ≠ v` (looplessness) and gives two
ordered pairs, `(u, v)` and `(v, u)`. Exactly one of `u < v`, `v < u` holds, so exactly one pair
has its smaller end first: `edges G`, the adjacent pairs with `p.1 < p.2`, holds each edge once,
and swapping gives the other orientation of each.

**Supplied, general**, each practiced in §10 and in S1–S4: `card_filter`, `Fintype.sum_prod_type`,
`card_union_of_disjoint`, `card_image_of_injective`, `Prod.swap_injective`,
`Finset.Subset.antisymm`, the membership lemmas. **Supplied, about graphs**: symmetry of `G.Adj`
(`h.symm`); the student's own `neighborhood_eq_neighborFinset` (§3 P3, with
`card_neighborFinset_eq_degree`) and `ne_of_adj` (§1, through `toGraph`). **Proved by the
student**: P1–P13; Mathlib's theorem is outside the environment.

On `G : SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`. Compiled, every statement and reference
before the split of P4 (`plans/probes/Course.lean`); P4–P5 below are its two inclusions, proposed.

| P | kind | statement | reference outline | difficulty |
|---|---|---|---|---|
| 1 | def | `pairs G := univ.filter (fun p => G.Adj p.1 p.2)` | — | easy |
| 2 | def | `edges G := univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)`; spec also accepts `(pairs G).filter (·.1 < ·.2)` (compiled) | — | easy |
| 3 | ex | `G.Adj u v → (u, v) ∈ edges G ∨ (v, u) ∈ edges G` | `u ≠ v` by `ne_of_adj`; split by `omega`; the second case by `h.symm` (§10 P9) | easy |
| 4 | ex | `pairs G ⊆ edges G ∪ (edges G).image Prod.swap` | a pair is an edge or a swapped edge, by P3 (§10 P10) | medium |
| 5 | ex | `edges G ∪ (edges G).image Prod.swap ⊆ pairs G` | an edge is a pair, a swapped edge a pair by symmetry (§10 P11) | easy |
| 6 | ex | `#(pairs G) = ∑ u, G.degree u` | `calc`: `card_filter`, `Fintype.sum_prod_type`, `card_filter` under the sum, §3 P3 with `card_neighborFinset_eq_degree` (S4) | medium |
| 7 | ex | `#((edges G).image Prod.swap) = #(edges G)` | `card_image_of_injective` (§10 P8) | easy |
| 8 | ex | `Disjoint (edges G) ((edges G).image Prod.swap)` | a pair in both has `u < v` and `v < u` | medium |
| 9 | ex | `∑ u, G.degree u = 2 * #(edges G)` | `calc` through P6, the equality `Subset.antisymm P4 P5`, `card_union_of_disjoint` with P8, P7 | medium |
| 10 | ex | `Even (∑ u, G.degree u)` | witness `#(edges G)` (`Even` from §9) | easy |
| 11 | ex | `(∀ v, G.degree v = k) → 2 * #(edges G) = n * k` | rewrite by P9; the constant sum | easy |
| 12 | ex | no graph on `Fin 5` has every degree 3 | P11 gives `2e = 15` | easy |
| 13 | ex, the extension | `(∀ v, G.degree v = k) → #(edges G) = n * k / 2` | from P11 by `omega` | easy |

17 problems: S1–S4 and P1–P13 (§6 before had 11 and one marked optional; its P4 is now P4–P5,
and its division form is P13, the separately justified extension of decision 7's review; S1–S4
were §13, decision 29). Concepts: **`calc`** (S1), **indicators** (S2), **double sums** (S3–S4),
**edges as pairs** (P1–P3), **the
handshaking theorem** (P4–P9), and **consequences** (P10–P13), which is the last concept and
carries the `@goal` [P: slugs and titles are §14's build's]. Gate 3: P4, P9, P12. Added by decision 31:
an indicator example (S2b: the multiples of 3 below `n` counted as a sum, through §10's
`mod3Below` and `card_filter`), and an edges example (P3b: `#(edges (star n)) = n + 1`). No
capstone: the section's lemmas build up to the handshaking theorem, which is its end (the author,
2026-12-01).

**As built** (2026-12-02). `MyContent/GraphTheory/Handshaking.lean`, 14 problems in four concepts.
The author (2026-12-02): the section is a final project, lemmas that build up to the handshaking
theorem, which is its last problem and carries the `@goal` (moved from §13); **P10–P13 are cut**.
Departures from the entry: `calc` and indicators are one concept, `finite_sums` ("Finite Sums";
each concept has a figure, and `calc` alone had nothing to draw); P7 is folded into P9, being one
rewrite by §10's `card_image_of_injective` and `Prod.swap_injective`; P3b is `edges_top`, the
edges of `⊤` are §10's `above n`, in place of `#(edges (star n)) = n + 1`, a bridge to §10 where the
star count was fifteen lines of bookkeeping; S2b is `sum_adj_star_hub`, a degree as a sum, which
prepares P6, in place of a `mod3Below` sum that `simp` with its definition closes. Degrees are
`#(neighborhood G v)`, as in §3, §12 and §13, so P6 and P9 need no `G.degree`.
`finite_sums`: `sum_indicator_evens` (S2, `card_filter`), `card_evens_add_odds` (`sum_indicator_evens_add_odds` since the 2026-12-03 vibe review; S1, after S2
at the editor's review, stated as two sums of indicators: the `calc` warm-up, through `card_filter`
and §10's `card_range_eq_card_evensBelow_add_card_oddsBelow`), `sum_adj_star_hub` (S2b).
`double_sums`: `sum_diagonal` (S3, `Fintype.sum_prod_type` then `simp`), `card_le_pairs` (S4, a
`calc` with `simp only [card_filter]` under the sum). `edges_as_pairs`: `define_adj_pairs` (P1,
`adjPairs G`), `define_edges` (P2; its spec accepts the filter of `adjPairs` and either order of
the conditions, and `≤` for `<`, which adjacency makes the same set; vibe review, 2026-12-03), `mem_edges_or_swap` (P3), `edges_top` (P3b). `handshaking`:
`adjPairs_subset` (P4, slug `adj_pairs_subset`), `edges_union_swap_subset_adjPairs` (P5, slug
`edges_union_swap_subset_adj_pairs`), `card_adjPairs` (P6, slug `card_adj_pairs`),
`disjoint_edges_swap` (P8), `handshake` (P9, the theorem: `∑ v, #(neighborhood G v) =
2 * #(edges G)`). Reviews: `.lake/polya/reviews/graphtheory/Handshaking-*`.

**Technical feasibility** (compiled, before the split): every statement and reference compiles in
the environment, and none closes with one tactic. **Suitability for a beginner** [P], a separate
question: P4 was the longest proof of the subject, about fifteen lines of membership bookkeeping,
and is now two inclusions, each the parallel of one in §10. P6 and P9 are `calc` chains of links
written in §10 and in S1–S4. The rest are short. The blind students judge it at the section's review
[R: reviews.md].

**Fallback**, for the author to decide only if the students stall on P4 after the section's fixes:
P4 becomes a worked example, a `@given` whose proof the student reads, and the rest stay
exercises. The parity conclusion (P10) still has its full proof: P9 combines P6, the given P4,
the student's own P5, P7 and P8, so nothing about evenness is assumed. Dropping the counting
argument altogether would leave P10 with no proof within this subject's tools: Mathlib has no
lemma that a fixed-point-free involution has an even number of points (searched), so the swap
pairing is the argument and is kept.

## Proofs split into lemmas

Decision 18: a proof too substantial for one beginner exercise is split into lemmas the student
proves, then assembled; about 30 lines is a signal to look, not a rule, and difficulty,
unfamiliar prerequisites and bookkeeping count too. No reference proof of the subject exceeds 30
lines (the longest compiled: the old distance problem, 23; the off-diagonal split, 21; the
complement degrees, 21; degree under isomorphism, 18; the handshake partition, 17). Split, with
each lemma's dependencies:

| theorem | lemmas, in order | each depends on | assembly |
|---|---|---|---|
| `P4.dist 0 3 = 3` (§7) | P3 the upper bound `P4.dist 0 3 ≤ 3` (`dist_le` on a walk written with its type); P4 a walk of length 2 has a middle vertex; P5 no walk from 0 to 3 is shorter than 3 | P3: §4 P1's construction. P4: §4 P4's `getVert`. P5: P4, the two supplied walk facts, `decide` over every middle vertex (§6 E1) | P6: P3, and P5 on a walk of length `dist` (`exists_walk_length_eq_dist`) |
| the five-cycle is not bipartite (§5) | P4 two steps return to the same side | P4: the definition of a bipartition | P10: P4 twice and the closing edge |
| the hexagon is not two triangles (§6) | P4 a bipartition travels across an isomorphism | P4: `map_adj`, `right_inv` | P5: §5 P3, P4, and §5 P4 on a triangle |
| `⊤` needs `n + 1` colors (§11) | P1 a proper coloring of `⊤` is injective | P1: the adjacency of `⊤` | P2: `Fintype.card_le_of_injective` |
| the pairs off the diagonal (§10) | P10 every off-diagonal pair is in the union; P11 the equality, with the converse inside | P10: P9, §10 P7. P11: P10 and the definitions | `Subset.antisymm`, in P11 |
| the partition of adjacent pairs (§14) | P4 adjacent pairs are edges or swapped edges; P5 the converse | P4: P3 (§10 P10's parallel). P5: symmetry (§10 P11's) | inside P9's `calc`, as `Subset.antisymm P4 P5` |
| the handshaking theorem (§14) | P1–P8 as listed | §10, §14, §3 P3, §1 `ne_of_adj` | P9, a `calc` of P6, the partition, P8 and P7 |
| degrees of `G` and `Gᶜ` (§12) | P4 disjoint neighborhoods; P5 their union is `univ.erase v` | P4: `compl_adj`. P5: `by_cases`, `ne_of_adj` | P6: `card_union_of_disjoint` and §3 P7's count |
| degree under isomorphism (§13) | P1 the map is injective; P2 neighbors go to neighbors, as an image | P1: `left_inv`. P2: `map_adj`, §10 P2's method | P3: `card_image_of_injective`, or prose if one step |
| bipartite iff two-colorable (§5) | P8 colorings to bipartitions; P9 bipartitions with decidable sides to colorings | P8: `omega` on `Fin 2`. P9: `if`, `by_cases` (P7) | prose: Mathlib's `Colorable 2` through `toColoring` |
| the degree bound and its sharpness (§3) | P6 no vertex is its own neighbor | P6: §1's `ne_of_adj` through `toGraph` | P7 the count; P8 the reverse inclusion in `⊤` |

Not split [P]: every vertex of a cycle has two neighbors (§12 P1, 10 lines in three parallel
cases, each case a step of no interest alone); the triangle inequality (§7 P1, a 3-line `calc`).
No helper lemma proves any of these theorems for the student: each lemma above is a step the
student proves, and the supplied facts are the library's general ones, named in the prose.

## Bridges between topics

Decision 21: where a topic arrives with no link to what came before, an exercise relates them.
Checked for each section against the ones before it; the bridges, with what they join:

| from | to | bridge |
|---|---|---|
| §1 the complete graph | §3 degree | §3 P8, the degree bound attained in `⊤` |
| §1 `Graph.ne_of_adj` | §3 neighborhoods | §3 P6, a §1 theorem used on a `SimpleGraph` |
| §3 neighborhoods | §4 reachability | §4 P5, a vertex with no neighbor reaches nobody |
| §4 walks | §5 bipartitions | §5 P4, two steps return to the same side |
| §5 bipartitions | §6 isomorphism | §6 P4–P5, bipartiteness as an invariant where degrees agree |
| §4 walks | §7 distance | §7 P1 (§4 P3's joining), §7 P4–P5 (§4 P4's `getVert`) |
| §3 degree | §9 Euler trails | §9 P4, the degrees of `⊤` against an Euler trail |
| §10 injectivity | §11 coloring | §11 P1–P2, a coloring of `⊤` as an injective map |
| §1 complement, §3 neighborhoods | §12 complements' degrees | §12 P4–P6 |
| §6 isomorphism, §10 images | §13 the invariant proved | §13 P2 |
| §4 walks, §5 the triangle | §8 trees | §8 P3, a triangle's walk is a cycle; §8 P5, walks carried into a larger graph |
| §4 connectivity, §3 the star | §8 trees | §8 P6–P7, `P4.connected` and `star_connected` with a rank |
| §7 distance | §8 rooted trees | §8 P10, a leaf's level as its distance from the root |
| §1 `Graph`, §3 neighborhoods | §8 directed graphs | §8 P11–P13, a graph without its axioms, in-neighborhoods as filters |
| §10 counting, §14's sums | §14 the theorem stated in §3 | §14 P6, P9 |

No gap found without a bridge. §2 (7 problems) is a handoff whose `rfl` correspondences are prose
(the author's first review: "Do not artificially lengthen a definitional proof"); its uses are §3
P3–P6 and §4 P1.

## Workload

| § | title | problems | before decision 18 | change |
|---|---|---|---|---|
| 1 | Graphs | 13 | §1, 11 | `define_is_adjacency` (+1, decision 22); an application (+1, decision 28) |
| 2 | Simple Graphs in Mathlib | 7 | §2, 3 | three applications (+3, decision 25); one more (+1, decision 28) |
| 3 | Neighborhoods and Degree | 11 | §3 P1; §5 P1–P2 | neighborhoods and a degree bound replace `deg` and its handoff (+4); the bound attained in `⊤` (+1, decision 21); counting the even numbers (+1, decision 26); the star network (+2, decision 28) |
| 4 | Connectivity | 13 | §9, 8 | moved earlier; Rosen's vocabulary from §10; the isolated vertex (+1, decision 21); `fin_cases` split from connectedness (+1, §4 As built); three applications (+3, decision 28) |
| 5 | Bipartite Graphs and Two-Colorings | 14 | §7 P1, P4, P6; §12 P1–P6 | §12 P3 recast as the student's parity coloring; two steps on the same side (+1, decision 21); the five-cycle as a bipartition; three applications (+3, decision 28); the bridge from no bipartition to no two-coloring (+1, 2026-11-29) |
| 6 | Isomorphism | 5 | §8 P1, P2, P5 | the invariant from Mathlib through the handoff; bipartiteness as an invariant (+2, decision 21) |
| 7 | Distance | 6 | §11, 4 | the distance problem split in four (+3); `dist 0 2 = 0` to prose (−1) |
| 8 | Trees | 12 | — | new (decision 29): trees, spanning trees, rooted trees; directed graphs, brief (13 planned; `Digraph` became a given at the build) |
| | **first part** | **81** | | |
| 9 | Euler and Hamilton Paths | 4 | §10, 4 | — |
| 10 | Finite Sets and Counting | 11 | §3 P2–P11 | the off-diagonal split in two (+1) |
| 11 | Coloring | 2 | §12 P7 | after the counting; injectivity as a warm-up (+1, decision 21) |
| 12 | Special Graphs | 7 | §7 P2, P3, P5; §5 P3–P4 | the complement degrees in three (+2) |
| 13 | Isomorphism Invariants | 3 | §8 P3–P4 | degree under isomorphism in two (+1) |
| 14 | The Handshaking Theorem | 17 | §6, 11 (+1 optional); §4, 4 | finite sums merged in as its first concept, S1–S4 (decision 29; §13 until then); the partition in two (+1); the division form a problem (+1); the goal |
| | **second part** | **44** | | |
| | **total** | **125** | **78 (+1)** | +47: §8 Trees (+12, decision 29), and +35 before it (decision 28's applications among them, three of them §5's), of which decisions 22, 25 and 26 give 5: the splits (+9, less one problem to prose), the neighborhood exercises (+4), the bridges (+6), the division form (+1) |

§1–§7, 69 problems, are built and published (v20, 2026-11-29); 56 remain: §8 (12) and the second
part (44).

## The goal

The last concept of §14, the handshaking theorem's consequences (decision 21): every concept of
the subject is on its path, §1–§8 first. Trees (§8) ends the first part (decision 29; Distance, §7,
ended it before). Before decision 21 the goal was Distance (decision 5). Decision 29 keeps the
student's proof of the handshaking theorem as the last section and its goal.

## Evidence

**Pins**: Lean `leanprover/lean4:v4.31.0`; Mathlib `v4.31.0` (`fabf563a`); polya-publisher
`v0.9.6` (`9be7902e`, since 2026-11-23; `v0.8.0`, `d02cb36e`, when the probes below were run),
from `lean-toolchain` and `lake-manifest.json`. The two releases pin the same Lean, Mathlib and
`[leanOptions]`, so the probes' results stand.

**Completed** (from the project root):

| command | checks | result |
|---|---|---|
| `lake env lean plans/probes/Course.lean` | every reference marked compiled, under the fence's Mathlib imports (`reachable_closed` stands in the file for `GraphLemmas`) | no errors |
| `python plans/probes/onetactic.py` | 56 statements × `simp`, `decide`, `aesop`, `grind`, `omega`, `rfl`, `simp_all` | only the five marked "not a problem" close |
| `lake env lean plans/probes/Isolation.lean` | the environment: module count, no project module, `DegreeSum`, `Bipartite` and the parity-of-sums module not loaded, the name scan | as stated in "The environment" |
| `lake env lean plans/probes/Bipartition.lean` | the exact relation to `IsBipartiteWith` (imports `Bipartite`; not the fence) | no errors |
| `lake env lean plans/probes/Hamilton.lean` | `Colorable 2 ↔ ∃ P, IsBipartition G P` (with `classical`, for the record) | no errors |
| `state.py` on throwaway copies | the git states in "The process this plan feeds" | as stated there |
| scratch file, 2026-11-24 (not kept: these revisions changed only this plan and `CONCEPT_SIZES.md`) | `Course.lean` with the revisions' new references appended, under the same imports: §3 P2–P8, §4 P5, §5 P4, P7–P10 and Mathlib's `Colorable 2` from P9, §6 P3–P5 (P3 through `Iso.toRelIso` and `SimpleGraph.Iso.degree_eq`), §7 P3–P6, §10 P1–P2; and that `Iso.degree_eq`, `Walk.eq_of_length_eq_zero`, `Walk.adj_of_length_eq_one`, `degree_le_of_le`, `degree_lt_card_verts`, `Fintype.card_le_of_injective` exist in the environment | no errors |
| the same file, one-tactic tests | each new statement against `simp`, `simp [defs]`, `aesop`, `simp_all`, `decide`, `omega` as listed in its entry, and `grind [defs]` on §3 P5 and §5 P8 | none closes but `grind [IsProperColoring, IsBipartition]` on §5 P8, which STYLE.md accepts; two candidates rejected for closing (§3, "Not posed") |

The probes show what compiles; they do not show that the proofs suit a beginner, that the prose fits
the page, or that each problem's starting code leaves it as intended. Polya pulls into a problem
only what its reference uses [R: style.md, "The prose offers only what the context holds"], so
the probe file, which holds everything, is wider than any student's context.

**Proposed**, at each later section's steps 2–4 and 10 [R: section.md]: the specs of `cycle`,
`Iso` against their variants and a wrong definition; the split statements of §11 P4–P5, §12 P2–P3
and §14 P4–P5; the scratch-compiled references, written into `plans/probes/` with the section; the
fence probed from the section file; each problem graded from its starting code with
`review/check.py`; the prose's claims. Done for §1: the specs of `SuccAdj` and `Graph` against
their variants and wrong definitions, §1's names `#check`ed unknown under the fence, every problem
graded from its starting code, and the prose's claims.

## Decisions

1. 2026-11-14, the repository: "Own repo." `my-content` has its own git repository, separate
   from polya-publisher.
2. 2026-11-14, the student: "Knows basic Lean." The subject teaches general Lean beyond graphs as
   well (the **Prerequisite ledger**); `STUDENT_BACKGROUND.md`'s **Assumed** list is authoritative.
3. 2026-11-14, the encoding: "Define, then SimpleGraph, with strict adherence to Rule 17 …
   Students should first learn what a graph is and define their own graph structure in Lean.
   They should then complete introductory exercises using their own definition to understand
   vertices, edges, adjacency, symmetry, and looplessness. Only after developing this
   foundational understanding should they be introduced to Mathlib's `SimpleGraph`, with a clear
   explanation of how the two representations correspond. … Skip topics such as directed graphs
   and multigraphs if they require complicated representations … Every concept included must
   have practical exercises that reinforce mathematical understanding rather than merely testing
   knowledge of Mathlib."
4. 2026-11-14, the scope: "Cover Sections 10.1–10.4 … thoroughly … 10.5: introductory concepts
   and fundamental properties supported by Mathlib. 10.6: unweighted shortest paths. … 10.7: Skip
   if meaningful Lean exercises require complicated infrastructure. 10.8: fundamental concepts
   and elementary proofs supported by Mathlib." Refined 2026-11-14 (second review): "Prioritize
   understanding the selected foundations over exhaustive Rosen coverage. Omit secondary theorems
   if their mathematics or Lean formalization requires substantial machinery, lengthy proofs, or
   several extra lessons. Brief contextual mentions are enough … Keep the core sequence through
   unweighted Distance, with Coloring as extra credit." "Thorough" means the selected foundations
   treated thoroughly. Revised by decisions 18 and 21: two-colorings come in §5, Euler and Hamilton
   paths after Distance, and every section is part of the course.
5. 2026-11-14, the goal: "The goal should be §8 so graph coloring is extra credit." §8 was then
   Distance; it was §11 until decision 18 and is §7 now. Superseded by decision 21: the `@goal` is the
   last concept of §14.
6. 2026-11-14, vertex types: "Fin n."
7. 2026-11-14, the handshaking theorem: "Have students prove the Handshaking Theorem using a
   scaffolded double-counting argument rather than induction on edges. … introduce calc, finite
   sums, cardinality, and any necessary counting lemmas before the theorem. Do not simply invoke
   Mathlib's existing Handshaking Theorem or provide helper lemmas that effectively prove the
   entire result for students. … If a genuine student proof requires too much additional
   infrastructure, explain that limitation and propose a simpler intermediate theorem before
   including the full result." Kept on the second review: "Retain the scaffolded student proof
   of handshaking unless it proves unsuitable; propose a simpler alternative for my approval if
   necessary." Assessed in §6, with its fallback. Revised by decisions 18 and 21: the proof,
   unchanged in substance, is §14, the last section, and §3 states the theorem.
8. 2026-11-14, titles: the repository `polya-graphtheory`, the subject "Graph Theory", the
   `@reference` with the full citation and the publisher's URL. Done.
9. 2026-11-14, walks under rule 17: "My preference remains Rule 17 compliance, but avoid
   expanding this into a course on inductive types and recursion. Check whether the actual rule
   permits using Mathlib's `Walk` directly. If it does, use it with clear introductory exercises.
   … Assess path, trail, and cycle predicates separately." Checked: the rule's words cover
   structures, and a walk is an inductive type, so Mathlib's `Walk` is used, opening with §9
   P1–P4; the predicates are assessed in "Rule 17". No exception is needed.
10. 2026-11-14, Rosen coverage: "Omit matrix methods, the converse Euler theorem, and Dirac/Ore
    from required exercises. Include the odd-degree corollary, cut vertices, bridges, or
    additional invariants only if they yield short, useful exercises using existing tools. Do not
    add infrastructure merely to retain them." Checked: the odd-degree corollary needs
    `Mathlib.Algebra.BigOperators.Ring.Nat`, outside the environment; cut vertices and bridges
    need vertex or edge deletion and `Sym2`; a further invariant (connectedness, edge count) needs
    walks or edges carried across the student's `Iso`. All omitted.
11. 2026-11-14, app testing: "I accept author-controlled private draft publishing in principle.
    First verify that it supports uncommitted drafts, remains private unless shared, and explain
    how repeat publishing affects the subject and saved progress. … Do not publish for me."
    Verified in "The process this plan feeds"; the author publishes at each gate-3 section.
12. 2026-11-14, the empty `Graphs.lean`, revised at approval: "Keep the empty `Graphs.lean`
    locally and untracked. I authorize temporarily removing `import MyContent.GraphTheory.Graphs`
    from `MyContent/GraphTheory.lean`. Restore that import when §1 is implemented and committed."
    So the approval commit holds a subject root with no section import and builds without the
    placeholder. **§1's build restores the import** (section.md step 7, the wiring) and commits
    it with §1. Until then `state.py` lists §1 as untracked with no root import, and
    `polya extract graphtheory` refuses the subject ("the root module imports no section files");
    neither is needed before §1.
13. 2026-11-14, scope kept: "I have decided to keep the current topic scope. The course is loosely
    based on Rosen, and I do not want to add BFS, adjacency representations, algorithms, or other
    topics at this stage. … Use accessible CS-related examples within existing topics where
    helpful, without adding prerequisites or implementation complexity. Keep beginner suitability
    as the priority. Preserve Distance as the required endpoint and Coloring as extra credit. Do
    not restructure the course merely to accommodate the additions I am now declining." No
    section, problem or import changes. Where an example helps, the prose may draw it from
    computing [P]: a network of machines and its links (§1, §5, §6), hops between routers (§9,
    §11), exam or register scheduling (§12). An example is a sentence of motivation, never a new
    definition, library name or problem. (The section numbers are those before decision 18; since
    decision 21 no section is extra credit.)
14. 2026-11-15, P1's name: "SuccAdj (Recommended)". Mathlib names a proposition-valued function
    in UpperCamelCase (rule 9), so §1 P1 defines `SuccAdj`; the plan's `succAdj` elsewhere means it.
15. 2026-11-15, §1's weak problems: "Cut both to prose". The round-1 review scored `define_empty`
    (each field one token) and `le_complete` (one token, `G.ne_of_adj`) at 0 for meaningful work.
    `empty V` is now a `@given` of `define_complete`, shown as its worked parallel; that every graph
    is a subgraph of the complete graph is said in the `subgraph` concept; a new problem,
    `compl_le_compl`, proves that complementing reverses the subgraph relation.
16. 2026-11-17, §1's names, from the vibe-proving review: a name says what it means, as
    Mathlib's do. `complete` and `empty` became `completeGraph` and `emptyGraph`; `Graph.Le`, which
    says nothing of subgraphs, became `Graph.IsSubgraph`; and `Graph.compl_le_compl` became
    `Graph.compl_isSubgraph_compl`. The slugs `define_complete`, `define_le` and `compl_le_compl`
    became `define_complete_graph`, `define_is_subgraph` and `compl_is_subgraph_compl`. §2 maps
    `IsSubgraph` to Mathlib's `≤`.
17. 2026-11-17, binders in §1's specs: "Keep the lenient specifications". `define_graph` and
    `define_is_subgraph` ask for implicit vertices, and their specs accept explicit ones too (rule 4):
    later problems compile against the reference, so a student's explicit binders break nothing. The
    stricter specs two editors proposed in the vibe-proving review are not merged.
18. 2026-11-24, the sequence, revised for a computer science undergraduate: "revise
    GRAPHTHEORY_PLAN.md so the required sequence prioritizes graph-theory foundations most useful
    to an undergraduate computer science student." The required sequence: "1. Completed
    Definitions — unchanged. 2. SimpleGraph handoff. 3. Basic neighborhoods and degree. 4. Walks,
    paths, reachability, connectivity, and components. 5. Bipartite graphs and basic two-coloring.
    6. Basic isomorphism. 7. Unweighted distance and shortest walks — the required endpoint." And:
    "These instructions supersede earlier decisions requiring the full formal handshaking proof
    in the core, placing all coloring after the goal, and requiring Euler/Hamilton before
    Distance." "Whenever a theorem's proof is too substantial for one beginner exercise, split
    the argument into smaller lemmas that students prove as separate exercises, followed by a
    final exercise assembling those results." So, as first applied (decision 21 then made every
    section part of the course):
    - decision 7's student proof of the handshaking theorem is kept whole, with its fallback, as
      §14; §3 states the theorem and its double count in prose;
    - two-colorings come in §5; coloring beyond two colors later (§10 since decision 21);
    - Euler and Hamilton paths (decision 4's 10.5) come after Distance (§8), their vocabulary
      in §4;
    - the counting preparation (§3–§4 before) moves beside the proofs that use it (§9 and §13
      since decision 21); the complements' degrees and the cycle's structure move to §11, the
      student's proof that degree is an isomorphism invariant to §12;
    - Distance (decision 5) is §7;
    - §1 is unchanged: its exercises, names, slugs and **As built**;
    - no topic is added: the new exercises are steps within the selected topics or splits of
      existing proofs ("Proofs split into lemmas").
19. 2026-11-24, **the concept sizes**: "create the CONCEPT_SIZES.md file". Since polya-publisher
    v0.9.6 [R: polya-subject `reference/concepts.md`, "The sizing table"; `reference/section.md`
    step 11a], every concept has a row in `plans/CONCEPT_SIZES.md` (section, concept, kind, Short,
    Standard or Major, and why), written for the whole subject at once and approved by the
    author's commit; the concept introductions are then written to those sizes by a blind writer.
    Written for §1–§14. §1's existing concept descriptions predate the table and will be rewritten
    to it through `reference/concepts.md` when §1 is next opened [P].
20. 2026-11-24, withdrawn: the question whether the coloring section, then of one problem, should
    stand alone. Decision 21 gives it two problems and its place after the counting (§10).
21. 2026-11-24, **no section is optional**: "No section should be considered 'optional'. What you
    deemed 'required' should be the topics covered before jumping to learning 'optional topics'
    as they are of lower priority to the general audience." Asked where the `@goal` should sit,
    since Polya never recommends what follows it: "End of the course (Recommended)". And: "ensure
    the number of problems is enough. If there is a major conceptual gap between the introduction
    of topics, you should add more exercises in between to close the gap … we want to relate
    topics to previously learned topics." So:
    - the `@goal` is the last concept of §14, and every section is on its path, §1–§7 first
      ("Order and the goal"); decision 5's goal at Distance is superseded, Distance staying the
      end of the first part;
    - the coloring section moves after the counting, as §10, and Finite Sets and Counting becomes
      §9, so that coloring builds on injectivity;
    - bridging exercises: §3 P8, §4 P5, §5 P4 (with §5 P10 recast through it), §6 P4–P5, §10 P1
      ("Bridges between topics"); §14's division form, decision 7's extension, becomes a problem;
    - 96 problems, 52 in the first part ("Workload").
22. 2026-11-26, **§1's definitions in its problems**: "provide the necessary definition and diagram
    in the problem rather than having a separate page introducing it" (each concept's introduction
    is now motivation, `STYLE.md`); then, since `define_graph` had no room for the simple graph's
    figure: "split define_graph into two problems so the figure fits". P1a, `define_is_adjacency`,
    takes the mathematics and the figure, and P2, `define_graph`, keeps the new Lean, `structure`:
    one new thing each (rule 14). §1 has 12 problems; the totals elsewhere in this plan count 11.
23. 2026-11-26, **§1's concepts carry the mathematics**: "Since it is required to have a concept
    section … introduce the concept and provide a diagram for the problem in the concept section.
    Then in the problem where you apply the concept or write it in lean, you focus on the more
    'lean' or programming components". Each introduction now gives the definition in words, an
    example and the figure; each problem's preamble gives the Lean and no second telling of the
    mathematics (`STYLE.md`). Decision 22's P1a stays, as the step from the two properties to
    Lean. §2 onward is written this way.
24. 2026-11-26, **§2 P2 from P1's fields**: three reviewers (§2 rounds 1–2) found that P2's
    preamble paired each field of `toGraph` with the Mathlib theorem that fills it (`h.symm`,
    `h.ne`; rule 15). The author chose "Use P1's class fields": the reference is
    `S.symm.symm _ _ h` and `S.loopless.irrefl v h`, the preamble shows a field of a field once on
    `hr : Std.Irrefl R`, and Mathlib's `h.symm` and `h.ne` move to §3 P6's preamble, where they
    are first needed. The check accepts either route.
25. 2026-11-26, **§2's applications**: "for a module there should be more problems than 3 …
    Perhaps more focus on application on concepts". Three problems apply §1's concepts through the
    translation, in Mathlib's notation: every graph is a subgraph of the complete graph (`≤`, §1's
    `ne_of_adj`); the neighbors of 0 in Mathlib's complement of `path4` (`ᶜ`, `compl_adj`); `path4`
    is not `⊤` (an equation of graphs, `top_adj`). Each was tested against `simp`, `aesop`,
    `decide` and `exact?` (rule 16); statements Mathlib's lemmas close alone (`Sᶜᶜ = S`,
    `S ≤ ⊤`, `compl_le_compl`) were not used. §2 has 6 problems.
26. 2026-11-27, **the vibe-proving review of §2 and §3**: the author asked for §1's review of
    2026-11-17 (the LeanPIMS26 "Vibe Proving" rubric, five alternatives per `grind` spec, one
    isolated editor per problem, at most three rounds) on §2 and §3, adding problems where needed
    (`.lake/polya/reviews/graphtheory/vibe23/`). Before the rounds: `nbrs` became `neighborhood`
    (Rosen's word and the concept's; §3's slugs follow, since §3 was never published), and §2's
    `Graph.toSimpleGraph_le_complete` became `…_le_completeGraph` (its slug stays: §2 is
    published); `neighborhood`'s spec accepts Mathlib's `G.neighborFinset v` and a filter of
    `univ.erase v`; `evensBelow`'s description says the set is taken from `range n`, since a
    correct `image` form fails any spec `grind` can prove; the degree concept gives Rosen's
    definition (edges at a vertex) before the neighborhood's size; and `card_evens_below_le`
    is added, so the degree bound's four counting lemmas arrive two at a time (the round's editor
    also replaced `card_univ` and `Fintype.card_fin` by Mathlib's one `card_fin`).
27. 2026-11-28, **the vibe-proving review of §4**: the author asked for the same review on §4
    (`.lake/polya/reviews/graphtheory/vibe4/`). §4 defines nothing and no reference uses `grind`,
    so each problem's evidence is two or three alternative solutions and a wrong control, with
    `decide`, `aesop` and `exact?` alone tried for rule 16 (all fail). Before the rounds (§4 is
    unpublished, so slugs follow names): `exists_closed_walk_length` became
    `exists_closed_walk_length_two_mul` and `twoEdges_component_zero_one` became
    `twoEdges_component_zero_eq_one` (BP3); `P4.reachable_zero_three` begins ` := by` (BP6); the
    `connected` introduction says Rosen asks only for walks between distinct vertices, since his
    graphs always have a vertex (10.1, Definition 1), and the `component` introduction that Rosen's
    connected component is a graph, these vertices with the edges between them; §4 round
    3's three wording suggestions were taken. Round 1's editors (one per problem) scored all ten
    at 11/11; merged: P28's worked example walks 1 to 0, sharing no step with the answer, and the
    `connected` introduction's "an empty graph" (§1's edgeless graph) became "a graph with no
    vertices". A targeted editor pass on the changes since §4's clean round 3 then found both
    Rosen sentences inexact (Rosen's graphs are never empty; his subgraphs drop vertices, §1's do
    not) and confirmed that P37 needs the relation between components and reachability: both
    sentences were rewritten as above, and P37 kept (the author, 2026-11-28).
28. 2026-11-28, **application problems**: the author found the subject almost all definitions and
    theorems ("between these 4 [sections] there are only 3-4 problems labeled as examples from the
    37 problems") and asked for example problems, "application problems where you use the concepts
    you just learned such as the mathlib library equivalent and use them to solve a problem which
    will be a proof", reviewed as the others were. Polya labels a problem `example` when its block
    has a `@given`, several targets, or only directives, or when it says `@kind example`; these
    carry `@kind example`. The author chose seven (§1 one, §2 one, §3 two, §4 three; the entries
    above), with a new given, the star network of §3. Two were restated at the build, since one
    tactic closed them (rule 16): Mathlib's `⊥` on two vertices (`not_connected_bot`) became the
    translation of §1's `emptyGraph`, and "`⊤` is connected" (`simp`) became "every two vertices of
    `⊤` are at most one step apart". Reviewed under `.lake/polya/reviews/graphtheory/vibeEx/`.
29. 2026-11-29, **trees, directed graphs, and the order of the last part**, after a comparison with
    undergraduate CS curricula (CS2013 *Graphs and Trees* and *Algorithms*, CS2023 MSF-Discrete and
    AL-Foundational, Berkeley CS70, Stanford CS103, UW CSE 311 and 373), which found trees in every
    core and absent from this plan: "add a trees section, leave out planarity, matching and
    hypercubes. If possible directed graphs should be merged into another section as a brief topic.
    Maybe have handshaking theorem proof as the final goal last section which is a long module
    proving lemmas which help to reach proof of handshaking theorem at the end." So:
    - **§8 Trees** is new, the last section of the first part (Rosen 11.1, 11.4): the student's
      `IsAcyclic`, `IsTree`, `IsSpanningTree`, two trees proved by a rank (`noCycle_of_rank`, a
      library lemma), rooted trees through §7's distance. Mathlib's trees (`Acyclic`) import its
      handshaking theorem, which §14 has the student prove, so they stay outside the fence.
    - **Directed graphs** are §8's last concept, brief: the student's one-field `Digraph`,
      in-neighborhoods, and the directed path as a rooted path oriented away from its root.
    - **Planarity, matching and hypercubes** stay out (decision 10 already omitted planarity).
      Algorithms (traversals, representations, weighted shortest paths, minimum spanning trees)
      stay out by decision 13, said in prose where they fit.
    - **The handshaking theorem stays the last section and the goal**, now one long module:
      §13 Finite Sums is merged into §14 as its first concept (S1–S4), before the lemmas P1–P13
      and the theorem.
    - **Renumbering**: §8–§12 became §9–§13, and §13 became §14's first concept; the subject keeps
      14 sections and grows from 113 problems to 126. The section numbers in decisions 1–28, in
      "Evidence", and in the entries' "(… before)" notes are those of their time.
30. 2026-11-30, **a capstone per section, and examples for thin concepts**. The author: "Try having
    a capstone example combining what you learned for each section", and add example problems
    "especially in smaller subsections" (§9's Euler trails had one problem), after gauging with
    student agents whether each section has enough. Four gauges (`.lake/polya/reviews/graphtheory/
    gauge/reports/`, one per group of sections, each solving the last problem of every concept
    blind; all passed) found thin: §1's adjacency, complete and empty graphs, subgraphs (one
    problem each, none applied); §3's neighborhoods (none concrete); §4's components and walks
    (one graph each); §5's two-colorings; §6–§8's concepts with one application; §9's Euler
    trails; §10's disjoint unions and pairs. So, built section by section from §9, each problem
    with its controls, the checks, a blind student solve and a per-problem vibe-rubric editor:
    - **a capstone** (`@kind example`) closing each of §1–§10: one concrete graph, network or set,
      one problem whose proof uses several of the section's concepts;
    - **one example** for each thin concept (about 18), concrete, never closed by one tactic.
    - **§10's capstone is §14's counting step** (the author: move it, rather than keep it in
      §14): the ordered pairs off the diagonal number `2 * #(above n)`. Correction at the build:
      §14's P7–P8 count `edges G` and its swaps, not `above n`, so they cannot cite it; they
      become its parallel on a graph (the help fades: §10 works the count once on all pairs,
      §14 repeats it on the adjacent ones), and §14 keeps its length.
    About 28 problems; published slugs are unchanged, the new ones are added after the problems
    they practise. **As built** (2026-12-01): 23 problems, 96 → 119. §1: `succ_adj_seven_iff`,
    `succ_graph_subgraphs`, `ring5_compl` (capstone); §2: `gap_two_in_mathlib` (capstone); §3:
    `card_neighborhood_star_leaf` (capstone; general in `n`, since `decide` closes a concrete
    neighborhood); §4: `star_component_eq`, `three_parts` (capstone); §5: `servers_colorable_two`,
    `exam_rings` (capstone); §6: `define_iso_pentagram`, `pentagram_not_is_bipartition` (capstone);
    §7: `cycle_two_dist_zero_three_le`, `cycle_two_dist_zero_two` (capstone); §8: `paw_spanning_tree`,
    `star_two_dist_leaf_leaf`, `routers_spanning_tree` (capstone), `dpath_root_no_in_neighbor`;
    §9: `star_two_not_is_eulerian`, `house_has_euler_trail`, `house_hamilton_not_euler` (capstone);
    §10: `card_range_eq_three_residues`, `image_swap_adj_pairs`, `card_off_diagonal` (capstone).
    Thin concepts left as they were: §1's complete and empty graphs (a separate example falls to
    `simp` with the definitions; the concept enters §1's capstone and `succ_graph_subgraphs`), §3's
    concrete neighborhoods (`decide` closes any once an instance is given). Each problem: the five
    one-tactic controls (all fail), graded alternatives, a blind haiku student, an isolated
    vibe-rubric editor (all 11/11 or 10/10 after edits); reviews in
    `.lake/polya/reviews/graphtheory/batch{5,67,8,9,10,14}/`.
31. 2026-12-01, **an example in every concept of §12–§14, checked before each is built**. The
    author: "ensure … at least one example per subsection if there are no examples and only
    definitions and theorems", then build, review with students, gauge the gaps, and add problems
    where a gap shows, repeating. An example applies the concept to a concrete graph or family; a
    concrete fact about a graph with its instance falls to `decide` (rule 16), so an example is
    stated for a family, or asks the student to build something. The review of the plan found:
    - **§12**: complete bipartite graphs (a definition and a general bipartition) and complements
      and regular graphs (four general theorems) have no example. Added: the four-cycle is the
      complete bipartite graph on 2 + 2 vertices, by an isomorphism the student builds (§6), and the
      capstone, the complement of `cycle n` is `n`-regular, for every `n`, from P7 and a new cycle
      problem, every vertex of `cycle n` has degree 2 (from P1's two neighbors).
    - **§13**: degree is an invariant (three general steps) has no example. Added, as the capstone:
      the star is not the path graph, by the student's own invariant (§6 took Mathlib's).
    - **§14**: indicators (one problem) and edges as pairs (two definitions and a general fact) are
      thin. Added: a concrete indicator count (the multiples of 3 below `n`, through §10's
      `mod3Below`), and the edges of `star n` number `n + 1`. No capstone: the author (2026-12-01)
      — the section's problems are lemmas building up to the handshaking theorem, which is its end.

## The prompts that produced this plan

> /polya-subject

Answers to the session's questions, 2026-11-14:

> Where should the content project's history live? — Own repo (Recommended)

> How much Lean should the first section assume they already know? — Knows basic Lean
> (Recommended)

> How should a graph be encoded? — I want to use **Option 1: Define, then SimpleGraph**, with
> strict adherence to Rule 17 of the Polya authoring guidelines.
>
> Students should first learn what a graph is and define their own graph structure in Lean.
> They should then complete introductory exercises using their own definition to understand
> vertices, edges, adjacency, symmetry, and looplessness. Only after developing this
> foundational understanding should they be introduced to Mathlib's `SimpleGraph`, with a clear
> explanation of how the two representations correspond.
>
> Keep the curriculum beginner-friendly and prioritize topics that Mathlib already supports to
> avoid unnecessary implementation complexity. Skip topics such as directed graphs and
> multigraphs if they require complicated representations or cannot be supported by
> meaningful, beginner-friendly Lean exercises. **Every concept included must have practical
> exercises that reinforce mathematical understanding rather than merely testing knowledge of
> Mathlib.**

> Which parts of Rosen's Chapter 10 should the subject cover? — Cover Sections 10.1–10.4 of
> Rosen's Chapter 10 thoroughly, while keeping the exercises beginner-friendly and following
> Rule 17 strictly.
>
> For the remaining sections:
>
> 10.5 (Euler and Hamilton Paths): Cover introductory concepts and fundamental properties
> supported by Mathlib.
>
> 10.6 (Shortest-Path Problems): Focus on unweighted shortest paths. Skip advanced algorithms
> requiring substantial additional implementation.
>
> 10.7 (Planar Graphs): Skip if meaningful Lean exercises require complicated infrastructure.
>
> 10.8 (Graph Coloring): Cover fundamental concepts and elementary proofs supported by Mathlib.

Answers to the plan's open decisions, 2026-11-14:

> Where should the @goal sit? — The goal should be §8 so graph coloring is extra credit

> What type should the vertices of the example graphs have? — Fin n (Recommended)

> Should the student prove the handshaking theorem? — Have students prove the Handshaking
> Theorem using a scaffolded double-counting argument rather than induction on edges. Strictly
> respect the provided assumed knowledge: any new Lean tactic, syntax, mathematical structure,
> or Mathlib concept required for the proof must be introduced and practiced through earlier
> lessons and exercises.
>
> In particular, introduce calc, finite sums, cardinality, and any necessary counting lemmas
> before the theorem. Do not simply invoke Mathlib's existing Handshaking Theorem or provide
> helper lemmas that effectively prove the entire result for students.
>
> Prioritize mathematical understanding and manageable proof complexity. If a genuine student
> proof requires too much additional infrastructure, explain that limitation and propose a
> simpler intermediate theorem before including the full result.

> What should change about the titles? — Change the repository title in about.yaml from "My
> Content" to "polya-graphtheory" and retain its Graph Theory description. Keep the publisher
> URL in @reference, but add a complete citation specifying Chapter 10 of the eighth edition of
> Kenneth H. Rosen's Discrete Mathematics and Its Applications (2019). Do not modify the subject
> title (@title), which should remain "Graph Theory".

The first review of the draft, 2026-11-14:

> Review and revise `plans/GRAPHTHEORY_PLAN.md` before I approve it. Read the actual
> `authoring.md`, the `/polya-subject` instructions, `plans/STUDENT_BACKGROUND.md`, and
> `STYLE.md` first.
>
> You may update the planning documents to address the concerns below. Do not commit anything
> or begin implementing course sections. Preserve my recorded decisions unless a change is
> necessary; flag any such change for my review.
>
> Distinguish actual authoring requirements from your pedagogical recommendations. Cite the
> relevant rule or workflow passage when claiming that something is required.
>
> 1. **Verify the planning and approval workflow.** Explain exactly what constitutes plan
> approval, what happens after the approval commit, where section-level approval occurs, and
> when I must solve problems in the app. Check these against the actual instructions rather than
> relying on your previous summary. State what must be settled before the plan is ready for
> approval.
>
> 2. **Correct inconsistencies.** Update every chapter-to-section reference to the current
> 12-section sequence. Preserve Distance as the required endpoint and Coloring as extra credit.
> Keep `polya-graphtheory` as the repository title and `Graph Theory` as the subject title.
> Preserve the publisher URL alongside the complete citation for Chapter 10 of Kenneth H.
> Rosen's *Discrete Mathematics and Its Applications*, eighth edition, 2019. Correct the
> statement that the course teaches only graph-specific Lean, since it also teaches general
> counting and summation. Reconcile exercise counts with the actual tasks.
>
> 3. **Audit Rule 17 throughout the course.** Check the exact rule, especially the progression
> from students' own definitions to Mathlib representations. Preserve the initial
> student-defined `Graph`, meaningful exercises using it, and the subsequent `SimpleGraph`
> handoff. For each later handoff, specify what students define, what they prove about the
> correspondence, and what is supplied.
>
> Do not artificially lengthen a definitional proof merely to avoid `rfl`. Where a
> correspondence is trivial, explain it and pair it with a meaningful application, such as
> transferring a previously proved graph property.
>
> Check the bipartition correspondence carefully: Mathlib's `IsBipartiteWith` may leave isolated
> vertices outside both parts, whereas a student-defined partition may cover every vertex. State
> the exact relationship rather than assuming equivalence for fixed parts.
>
> 4. **Make prerequisite preparation explicit.** Treat my original assumed-knowledge list as
> authoritative. Identify every additional tactic, syntax form, type, mathematical concept, and
> library interface used by the proposed exercises.
>
> Record where each is introduced, practiced, and first required independently. In particular,
> audit `Fin`, `Set` versus `Finset`, products and `Prod.swap`, injectivity, order case
> analysis, `Fintype`, decidability and instance assumptions, indicators, finite sums, `calc`,
> walk constructors, reachability's existence packaging, and `fin_cases`.
>
> Both `Prod.swap` and order trichotomy need preparation before the handshaking partition
> argument if both are used. An explanation at first use does not replace the earlier practice I
> requested for that proof. Clarify domains and codomains in examples such as mapping even
> numbers by `+ 1`.
>
> 5. **Make the handshaking sequence reviewable.** Retain a scaffolded student double-counting
> proof if it is manageable with these prerequisites. Show the proposed exercise statements and
> concise reference-proof outlines. Identify supplied general counting tools separately from
> graph-specific facts students must prove.
>
> Students should perform the substantive work: define adjacent ordered pairs and ordered
> representatives of edges, count by vertices, partition by orientation, prove disjointness,
> justify the swap correspondence, and combine the counts.
>
> Explain why the order chooses one representative per undirected edge. Prefer `Fin n` initially
> if general typeclass assumptions add unnecessary burden. Use `2 * edgeCount = n * k` as the
> primary regular-graph consequence; make division a separately justified extension.
>
> Replace "it compiles, therefore it fits" with separate assessments of technical feasibility and
> beginner suitability. If the proof still needs excessive infrastructure, propose a simpler
> intermediate result for my decision.
>
> 6. **Improve exercise quality and control workload.** For each concept, identify its learning
> outcome, meaningful student task, supplied facts, and anticipated difficulty. Distinguish
> worked explanations, warm-ups, and substantive exercises.
>
> Do not treat banning `decide` or making a proof longer as sufficient evidence of mathematical
> value. Revise weak computational exercises to require a useful characterization,
> construction, or argument. Recount the total workload and explain where added preparation
> replaces or subdivides existing tasks.
>
> 7. **Resolve scope and representation gaps.**
> - Special graphs: specify the progression and arithmetic support for general cycle proofs;
> reconcile complete bipartite vertex types with my `Fin n` preference.
> - Isomorphism: include a nontrivial relabeling and a valid non-isomorphism argument using an
> invariant. Different degrees at the same vertex label are insufficient.
> - Connectivity: include modest component exercises or explicitly flag the reduced coverage
> against my request to cover Rosen 10.1–10.4 thoroughly.
> - Euler/Hamilton: distinguish trails, closed circuits, paths, and cycles; specify exact
> hypotheses and which substantial results are supplied.
> - Distance: make the endpoint a meaningful shortest-distance argument using a walk, an upper
> bound, and exclusion of shorter possibilities. Explain unreachable pairs and the hypotheses
> needed for metric-like properties.
> - Coloring: separate constructing a coloring from proving that fewer colors cannot suffice.
>
> 8. **Provide reproducible feasibility evidence.** Identify the pinned Lean/Mathlib version,
> exact relevant imports, and locations of existing probes. Check difficult claims against the
> actual student exercise context where possible. Distinguish completed checks from proposed
> checks.
>
> Verify the handshaking import restriction before its proof and document the policy on
> exposing Mathlib's theorem afterward. Do not infer effective isolation solely from one theorem
> name being unavailable.
>
> Return the revised planning documents, a concise explanation of substantive changes, any
> remaining decisions requiring my input, and an accurate checklist of what I should review
> before committing. Stop at the plan approval gate.

The second review, 2026-11-14:

> Please revise the Graph Theory plan once more before approval. Read the actual authoring
> guidance and `/polya-subject` workflow, preserve my recorded decisions except where updated
> below, and distinguish requirements from recommendations.
>
> **Beginner-friendly scope**
> Prioritize understanding the selected foundations over exhaustive Rosen coverage. Omit
> secondary theorems if their mathematics or Lean formalization requires substantial machinery,
> lengthy proofs, or several extra lessons. Brief contextual mentions are enough; omitted topics
> do not need detailed prose treatment.
>
> Keep the core sequence through unweighted Distance, with Coloring as extra credit. Retain the
> scaffolded student proof of handshaking unless it proves unsuitable; propose a simpler
> alternative for my approval if necessary.
>
> **Answers to decisions 9–11**
> - **9 — Walks:** My preference remains Rule 17 compliance, but avoid expanding this into a
> course on inductive types and recursion. Check whether the actual rule permits using Mathlib's
> `Walk` directly. If it does, use it with clear introductory exercises. Otherwise, show the
> smallest student-definition-and-handoff sequence and its cost. If that cost is excessive,
> propose a clearly identified exception for my approval. Assess path, trail, and cycle
> predicates separately.
> - **10 — Rosen coverage:** Omit matrix methods, the converse Euler theorem, and Dirac/Ore from
> required exercises. Include the odd-degree corollary, cut vertices, bridges, or additional
> invariants only if they yield short, useful exercises using existing tools. Do not add
> infrastructure merely to retain them. Update "thorough coverage" to mean thorough treatment of
> the selected foundations.
> - **11 — App testing:** I accept author-controlled private draft publishing in principle. First
> verify that it supports uncommitted drafts, remains private unless shared, and explain how
> repeat publishing affects the subject and saved progress. Distinguish testing publication,
> section approval, and final sharing. Do not publish for me.
>
> **Remaining corrections**
> - Distinguish Git tracking/staging from committing: `git ls-files` alone does not prove
> approval by commit. Verify the actual state-script behavior and the empty `Graphs.lean` issue.
> - Reconcile the shared import environment with the claim that `GraphLemmas` becomes available
> only in §9. Audit the complete environment, including helper dependencies.
> - Fix the handshaking fallback: its parity conclusion needs an independent proof if the main
> counting argument is removed.
> - Correct prerequisite ordering and provide practice before difficult uses, especially double
> sums, walk operations, and `classical`. Distinguish worked examples from independent
> exercises.
> - Keep compilation claims separate from beginner suitability. Update exercise counts, coverage,
> testing gates, and open decisions.
>
> **Protect the parent repository**
> Before any staging or committing, perform read-only checks confirming that `my-content` has its
> own independent Git repository. Show both repositories' status and identify exactly which files
> the eventual approval commit would contain.
>
> You may revise the planning documents in `my-content`. Do not stage, commit, push, publish,
> implement course sections, or modify the parent repository or its Git configuration. Do not use
> `git add -A`.
>
> Return the revised plan, a concise explanation of changes, and only the decisions still
> requiring my input. Stop at the plan approval gate.

The scope and the placeholder, 2026-11-14:

> I have decided to keep the current topic scope. The course is loosely based on Rosen, and I do
> not want to add BFS, adjacency representations, algorithms, or other topics at this stage.
>
> This supersedes my earlier request to expand the CS-oriented coverage. Use accessible
> CS-related examples within existing topics where helpful, without adding prerequisites or
> implementation complexity. Keep beginner suitability as the priority.
>
> Preserve Distance as the required endpoint and Coloring as extra credit. Do not restructure the
> course merely to accommodate the additions I am now declining.
>
> Keep the empty `Graphs.lean` and its import locally for now, with the placeholder untracked and
> excluded from the plan approval commit. Before approval, verify the repository boundary and
> proposed commit contents, including whether any committed code would import an excluded file.
>
> Update the decision log accordingly and identify only genuine remaining approval issues. Do not
> stage, commit, delete the placeholder, publish, or modify the parent repository.

The revision for a computer science undergraduate, 2026-11-24:

> Use the installed polya-subject and polya-author skills to review and revise GRAPHTHEORY_PLAN.md so the required sequence prioritizes graph-theory foundations most useful to an undergraduate computer science student.
>
> This is a revision of an existing subject. The first module, Definitions (§1), has already been implemented. Preserve its content, exercises, names, slugs, and recorded completion status.
>
> WORKFLOW AND SCOPE
>
> Locate and read the actual SKILL.md files for the relevant Polya skills and their references applicable to revising an existing plan. Also read:
> - The project’s AGENTS.md.
> - Polya’s authoring guidance.
> - STYLE.md.
> - STUDENT_BACKGROUND.md.
> - GRAPHTHEORY_PLAN.md.
> - Existing implementation files and validation evidence where necessary to understand dependencies.
>
> Follow the applicable Polya planning and authoring workflow. Distinguish mandatory requirements from pedagogical recommendations. If a requested change conflicts with an actual requirement, explain the conflict and propose a compliant alternative.
>
> Make changes only to GRAPHTHEORY_PLAN.md. Do not modify Lean source files, implement additional modules, or alter the completed first module. Do not stage, commit, push, or publish. End with the revised plan ready for my review.
>
> GUIDING PRINCIPLES
>
> - Preserve “Define, then SimpleGraph”: students first define their own Graph, complete meaningful exercises using it, and then receive an explicit handoff to Mathlib’s SimpleGraph.
> - Follow Polya’s authoring requirements, especially Rule 17, prerequisite preparation, and exercise quality.
> - Assume only the knowledge specified in STUDENT_BACKGROUND.md. Teach and provide practice with additional Lean syntax, tactics, structures, and library interfaces before requiring their independent use.
> - Prioritize mathematical understanding and beginner suitability over exhaustive coverage or formalization complexity.
> - Keep Distance as the final required goal.
> - Do not add BFS, DFS, directed-graph implementations, adjacency-list or matrix representations, weighted algorithms, or other new topics during this revision.
> - Use accessible CS-related examples within the selected topics when they clarify the mathematics without introducing substantial prerequisites.
>
> PROPOSED REQUIRED SEQUENCE
>
> Revise the plan toward this sequence:
> 1. Completed Definitions — unchanged.
> 2. SimpleGraph handoff.
> 3. Basic neighborhoods and degree.
> 4. Walks, paths, reachability, connectivity, and components.
> 5. Bipartite graphs and basic two-coloring.
> 6. Basic isomorphism.
> 7. Unweighted distance and shortest walks — the required endpoint.
>
> Use this as the intended pedagogical order, but check the actual exercise dependencies before finalizing it. Explain any necessary adjustment.
>
> SPECIFIC CURRICULUM CHANGES
>
> 1. Preserve the completed first module.
>    Keep all existing exercises, including its complement exercises. Distinguish these completed exercises from later complement-degree and regularity results that can become optional.
>
> 2. Keep the SimpleGraph handoff immediately afterward.
>    Preserve the correspondence with the student’s Graph and meaningful uses of that correspondence. Avoid making library-interface details the main learning objective.
>
> 3. Reduce the preparation before basic Degree.
>    Introduce only the finite-set tools needed to define and count neighbors. Relocate the remaining finite-set, counting, and finite-sum preparation alongside the later proofs that require it. Do not remove preparation that a retained required exercise genuinely needs.
>
> 4. Move Connectivity substantially earlier.
>    Students should encounter walks, reachability, connectedness, and components before the complete handshaking development, lengthy general graph-family proofs, or detailed isomorphism proofs.
>    Move the basic walk/path/trail/cycle vocabulary currently introduced with Euler/Hamilton into the appropriate earlier module.
>
> 5. Combine basic Bipartite Graphs and Two-Coloring into required material.
>    Include constructing a bipartition, its equivalence with a proper two-coloring, and a small odd-cycle obstruction.
>    Preserve the necessary student definitions and Mathlib handoffs.
>    Avoid making lengthy general cycle-encoding proofs prerequisites for these ideas.
>    Keep further coloring results optional.
>
> 6. Keep a compact required Isomorphism module.
>    Retain a nontrivial relabeling exercise and a meaningful non-isomorphism argument using an invariant.
>    Explain that matching basic invariants does not establish isomorphism.
>    Make the full general degree-preservation proof optional, explicitly identifying and explaining any invariant fact supplied to support the required exercises.
>
> 7. Separate the handshaking concept from its full formal proof.
>    Keep the theorem’s mathematical meaning and double-counting explanation in the core.
>    Move the complete student-written Lean proof and its substantial counting prerequisites into an optional proof workshop.
>    Preserve the substantive student reasoning in that workshop, including the necessary counting, partition, disjointness, and correspondence arguments.
>
> 8. Make specialized developments optional.
>    Place Euler/Hamilton, lengthy general graph-family proofs, further isomorphism proofs, and further coloring beyond the required core.
>    Do not automatically add currently omitted topics merely because they could be optional.
>
> 9. Preserve Distance as the required endpoint.
>    Emphasize constructing a route to establish an upper bound and ruling out shorter routes to establish a lower bound.
>    Explain the library’s convention for unreachable pairs and the hypotheses needed for distance properties, but do not let convention-specific exercises dominate the module.
>
> These instructions supersede earlier decisions requiring the full formal handshaking proof in the core, placing all coloring after the goal, and requiring Euler/Hamilton before Distance. Record these revisions explicitly in the decision log while preserving accurate historical context.
>
> DECOMPOSING SUBSTANTIAL PROOFS
>
> Whenever a theorem’s proof is too substantial for one beginner exercise, split the argument into smaller lemmas that students prove as separate exercises, followed by a final exercise assembling those results.
>
> Treat a reference proof exceeding roughly 30 lines as a signal to review its size, not a strict cutoff. Also consider conceptual difficulty, unfamiliar prerequisites, and bookkeeping: a shorter proof may still need decomposition.
>
> Each intermediate lemma should:
> - Represent a meaningful mathematical step with a clear learning objective.
> - Have manageable proof complexity for the assumed student background.
> - Depend only on previously introduced material and established results.
> - Follow Polya’s requirements for exercise quality and scaffolding.
>
> Students must perform the substantive reasoning in these intermediate exercises. Do not supply helper lemmas that effectively prove the theorem for them.
>
> Avoid artificial subdivisions that merely isolate individual tactics or trivial steps. Use Polya’s actual mechanisms for making earlier exercise results available later.
>
> The final exercise should meaningfully combine the established lemmas. If the assembly is trivial under Polya’s exercise-quality rules, explain it in prose instead.
>
> Apply this review throughout the planned required and optional modules, while preserving the already implemented first module. For each substantial theorem, identify its proposed lemma sequence, dependencies, and final assembly.
>
> DEPENDENCY AND CONSISTENCY AUDIT
>
> Before finalizing:
> - Audit exercise-level dependencies. Required exercises must not depend on optional exercises.
> - Move necessary definitions, running examples, helpers, and Lean prerequisites with their dependent exercises.
> - Ensure each new device is introduced and practiced before independent use.
> - Verify how Polya represents optional material and how the goal affects recommendations. Do not assume placement alone makes a module optional.
> - Check student-definition and library-handoff requirements throughout the revised sequence.
> - Explain terminology differences between Rosen and the course, particularly “path,” “simple path,” “trail,” and “walk.”
> - Update section numbering, coverage tables, prerequisite ledgers, workload counts, goal placement, planned validation points, and decision references consistently.
> - Preserve accurate historical “As built” information for the completed module.
> - Distinguish previously compiled exercises from newly proposed or reordered material. Existing compilation evidence does not establish that the revised student contexts or prerequisite sequence have been validated.
> - Do not claim a proposed exercise is beginner-friendly merely because its reference proof compiles.
>
> DELIVERABLES
>
> Return:
> 1. The revised GRAPHTHEORY_PLAN.md.
> 2. A concise explanation of the substantive changes.
> 3. The resulting required sequence and optional modules.
> 4. A summary of substantial proofs decomposed into lemma exercises.
> 5. Any unresolved dependency, feasibility, or Polya-compliance issues.
>
> Complete the authorized planning work and stop with the revised plan ready for my review.
>
> Ask for my permission as needed

The trees section, 2026-11-29:

> As we had previously discussed, I want this polya tutorial to be a graph theory tutorial influenced by the material in rosen for computer scientists rather than mathematicians. What this means is that I want the first few modules to focus on topics that are most relevant to a student studying computer science rather than mathematics. Look through GRAPHTHEORY_PLAN.md and review the current plan. Look through past University Undergraduate CS Curricula and see the amount of graph theory they learn. Compare our current plan and what has been currently achieved by the current state of the polya tutorial (What has been published so far) to the expected knowledge after taking an undergraduate cs graph theory courses and report the following: what topics must be covered and what topics have been and have not been covered and which section they will be covered in. I want to gauge how much at minimum effort I have to put in.

> add a trees section, leave out planarity, matching and hypercubes. If possible directed graphs should be merged into another section as a brief topic. Maybe have handshaking theorem proof as the final goal last section which is a long module proving lemmas which help to reach proof of handshaking theorem at the end. Use this decisions to update plan accordingly and tell me what has changed.
