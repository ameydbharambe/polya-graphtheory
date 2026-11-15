# Graph Theory: the plan

The subject `graphtheory` (`MyContent/GraphTheory.lean`), titled "Graph Theory", in the
repository titled `polya-graphtheory`.

**How this plan marks its claims.** **[R]** is a requirement of the authoring rules, the tools or
the process, with its source: polya-author's `SKILL.md` (rules 1–17) and `reference/*.md`, the
author's guide `polya/docs/authoring.md` in polya-publisher ("guide §N"), polya-subject's
`SKILL.md` and `reference/*.md`, or the tools' code. **[P]** is this plan's recommendation, which
the author may overrule without breaking a rule. **Compiled** means checked by a file under
`plans/probes/`; **proposed** means not yet checked. Whether a compiled exercise suits a beginner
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
- **Section approval** [R: SKILL.md gate 2; section.md step 12] is the author's commit of that
  section, after its summary. The agent commits only when told to in that session.
- **Testing in the app** [R: SKILL.md gate 3; section.md step 12]: the first section that uses a
  running example's encoding names three of its problems for the author to solve in the app
  before that section's commit: §1, §5, §6, §7 and §9 here. How (decision 11, settled): the
  author publishes the subject privately, as it stands. Verified, by reading the guide and the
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

A first course in graph theory on simple graphs: what a graph is, degree and the handshaking
theorem, the standard families, isomorphism, walks and connectivity, Euler and Hamilton paths,
and distance, with coloring as extra credit. "Thorough" (decision 4) means the selected
foundations treated thoroughly, not every result of Rosen's chapter: a topic whose mathematics
or Lean needs substantial machinery, long proofs or extra lessons is left out, with at most a
sentence where it would naturally arise (decision 10). It is this library's first subject.

## Who the student is

A student who knows basic Lean and no graph theory (decision 2). `plans/STUDENT_BACKGROUND.md`'s
**Assumed** list is authoritative; everything else a problem uses is taught before it is needed
[R: rule 14]. Besides the Lean particular to graphs, the subject teaches general Lean the
background does not hold: finite sets, cardinality, finite sums and double sums, indicator sums,
`calc`, pairs and `Prod.swap`, order case analysis on `Fin n`, `by_cases`, `fin_cases`, and the
rest of the **Prerequisite ledger**.

## The source

Kenneth H. Rosen, *Discrete Mathematics and Its Applications*, 8th ed. (McGraw-Hill, 2019),
Chapter 10, Graphs, as a syllabus only [R: polya-author, "Sources and licenses"]. The subject's
`@reference` line carries the citation and the publisher's URL (decision 8).

| Rosen | topic | here |
|---|---|---|
| 10.1 | graphs and graph models | §1 (the student's `Graph`), §2 (Mathlib's `SimpleGraph`); multigraphs and directed graphs mentioned only |
| 10.2 | neighbours, degree | §5 |
| 10.2 | the handshaking theorem, regular graphs | §6, prepared by §3 and §4 |
| 10.2 | K_n, C_n, K_{m,n}, bipartite graphs | §7; K_n's degrees in §5 |
| 10.2 | subgraphs, complements | §1, §5 |
| 10.3 | isomorphism, invariants | §8 |
| 10.4 | walks, connectedness, components | §9 |
| 10.5 | Euler and Hamilton paths | §10 |
| 10.6 | distance, unweighted | §11, the goal (decision 5) |
| 10.8 | coloring | §12, extra credit (decision 5) |
| omitted | representations and matrices (10.3), counting walks (10.4), cut vertices and bridges (10.4), the odd-degree corollary (10.2), the converse Euler theorem and Dirac/Ore (10.5), weighted shortest paths (10.6), planarity (10.7) | decisions 4 and 10 |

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
annotations. It holds one lemma, `reachable_closed` (§9), with a docstring, and imports only
`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`. It is written in §1's build, so that
every section carries the same imports from the start [P]; adding it only at §9 would mean either
§1–§8 carrying different imports from §9–§12, against the guide's sentence, or reopening eight
committed sections. Being in the environment from §1 is harmless: the student meets a library
name only in a statement, in hover, and in the Tools tab, which lists what the section's
solutions use [R: guide §3, "The library"], and nothing before §9 uses it. Publish checks it for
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
loads `DegreeSum` (compiled, module by module). Policy: **no section and no library module ever
imports `Bipartite` or `DegreeSum`**, so the theorem stays out before §6 and after it. The
parity-of-sums lemma behind Rosen's odd-degree corollary
(`Mathlib.Algebra.BigOperators.Ring.Nat`) is not loaded either, which is why that corollary is
omitted (decision 10).

## Running examples and their encodings

Compiled in `plans/probes/Course.lean`. The cost is what the student touches per problem.

| example | encoding | first used | cost to the student |
|---|---|---|---|
| the successor graph | the student's `Graph ℕ`, `m + 1 = n ∨ n + 1 = m` | §1 | `omega` |
| the student's `Graph` | `structure Graph (V : Type)` with `Adj`, `symm`, `loopless` | §1 | none beyond the structure |
| small graphs on `Fin n` | `path4 : Graph (Fin 4)` over `.val`; `P4 := path4.toSimpleGraph` from §5 | §1; as `SimpleGraph` §5 | `.val`, `Fin.ext_iff`; a `DecidableRel` instance, given, for `decide` |
| edges as ordered pairs | `edges G` = adjacent pairs `(u, v)` with `u < v`, on `Fin n` | §6 | `Prod.swap`, membership bookkeeping |
| the cycle `C_{n+3}` | `cycle n : SimpleGraph (Fin (n + 3))`: the path `0 … n+2` and the edge from `n+2` back to `0` | §7 | `omega`; case split on the vertex |
| walks | Mathlib's `G.Walk u v`; each step's adjacency written with its type, `(by decide : P4.Adj 0 1)` | §9 | the ascription; `⟨w⟩` for reachability |

Gate 3 falls on the first section of each: §1, §5, §6, §7, §9.

Encodings rejected [P]: a cycle's adjacency by `%` (`omega` cannot reason about `%` by a
variable); `K_{m,n}` on `Fin m ⊕ Fin n` (sum types are new Lean for no mathematics; decision 6
prefers `Fin`); a general `[Fintype V] [LinearOrder V]` in §6 (three instance arguments in the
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
| graph (§1–§2) | `Graph` (structure), `complete`, `empty`, `Graph.Le`, `Graph.compl` | `toSimpleGraph`, `toGraph` (definitions); a graph is determined by its adjacency. Round trips, `compl ↦ ᶜ`, `complete ↦ ⊤`, `empty ↦ ⊥`, `Le ↦ ≤` hold by `rfl`: shown in prose | `SimpleGraph`, `⊤ ⊥ ᶜ ≤`, `Adj.symm`, `Adj.ne` | yes, from §5; the first transfer of a §1 theorem is `(toGraph G).ne_of_adj`, in §5 P3 and §6 P3 |
| degree (§5) [P: a definition, not a structure] | `deg G v := #(univ.filter (G.Adj v))` | `deg_eq_degree` | `neighborFinset_eq_filter`, `card_neighborFinset_eq_degree` | yes |
| edges (§6) | `pairs G`, `edges G` | none: Mathlib's `edgeFinset` is never used | — | no |
| bipartite (§7) | `IsBipartition G P` | §12 P4–P5: 2-colorable ⇒ a bipartition; a bipartition with decidable sides ⇒ 2-colorable | `Colorable`, `Coloring.mk` | as `Colorable 2`, in §12 |
| isomorphism (§8) | `structure Iso G H` | none: Mathlib's `≃g` is never used | — | no |
| walk (§9) | — (see below) | — | `Walk`, `nil`, `cons`, `reverse`, `append`, `length`, `getVert`, `Reachable`, `Connected` | yes |
| trail, path, circuit, cycle (§10) | — (see below) | — | the predicates, `isTrail_def`, `isCycle_def` | yes |
| coloring (§12) | `IsProperColoring G k c` | `toColoring` | `Coloring.mk`, `Colorable` | yes |

**Walks** (decision 9). The rule's subject is *a structure*, and its examples, a topology, a group,
a homomorphism, are structures: data with axioms. Mathlib's `G.Walk u v` is not a structure but an
inductive type, a list of steps; so on the rule's words it does not require a student definition,
and §9 uses Mathlib's `Walk` directly, opening with exercises that build, reverse and join walks.
This is a reading of the rule, not an exception to it. For the record, the smallest student
definition and handoff, should the author read the rule more widely: a warm-up on recursion over
`ℕ`, the walk as an `inductive` (Polya poses an `inductive` as a problem: the student gets its head
with an empty `where`, tags.md), its length by recursion, and `toWalk` by recursion: about four
problems and two new pieces of Lean (`inductive` families, recursion), neither in the background.

**Trails, paths, circuits, cycles**, assessed separately. Mathlib writes each as a `structure` of
type `Prop`, so they are structures in Lean's sense, but properties of a walk rather than
structures the subject teaches in the rule's sense; §10 explains them and poses no problem whose
answer is one of them except the Hamilton cycle, which unfolds `isCycle_def` and `isTrail_def`.
- *Path* (no repeated vertex, `p.support.Nodup`): the cheapest to define, one problem plus
  `support` and `List.Nodup`. Not defined [P]: no exercise needs it, since the Hamilton problems use
  `IsHamiltonian`, which counts each vertex once.
- *Trail* (no repeated edge, `p.edges.Nodup`): a student definition needs `Sym2`, the unordered
  pairs §6 avoids. Mathlib's is used.
- *Circuit*, *cycle*: defined from trails, so the same; Mathlib's are used through `isCycle_def`.

**Bipartitions, exactly.** Mathlib's `G.IsBipartiteWith s t`: `s` and `t` disjoint, every edge
with one end in each; a vertex may lie in neither. The student's `IsBipartition G P`: every vertex
has a side, every edge crosses. Compiled (`plans/probes/Bipartition.lean`, which imports
`Bipartite` for this alone, outside the fence): `IsBipartition G P → IsBipartiteWith {v | P v}
{v | ¬ P v}`; `IsBipartiteWith s t → IsBipartition G (· ∈ s)`, whose other side is the complement
of `s`, not `t`; and for fixed parts the converse fails (`⊥` on one vertex with `∅` and `∅`). The
student never meets `IsBipartiteWith`; the handoff is to `Colorable 2`, in §12.

## Prerequisite ledger

Everything a reference uses beyond `STUDENT_BACKGROUND.md`'s **Assumed** list [R: rule 14]. The
columns: **shown**, a worked example in a problem's prose, the device on a parallel case [R: rule
15]; **practised**, an exercise whose prose names the device; **required**, the first exercise
whose prose does not. Pn is the section's nth problem below. A row whose practice comes after its
first required use is a defect; there are none. Each row is checked again against the Lean at the
section's step 5 [R: section.md].

| item | shown | practised | required |
|---|---|---|---|
| `structure`, `where` instances, implicit field binders | §1 P2 | §1 P3, P5, P7–P8 | §1 P11; §8 P1 |
| `Fin n`, `.val`, numerals in `Fin n`, `omega` over `.val` | §1 P5 (P3's formula, on `Fin 4`) | §1 P6 | §3 P10 |
| `Fin.ext_iff` | §1 P6 | §1 P6 | §7 P2 |
| `by_cases` | §1 P12 | §5 P3 | §7 P2 |
| `cases` on a structure, `subst`, `congrArg` | §2 P3 | §2 P3 | — |
| `SimpleGraph`, `⊤ ⊥ ᶜ ≤`, the `Std.Symm`/`Std.Irrefl` fields | §2 P1 | §2 P2 | §7 P1 |
| `h.symm`, `h.ne` for `G.Adj` | §2 P2 | §5 P3 | §6 P3 |
| `Finset`, `range`, `univ`, `filter`, `mem_filter`, `mem_range` | §3 P1 | §3 P3, P5 | §5 P1 |
| `ext` on finite sets (shown on `filter` first), `rintro` with `rfl` | §3 P3 | §3 P5, P8 | §3 P11 |
| `image`, `mem_image`, `refine` with `?_` | §3 P3 | §3 P5, P8 | §6 P4 |
| `Function.Injective` | §3 P2 | §3 P4 | §8 P3 |
| `#s`, `card_range`, `card_univ`, `Fintype.card_fin` | §3 P4 | §3 P7 | §5 P3 |
| `card_image_of_injective` | §3 P4 | §3 P9 | §6 P6; §8 P4 |
| `Disjoint`, `disjoint_left` | §3 P6 | §3 P7 | §6 P7 |
| `card_union_of_disjoint`, `mem_union` | §3 P7 | §4 P1 | §6 P8 |
| pairs `V × V`, `.1`/`.2`, `Prod.mk.injEq`, `Prod.swap`, `Prod.swap_prod_mk`, `Prod.swap_injective` | §3 P8 | §3 P9, P11 | §6 P4 |
| order case split: from `a ≠ b`, `obtain h \| h : a < b ∨ b < a := by omega` | §3 P10 | §3 P11 | §6 P3 |
| `Or.inl`, `Or.inr` as terms | §3 P10 | §3 P11 | §6 P3 |
| `calc` | §4 P1 | §4 P4 | §6 P5 |
| `∑` over a `Finset` and over `Fin n`; `if … then 1 else 0`; `card_filter` | §4 P2 | §4 P4 | §6 P5 |
| double sums: `Fintype.sum_prod_type` | §4 P3 | §4 P4 | §6 P5 |
| `congr 1` and `ext` under a sum | §4 P4 | §4 P4 | §6 P5 |
| sums of a constant (`simp [h]`) | §4, prose (closes by `simp`: never a problem) | §6 P10 | — |
| `[DecidableRel G.Adj]` arguments; a given `instance` for a concrete graph | §5, prose | §5 P1–P2 | §6 P1 |
| `decide` for a fact about named vertices | §5, prose (degrees of `P4`) | §8 P2 | §8 P5 |
| `neighborFinset_eq_filter`, `card_neighborFinset_eq_degree` | §5 P2 | §5 P2 | used only through `deg_eq_degree` |
| `compl_adj`, `mem_erase`, `card_erase_of_mem` | §5, prose (degrees in `⊤`, worked) | §5 P3 | — |
| `Even` | §6 P9 | §6 P9 | §10 P3 |
| `Walk.nil`, `Walk.cons`, type ascriptions | §9 P1 | §9 P1 | §9 P5 |
| `Reachable` as `Nonempty (Walk …)`: `⟨w⟩`, `obtain ⟨w⟩` | §9 P1 | §9 P2 | §11 P2 |
| `Walk.reverse` | §9 P2 | §9 P2 | §9 P5 |
| `Walk.append`, `length_append` | §9 P3 | §9 P3 | §11 P2 |
| `Reachable.refl`, `.symm`, `.trans` (supplied) | §9 P5, prose | §9 P5 | — |
| `getVert`, `getVert_zero`, `adj_getVert_succ`; `revert`, `generalize`, then `decide` over a vertex | §9 P4 | §9 P4 | §11 P4 (the goal) |
| `fin_cases` | §9 P5 (on walks built in P1–P2) | §10 P1 | §10 P2 |
| `reachable_closed` (library module) | §9 P6 (prose, docstring) | §9 P6 | §9 P8 |
| `connectedComponentMk`, `ConnectedComponent.eq` | §9 P7 | §9 P7 | §9 P8 |
| `IsTrail`, `IsPath`, `IsCircuit`, `IsCycle`, `isCycle_def`, `isTrail_def` | §10, prose | §10 P2 | — |
| `IsHamiltonian`, `IsHamiltonianCycle` | §10 P1 | §10 P1, P2 | — |
| `IsEulerian`, `even_degree_iff`, `card_filter_odd_degree` (supplied) | §10, prose | §10 P3 | §10 P4 |
| `dist` and its supplied lemmas | §11, prose | §11 P1–P3 | §11 P4 |
| `Colorable`, `Coloring.mk` | §12 P2 | §12 P3 | §12 P5 |
| `[DecidablePred P]` | §12 P5 (the `DecidableRel` of §5, for a predicate) | §12 P5 | — |
| pigeonhole, `Fintype.exists_ne_map_eq_of_card_lt` (supplied) | §12 P7 | §12 P7 | — |

Never used [P]: `classical` (§12's bipartition direction takes `[DecidablePred P]` instead),
`Set` and set-builder notation (predicates `V → Prop` instead), `Fintype` or `LinearOrder` as
hypotheses, `lt_trichotomy`, `Sym2`, `match` on walks, `induction` (only inside the supplied
`reachable_closed`), `interval_cases`, `push_neg`.

Hazards left for the section builds [P]: §3 P3 meets `image` and finite-set `ext` together (its
preamble works an `ext` on `filter` first); §5 P3 meets `mem_erase` with new mathematics, after
the degrees of `⊤` are worked in the prose.

## The sections

Each problem is **[def]** a definition, **[warm-up]** a step whose mathematics the student has,
there to practise a device, or **[ex]** an exercise, with its difficulty. "Explained" items are
prose: each closes with one tactic (compiled, `plans/probes/onetactic.py`), so posing it would
break rule 16 [R]. Difficulties are estimates for the reviews to test.

### §1. Graphs

Rosen 10.1, on the student's own structure [R: rule 17]. Outcome: the student says what a simple
graph is, builds one, and proves facts from its two axioms.

- **adjacency**
  - P1 [def, easy] `succAdj : ℕ → ℕ → Prop`, "the numbers differ by one". Explained: it is
    symmetric and irreflexive.
- **graph**
  - P2 [def, medium] `structure Graph (V : Type)`. Spec accepts `symm` with explicit or implicit
    binders (proposed).
  - P3 [def, easy] `succGraph : Graph ℕ`.
  - P4 [ex, easy] `Graph.ne_of_adj`: adjacent vertices are distinct.
- **finite graphs**
  - P5 [warm-up, easy] `path4 : Graph (Fin 4)`, P3's formula over `.val`.
  - P6 [ex, medium] the neighbours of `0` in `path4`: `path4.Adj 0 w ↔ w = 1`. Compiled.
- **complete and empty graphs**: P7 [def, easy] `complete V`; P8 [def, easy] `empty V`.
- **subgraphs**: P9 [def, easy] `G.Le H`; P10 [ex, easy] every graph is a subgraph of the complete
  graph on its vertices.
- **complement**: P11 [def, medium] `G.compl`; P12 [ex, medium] the complement of the complement
  has `G`'s adjacency (by `by_cases`). Compiled.

12 problems. Gate 3: P2, P6, P12. §1's build also writes `MyContent/GraphLemmas.lean`.

### §2. Simple Graphs in Mathlib

The handoff [R: rule 17]. Outcome: the student reads Mathlib's `SimpleGraph` as their `Graph`.

- **Mathlib's simple graphs**
  - P1 [def, medium] `Graph.toSimpleGraph`; Mathlib's `Std.Symm` and `Std.Irrefl` fields shown.
  - P2 [def, easy] `toGraph : SimpleGraph V → Graph V`, with `h.symm` and `h.ne`.
  - Explained, one fenced block: both round trips, `compl ↦ ᶜ` (closes by `rfl`), `complete ↦ ⊤`,
    `empty ↦ ⊥`, `Le ↦ ≤`; `G ≤ ⊤` closes by `simp`.
  - P3 [ex, medium] a graph is determined by its adjacency (`toSimpleGraph_injective`). Compiled.

3 problems.

### §3. Finite Sets and Counting

On numbers, no graph [P, decision 7]. Outcome: the student counts a finite set by describing it
as an image, a union or a filter.

- **finite sets**: P1 [def, easy] `evensBelow n := (range n).filter (fun k => k % 2 = 0)`.
- **images**
  - P2 [warm-up, easy] `k ↦ 2 * k`, from `ℕ` to `ℕ`, is injective.
  - P3 [ex, medium] `evensBelow (2 * n) = (range n).image (2 * ·)`.
  - P4 [ex, easy] `#(evensBelow (2 * n)) = n`.
  - P5 [ex, medium] with `oddsBelow` given: `k ↦ k + 1`, from `ℕ` to `ℕ`, carries the evens below
    `2n` (its domain here) onto the odds below `2n`: `oddsBelow (2 * n) = (evensBelow (2 *
    n)).image (· + 1)`.
- **disjoint unions**: P6 [ex, easy] the evens and odds below `n` are disjoint; P7 [ex, medium]
  `#(evensBelow (2n) ∪ oddsBelow (2n)) = 2n`.
- **pairs and swapping**, on `Fin n × Fin n`, with `below n` (`a < b`) and `above n` (`b < a`)
  given: P8 [ex, medium] `Prod.swap` carries `below n` onto `above n`; P9 [ex, easy]
  `#(above n) = #(below n)`.
- **splitting by order**: P10 [warm-up, easy] for `a ≠ b`, `(a, b) ∈ below n ∨ (b, a) ∈ below n`;
  P11 [ex, hard] the pairs with `a ≠ b` are `below n ∪ (below n).image Prod.swap`.

11 problems. P10–P11 are the parallel of §6 P3–P4 [R: rule 15].

### §4. Finite Sums

Outcome: the student turns a count into a sum and a sum over pairs into a sum of sums.
Explained: `∑` notation; the sum of a constant (closes by `simp [h]`); the rectangle
`∑ q : Fin m × Fin n, 1 = m * n` (closes by `simp`); `card_filter`, supplied.

- **calc**: P1 [warm-up, easy] §3's counts as a `calc` chain, `#(evensBelow (2n)) +
  #(oddsBelow (2n)) = 2n`.
- **indicators**: P2 [ex, easy] `∑ k ∈ range (2n), (if k % 2 = 0 then 1 else 0) = n`, from §3 P4.
  Compiled.
- **double sums**
  - P3 [warm-up, easy] the diagonal of a square: `∑ q : Fin n × Fin n, (if q.1 = q.2 then 1
    else 0) = n`, by `Fintype.sum_prod_type`. Compiled.
  - P4 [ex, medium] counting rows: `#{q | q.1 ≤ q.2} = ∑ i, #{j | i ≤ j}`, a `calc` through
    `card_filter`, `Fintype.sum_prod_type`, and `card_filter` under the sum. The parallel of §6 P5.

4 problems.

### §5. Degree

Rosen 10.2. Outcome: the student relates degrees by counting neighbours. Explained: the
`DecidableRel` instance a concrete graph needs (given for `P4`), `P4`'s degrees by `decide`, and
the degrees in `⊤` (closes by `simp`) as the worked case for P3.

- **degree**: P1 [def, easy] `deg G v := #(univ.filter (fun w => G.Adj v w))`; P2 [ex, easy]
  `deg G v = G.degree v`.
- **complements and regular graphs**: P3 [ex, hard] `G.degree v + Gᶜ.degree v = n - 1`. Compiled.
  P4 [ex, easy] the complement of a `k`-regular graph on `n` vertices is `(n - 1 - k)`-regular.
  Compiled.

4 problems. Gate 3: P1, P3, P4.

### §6. The Handshaking Theorem

Rosen 10.2, proved by the student by double counting (decision 7). Outcome: the student proves
`∑ v, G.degree v = 2 · (number of edges)` and uses it.

**Why the order picks one pair per edge.** An edge joins `u ≠ v` (looplessness) and gives two
ordered pairs, `(u, v)` and `(v, u)`. Exactly one of `u < v`, `v < u` holds, so exactly one pair
has its smaller end first: `edges G`, the adjacent pairs with `p.1 < p.2`, holds each edge once,
and swapping gives the other orientation of each.

**Supplied, general**, each practised in §3–§4: `card_filter`, `Fintype.sum_prod_type`,
`card_union_of_disjoint`, `card_image_of_injective`, `Prod.swap_injective`, the membership lemmas.
**Supplied, about graphs**: symmetry of `G.Adj` (`h.symm`); the student's own `deg_eq_degree` (§5)
and `ne_of_adj` (§1, through `toGraph`). **Proved by the student**: P1–P11; Mathlib's theorem is
outside the environment.

On `G : SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`. Compiled, every statement and reference
(`plans/probes/Course.lean`).

| P | kind | statement | reference outline | difficulty |
|---|---|---|---|---|
| 1 | def | `pairs G := univ.filter (fun p => G.Adj p.1 p.2)` | — | easy |
| 2 | def | `edges G := univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)`; spec also accepts `(pairs G).filter (·.1 < ·.2)` (compiled) | — | easy |
| 3 | ex | `G.Adj u v → (u, v) ∈ edges G ∨ (v, u) ∈ edges G` | `u ≠ v` by `ne_of_adj`; split by `omega`; the second case by `h.symm` (§3 P10) | easy |
| 4 | ex | `pairs G = edges G ∪ (edges G).image Prod.swap` | `ext ⟨u, v⟩`; forward by P3; backward: an edge is a pair, a swapped edge a pair by symmetry (§3 P11) | hard |
| 5 | ex | `#(pairs G) = ∑ u, G.degree u` | `calc`: `card_filter`, `Fintype.sum_prod_type`, `card_filter` under the sum, `deg_eq_degree` (§4 P4) | medium |
| 6 | ex | `#((edges G).image Prod.swap) = #(edges G)` | `card_image_of_injective` (§3 P9) | easy |
| 7 | ex | `Disjoint (edges G) ((edges G).image Prod.swap)` | a pair in both has `u < v` and `v < u` | medium |
| 8 | ex | `∑ u, G.degree u = 2 * #(edges G)` | `calc` through P5, P4, `card_union_of_disjoint` with P7, P6 | medium |
| 9 | ex | `Even (∑ u, G.degree u)` | witness `#(edges G)` | easy |
| 10 | ex | `(∀ v, G.degree v = k) → 2 * #(edges G) = n * k` | rewrite by P8; the constant sum | easy |
| 11 | ex | no graph on `Fin 5` has every degree 3 | P10 gives `2e = 15` | easy |
| (12) | ex, optional | `(∀ v, G.degree v = k) → #(edges G) = n * k / 2` | from P10 by `omega` | easy |

11 problems and one optional. Gate 3: P4, P8, P11.

**Technical feasibility** (compiled): every statement and reference compiles in the environment,
and none closes with one tactic. **Suitability for a beginner** [P], a separate question: P4 is
the longest proof of the subject, about fifteen lines of membership bookkeeping, and the one real
risk; it repeats §3 P11's shape with less help [R: rule 15]. P5 and P8 are `calc` chains of links
written in §3–§4. The rest are short. The blind students judge it at the section's review [R:
reviews.md].

**Fallback**, for the author to decide only if the students stall on P4 after the section's fixes:
P4 becomes a worked example, a `@given` whose proof the student reads, and P1–P3 and P5–P11 stay
exercises. The parity conclusion (P9) still has its full proof: P8 combines P5, the given P4, and
the student's own P6 and P7, so nothing about evenness is assumed. Dropping the counting argument
altogether would leave P9 with no proof within this subject's tools: Mathlib has no lemma that a
fixed-point-free involution has an even number of points (searched), so the swap pairing is the
argument and is kept.

### §7. Special Graphs

Rosen 10.2. Outcome: the student defines the standard families on `Fin` and proves their structure
for every size.

- **cycles**: P1 [def, medium] `cycle n : SimpleGraph (Fin (n + 3))`; the description says which
  form is expected, the spec accepts the encodings `omega` relates to it (proposed). P2 [ex, hard]
  every vertex of `cycle n` has exactly two neighbours, for all `n`, by cases on the vertex
  (first, last, between). Compiled.
- **complete bipartite graphs**: P3 [def, easy] `completeBipartite m n : SimpleGraph (Fin (m +
  n))`, one end below `m`, the other not.
- **bipartite graphs**: P4 [def, easy] `IsBipartition G P`; P5 [ex, easy] `completeBipartite m n`
  with `P v := v.val < m`; P6 [ex, medium] `cycle (2m + 1)`, on `2m + 4` vertices, with
  `P v := v.val % 2 = 0`. Compiled.

6 problems. Gate 3: P1, P2, P6.

### §8. Isomorphism

Rosen 10.3. Outcome: the student relabels a graph and proves two graphs different by an invariant.

- **isomorphism**: P1 [def, medium] `structure Iso G H` (spec: both orientations of the `↔`, both
  binder styles; proposed). P2 [ex, medium] with `P4'` given (the path drawn `1 – 3 – 0 – 2`), an
  isomorphism `P4 ≅ P4'`: the student finds the relabelling, `decide` checks its fields. Compiled.
- **invariants**: P3 [warm-up, easy] an isomorphism's map is injective. P4 [ex, hard] an
  isomorphism preserves degree, the neighbours of `e v` being the image of those of `v` (§3 P3's
  method). Compiled. P5 [ex, medium] with the star `K_{1,3}` given, it is not isomorphic to `P4`:
  its centre has degree 3, an isomorphism would carry it to a vertex of degree 3, and every vertex
  of `P4` has degree at most 2. Compiled.

5 problems.

### §9. Connectivity

Rosen 10.4. Outcome: the student builds and combines walks, proves a graph connected, and proves
vertices unreachable by an invariant.

- **walks**
  - P1 [ex, easy] `P4.Reachable 0 3`, by building the walk. Compiled.
  - P2 [warm-up, easy] `P4.Reachable 3 0`, by reversing it. Compiled.
  - P3 [warm-up, easy] joining walks adds lengths: from `p : G.Walk u v` and `q : G.Walk v w`, a
    walk from `u` to `w` of length `p.length + q.length`. Compiled. Practice for §11 P2.
  - P4 [warm-up, medium] every walk out of `0` in `P4` with a step goes to `1` first:
    `w.getVert 1 = 1`. Compiled. The parallel of the goal's last step.
- **connected graphs**
  - P5 [ex, medium] `P4` is connected (`fin_cases`; `Reachable.refl`, `.symm`, `.trans`
    explained here). Compiled.
  - P6 [ex, medium] `twoEdges` (edges `0 – 1`, `2 – 3`, given) is not connected, by
    `reachable_closed` with "`v < 2`". Compiled.
- **components**: P7 [ex, easy] `0` and `1` lie in the same component of `twoEdges`; P8 [ex,
  medium] `0` and `2` lie in different ones. Compiled.

8 problems. Gate 3: P1, P5, P6.

### §10. Euler and Hamilton Paths

Rosen 10.5. Outcome: the student tells trails, circuits, paths and cycles apart, builds Hamilton
walks, and uses the parity of degrees against Euler trails.

Explained, as Mathlib defines them: a *trail* repeats no edge; a *circuit* is a closed trail with
at least one edge; a *path* repeats no vertex; a *cycle* is a circuit repeating no vertex but its
ends. An *Euler trail* uses every edge exactly once (`IsEulerian`, any ends), an *Euler circuit* is
a closed one. Supplied: `IsEulerian.even_degree_iff` (for an Eulerian `p : G.Walk u v`, a finite
vertex type, decidable adjacency and equality: `Even (G.degree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v)`) and
`IsEulerian.card_filter_odd_degree` (the odd-degree vertices number 0 or 2). Not supplied, not
required: the converse Euler theorem, Dirac, Ore (decision 10).

- **Hamilton paths and cycles**: P1 [ex, medium] a Hamilton path in `P4`; P2 [ex, hard] a Hamilton
  cycle in `cycle 1` (four vertices). Compiled.
- **Euler trails**: P3 [warm-up, easy] every vertex of a graph with an Euler circuit has even
  degree. Compiled. Weak (it specialises a supplied theorem); kept only if the reviews find P4
  needs it. P4 [ex, medium] `⊤` on `Fin 4` has no Euler trail at all. Compiled.

4 problems.

### §11. Distance

Rosen 10.6, unweighted. The `@goal` is this section's last concept (decision 5). Outcome: the
student proves a distance exactly.

Explained: `G.dist u v` is the least length of a walk from `u` to `v`, and **0 when there is
none**; so `dist u v = 0` means `u = v` only for reachable pairs, the triangle inequality needs
the vertices reachable from one another, and `dist_comm` holds always. Supplied: `dist_le`,
`Reachable.exists_walk_length_eq_dist`, `dist_eq_zero_of_not_reachable`, `dist_eq_one_iff_adj`.

- **distance**: P1 [ex, easy] in `twoEdges`, `dist 0 2 = 0` although `0 ≠ 2`. P2 [ex, medium] in a
  connected graph, `dist u w ≤ dist u v + dist v w`, by joining shortest walks (§9 P3). P3 [ex,
  medium] without connectedness it fails, in `twoEdges`. Compiled.
- **shortest walks** (`@goal`): P4 [ex, hard] `P4.dist 0 3 = 3`: the walk `0 – 1 – 2 – 3` bounds it
  above; a shortest walk of length 0, 1 or 2 is impossible, by its end vertices and §9 P4's method.
  Compiled.

4 problems.

### §12. Coloring

Rosen 10.8. Extra credit: after the goal, recommended to no one [R: guide §3, "Concepts"].
Outcome: the student builds colorings, and proves separately that fewer colors cannot do.

- **colorings**: P1 [def, easy] `IsProperColoring G k c` for `c : V → Fin k`; P2 [def, easy]
  `toColoring`, the handoff to `G.Coloring (Fin k)`.
- **constructing colorings**: P3 [ex, medium] even cycles are 2-colorable. Compiled.
- **bipartite and 2-colorable**: P4 [ex, medium] a 2-coloring gives a bipartition. P5 [ex, medium]
  a bipartition whose sides are decidable (`[DecidablePred P]`) gives a 2-coloring. Compiled, no
  `classical`.
- **colors that cannot suffice**: P6 [ex, medium] no 2-coloring of `C5`; P7 [ex, medium] `⊤` on
  `n + 1` vertices has no `n`-coloring, by pigeonhole (supplied). Compiled.

7 problems.

## Workload

| § | first draft | review 1 | now | change since review 1 |
|---|---|---|---|---|
| 1 | 11 | 12 | 12 | — |
| 2 | 5 | 3 | 3 | — |
| 3 | 8 | 11 | 11 | — |
| 4 | 9 | 3 | 4 | a double-sum warm-up before counting rows |
| 5 | 8 | 4 | 4 | — |
| 6 | 10 | 11 (+1) | 11 (+1) | the fallback corrected |
| 7 | 8 | 6 | 6 | — |
| 8 | 6 | 5 | 5 | — |
| 9 | 10 | 6 | 8 | reversing and joining walks, before §11 needs them |
| 10 | 6 | 4 | 4 | — |
| 11 | 4 | 4 | 4 | — |
| 12 | 7 | 6 | 7 | the bipartition equivalence split in two, without `classical` |
| | **92** | **75 (+1)** | **79 (+1)** | 72 on the goal's path (§1–§11), 7 extra credit (§12) |

## The goal

The last concept of §11, "shortest walks" (decision 5). Coloring (§12) follows as extra credit.

## Evidence

**Pins**: Lean `leanprover/lean4:v4.31.0`; Mathlib `v4.31.0` (`fabf563a`); polya-publisher
`v0.8.0` (`d02cb36e`), from `lean-toolchain` and `lake-manifest.json`.

**Completed** (from the project root):

| command | checks | result |
|---|---|---|
| `lake env lean plans/probes/Course.lean` | every reference marked compiled, under the fence's Mathlib imports (`reachable_closed` stands in the file for `GraphLemmas`) | no errors |
| `python plans/probes/onetactic.py` | 56 statements × `simp`, `decide`, `aesop`, `grind`, `omega`, `rfl`, `simp_all` | only the five marked "not a problem" close |
| `lake env lean plans/probes/Isolation.lean` | the environment: module count, no project module, `DegreeSum`, `Bipartite` and the parity-of-sums module not loaded, the name scan | as stated in "The environment" |
| `lake env lean plans/probes/Bipartition.lean` | the exact relation to `IsBipartiteWith` (imports `Bipartite`; not the fence) | no errors |
| `lake env lean plans/probes/Hamilton.lean` | `Colorable 2 ↔ ∃ P, IsBipartition G P` (with `classical`, for the record) | no errors |
| `state.py` on throwaway copies | the git states in "The process this plan feeds" | as stated there |

The probes show what compiles; they do not show that the proofs suit a beginner, that the prose fits
the page, or that each problem's starting code leaves it as intended. Polya pulls into a problem
only what its reference uses [R: style.md, "The prose offers only what the context holds"], so
the probe file, which holds everything, is wider than any student's context.

**Proposed**, at each section's steps 2–4 and 10 [R: section.md]: the specs of `succAdj`, `Graph`,
`cycle`, `Iso` against their variants and a wrong definition; the fence probed from the section
file; each problem graded from its starting code with `review/check.py`; the prose's claims.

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
   treated thoroughly.
5. 2026-11-14, the goal: "The goal should be §8 so graph coloring is extra credit." §8 was then
   Distance; it is §11 now, and the `@goal` is its last concept.
6. 2026-11-14, vertex types: "Fin n."
7. 2026-11-14, the handshaking theorem: "Have students prove the Handshaking Theorem using a
   scaffolded double-counting argument rather than induction on edges. … introduce calc, finite
   sums, cardinality, and any necessary counting lemmas before the theorem. Do not simply invoke
   Mathlib's existing Handshaking Theorem or provide helper lemmas that effectively prove the
   entire result for students. … If a genuine student proof requires too much additional
   infrastructure, explain that limitation and propose a simpler intermediate theorem before
   including the full result." Kept on the second review: "Retain the scaffolded student proof
   of handshaking unless it proves unsuitable; propose a simpler alternative for my approval if
   necessary." Assessed in §6, with its fallback.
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
    definition, library name or problem.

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
