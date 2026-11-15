# What the Graph Theory student knows

Graph Theory is this library's first subject. Its student knows basic Lean (decision 2 of
`GRAPHTHEORY_PLAN.md`), as a student who finished a first course such as Polya's Getting Started
and Logic subjects, or the Natural Number Game, would. The student reviewers hold themselves to
this file: a name or device in the second list, met without explanation, is a finding.

## Assumed

- Declarations: `def`, `theorem`, `example`, `fun x => …`, `namespace` and dot notation for a
  name in it.
- Propositions: `∀`, `∃`, `∧`, `∨`, `¬`, `↔`, `→`, `=`, `≠`, `True`, `False`, as types of proofs.
- Natural numbers: `ℕ`, `+`, `*`, `<`, `≤`, `%`, numerals.
- Tactics: `intro`, `exact`, `apply`, `rw`, `rfl`, `constructor`, `left`, `right`, `cases`,
  `rcases`, `obtain`, `rintro`, `have`, `simp`, `omega`, `exfalso`, `contradiction`,
  `by_contra`; `·` bullets and `<;>`.
- Terms: anonymous constructors `⟨_, _⟩`, `.1`/`.2`, `.mp`/`.mpr`, `h.symm`, `absurd`.

## Not assumed, so taught before it is needed

Everything else. `GRAPHTHEORY_PLAN.md`, **Prerequisite ledger**, lists each item the subject's
references use beyond the list above, with the problem that introduces it, where it is practised,
and where it is first required. In short:

- Lean: `structure`; `Fin n` and `.val`; `by_cases`, `subst`, `refine`, `calc`, `fin_cases`,
  `revert` and `generalize`; `if … then … else`; `Or.inl`/`Or.inr` as terms;
  `[DecidableRel …]` arguments, and `decide` with a given `instance`; type ascriptions
  `(e : T)`.
- Finite sets and sums: `Finset`, `range`, `univ`, `filter`, `image`, `ext`, `Disjoint`, `#s`,
  `∑`, and the display `#{p | …}`; pairs `V × V` and `Prod.swap`; `Function.Injective`;
  the order case split on `Fin n` by `omega`; `Even`.
- Mathlib's graph library: `SimpleGraph`, `⊤`, `⊥`, `ᶜ`, `≤`, `degree`, walks and reachability,
  `dist`, trails, paths, circuits, cycles, Euler and Hamilton walks, colorings; every name of it
  is introduced in a problem's prose before a statement uses it.

Never used, so never taught: `Set` and set-builder notation (the subject uses predicates
`V → Prop`), `Fintype` or `LinearOrder` as hypotheses, `lt_trichotomy`, `Sym2`, `induction`,
`match` on walks, `classical`, `Function.Bijective`, `≃`.
