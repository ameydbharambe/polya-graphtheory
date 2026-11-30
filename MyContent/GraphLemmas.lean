import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option linter.style.header false

/-! # Lemmas for the Graph Theory subject

Machinery a student uses and never writes. -/

namespace GraphTheory

/-- If a property of vertices passes along every edge, then every vertex reachable from a vertex
with the property has it too. -/
theorem reachable_closed {V : Type} {G : SimpleGraph V} (S : V → Prop)
    (hS : ∀ u v, G.Adj u v → S u → S v) {u v : V} (h : G.Reachable u v) (hu : S u) : S v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hS _ _ hadj hu)

/-- A rank `f` on the vertices that changes by one along every edge, with no vertex having two
neighbors of smaller rank, rules out cycles: the vertex of greatest rank on a cycle would have two
lower neighbors, the one before it and the one after it. In a rooted tree the rank is the depth,
and the one lower neighbor of a vertex is its parent. -/
theorem noCycle_of_rank {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u)
    (hparent : ∀ v a b, G.Adj a v → G.Adj b v → f a < f v → f b < f v → a = b) :
    ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle := by
  classical
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  have hd := hc.rotate hw
  have hne := hd.not_nil
  have h1 := (c.rotate w hw).adj_snd hne
  have h2 := (c.rotate w hw).adj_penultimate hne
  have hs : (c.rotate w hw).snd ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp ((c.rotate w hw).getVert_mem_support 1)
  have hp : (c.rotate w hw).penultimate ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp ((c.rotate w hw).getVert_mem_support _)
  have fs := hmax _ (List.mem_toFinset.mpr hs)
  have fp := hmax _ (List.mem_toFinset.mpr hp)
  have e1 := hstep _ _ h1
  have e2 := hstep _ _ h2
  exact hd.snd_ne_penultimate (hparent w _ _ h1.symm h2 (by omega) (by omega))

/-- Three vertices joined in a triangle make a cycle: the walk from `a` to `b` to `c` and back
to `a`. -/
theorem isCycle_triangle {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (SimpleGraph.Walk.cons hab (.cons hbc (.cons hca .nil))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hca.ne]⟩
    · simp [hbc.ne, hab.ne.symm]
  · simp [SimpleGraph.Walk.edges, hab.ne, hbc.ne, hca.ne.symm, hab.ne.symm]

end GraphTheory
