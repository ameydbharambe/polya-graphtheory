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

end GraphTheory
