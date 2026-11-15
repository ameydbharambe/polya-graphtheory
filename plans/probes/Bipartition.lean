-- NOT the subject fence: Bipartite is imported here only to state the exact relationship.
import Mathlib.Combinatorics.SimpleGraph.Bipartite

variable {V : Type} (G : SimpleGraph V)

/-- the student's bipartition: a side for every vertex, every edge crossing -/
def IsBipartition (P : V → Prop) : Prop := ∀ u v, G.Adj u v → (P u ↔ ¬ P v)

-- covering bipartition → Mathlib's, with parts P and not-P
theorem toWith (P : V → Prop) (h : IsBipartition G P) : G.IsBipartiteWith {v | P v} {v | ¬ P v} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
  mem_of_adj u v huv := by
    by_cases hu : P u
    · exact Or.inl ⟨hu, (h u v huv).mp hu⟩
    · exact Or.inr ⟨hu, by have := h u v huv; tauto⟩

-- Mathlib's with parts s, t → covering bipartition with parts s and NOT-s (not t)
theorem ofWith {s t : Set V} (h : G.IsBipartiteWith s t) : IsBipartition G (· ∈ s) := by
  intro u v huv
  rcases h.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨fun _ hvs => Set.disjoint_left.mp h.disjoint hvs hv, fun _ => hu⟩
  · exact ⟨fun hus => (Set.disjoint_left.mp h.disjoint hus hu).elim, fun hnv => (hnv hv).elim⟩

-- with fixed parts the converse fails: the empty graph on one vertex, s = t = ∅
example : (⊥ : SimpleGraph Unit).IsBipartiteWith ∅ ∅ ∧ ¬ ((∅ : Set Unit) ∪ ∅ = Set.univ) := by
  refine ⟨⟨by simp, fun _ _ h => h.elim⟩, by rw [Set.union_self]; exact Set.empty_ne_univ⟩
