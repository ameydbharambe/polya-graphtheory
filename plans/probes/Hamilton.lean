import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

variable {V : Type} (G : SimpleGraph V)
def IsBipartition (P : V → Prop) : Prop := ∀ u v, G.Adj u v → (P u ↔ ¬ P v)

-- the handoff to Mathlib's 2-colorings, both directions (fence modules only)
theorem colorable_two_iff : G.Colorable 2 ↔ ∃ P : V → Prop, IsBipartition G P := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => c v = 0, fun u v h => ?_⟩
    have := c.valid h
    have hu := (c u).isLt; have hv := (c v).isLt
    simp only [Fin.ext_iff] at *
    omega
  · rintro ⟨P, hP⟩
    classical
    exact ⟨SimpleGraph.Coloring.mk (fun v => if P v then 0 else 1) (fun {u v} h => by
      have := hP u v h
      by_cases hu : P u <;> by_cases hv : P v <;> simp_all)⟩

def path4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩
instance : DecidableRel path4.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

def ham : path4.Walk 0 3 :=
  .cons (by decide : path4.Adj 0 1) (.cons (by decide : path4.Adj 1 2) (.cons (by decide : path4.Adj 2 3) .nil))
theorem ham_isHamiltonian : ham.IsHamiltonian := by
  intro a; fin_cases a <;> rfl

-- a Hamilton cycle in C4 (0-1-2-3-0)
def C4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = 3) ∨ (j.val = 0 ∧ i.val = 3)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩
instance : DecidableRel C4.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))
def cyc : C4.Walk 0 0 :=
  .cons (by decide : C4.Adj 0 1) (.cons (by decide : C4.Adj 1 2) (.cons (by decide : C4.Adj 2 3) (.cons (by decide : C4.Adj 3 0) .nil)))
theorem cyc_isHamiltonianCycle : cyc.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  constructor
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]; decide
    · simp [cyc]
    · decide
  · intro a; fin_cases a <;> rfl
