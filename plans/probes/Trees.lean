import MyContent.GraphTheory.Isomorphism

/-! Probe for the planned §8 Trees (2026-11-29, decision 29): the student's definitions, the
triangle and subgraph facts, the rank criterion the library module would supply, the path graph
and the star as trees, a spanning tree, and a directed graph's in-neighborhoods. Mathlib's `Digraph` is not in the fence; the student defines
their own, as §1 did `Graph`. -/

namespace GraphTheory
open Finset

-- P1, P2: the student's definitions (Mathlib's `IsAcyclic` lives in `Acyclic.lean`, which imports
-- `DegreeSum`, Mathlib's handshaking theorem, so the fence never loads it)
def IsAcyclic {V : Type} (G : SimpleGraph V) : Prop := ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle

def IsTree {V : Type} (G : SimpleGraph V) : Prop := G.Connected ∧ IsAcyclic G

-- P3: three vertices joined in a triangle rule out acyclicity
theorem not_isAcyclic_of_triangle {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ IsAcyclic G := by
  intro h
  apply h a (.cons hab (.cons hbc (.cons hca .nil)))
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hca.ne]⟩
    · simp [hbc.ne, hab.ne.symm]
  · simp [SimpleGraph.Walk.edges, hab.ne, hbc.ne, hca.ne.symm, hab.ne.symm]

-- P4: the triangle is not a tree
theorem top_three_not_isTree : ¬ IsTree (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  exact not_isAcyclic_of_triangle (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) h.2

-- P5: a subgraph of an acyclic graph is acyclic
theorem IsAcyclic.of_le {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) (hH : IsAcyclic H) :
    IsAcyclic G := by
  intro v c hc
  exact hH v (c.mapLe hle) (hc.mapLe hle)

-- the library's rank criterion (statement; its proof is the section build's)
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

-- P6: the path graph `P4` is a tree, with the rank `v.val`
theorem p4_isTree : IsTree P4 := by
  refine ⟨P4.connected, ?_⟩
  apply noCycle_of_rank (fun v => v.val)
  · intro u v h
    simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at h
    omega
  · intro v a b ha hb hav hbv
    simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at ha hb
    omega

-- P7: the star is a tree, with the rank 0 at the hub and 1 at the leaves
theorem star_isTree (n : ℕ) : IsTree (star n) := by
  refine ⟨star_connected n, ?_⟩
  apply noCycle_of_rank (fun v => if v.val = 0 then 0 else 1)
  · intro u v h
    simp only [star] at h
    split_ifs <;> omega
  · intro v a b ha hb hav hbv
    simp only [star] at ha hb
    apply Fin.ext
    split_ifs at hav hbv <;> omega

-- P8, P9: a spanning tree; the path graph spans the complete graph on four vertices
def IsSpanningTree {V : Type} (T G : SimpleGraph V) : Prop := T ≤ G ∧ IsTree T

theorem p4_isSpanningTree_top : IsSpanningTree P4 ⊤ := by
  refine ⟨?_, p4_isTree⟩
  intro u v h
  simp only [P4, Graph.toSimpleGraph, path4, SuccAdj] at h
  rw [SimpleGraph.top_adj]
  intro e
  rw [e] at h
  omega

-- P11–P13: the student's directed graph, its in-neighborhood, and the directed path
structure Digraph (V : Type) where
  Adj : V → V → Prop

def inNeighborhood {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V := univ.filter (fun u => D.Adj u v)

def dpath (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj i j := i.val + 1 = j.val

instance (n : ℕ) : DecidableRel (dpath n).Adj := fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem dpath_inNeighborhood {n : ℕ} (v : Fin (n + 1)) (u : Fin (n + 1)) :
    u ∈ inNeighborhood (dpath n) v ↔ u.val + 1 = v.val := by
  rw [inNeighborhood, mem_filter]
  simp only [dpath]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ u, h⟩⟩

end GraphTheory
