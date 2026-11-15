/-
Feasibility probe for plans/GRAPHTHEORY_PLAN.md: the reference proofs of the plan's proposed
exercises, under the subject's proposed fence (the imports below, exactly). Not part of the
library (plans/ is outside MyContent/). Run from the project root:

    lake env lean plans/probes/Course.lean        # expect no errors (linter warnings only)

Pins: Lean v4.31.0, Mathlib v4.31.0 (fabf563), polya-publisher v0.8.0. Exercises marked
"not a problem" close with one tactic (plans/probes/onetactic.py) and are explanations.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset

namespace GraphTheory

/-! ## §1 the student's Graph -/

structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u
  loopless : ∀ v : V, ¬ Adj v v

-- first example on ℕ (no Fin yet)
def succGraph : Graph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm h := h.symm
  loopless n h := by omega

theorem succGraph_not_adj_add_two (n : ℕ) : ¬ succGraph.Adj n (n + 2) := by
  intro h; cases h <;> omega

-- Fin arrives on known mathematics
def path4 : Graph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm h := h.symm
  loopless v h := by omega

theorem Graph.ne_of_adj {V : Type} (G : Graph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  intro e; rw [e] at h; exact G.loopless v h

def complete (V : Type) : Graph V where
  Adj u v := u ≠ v
  symm h := Ne.symm h
  loopless _ h := h rfl

def empty (V : Type) : Graph V where
  Adj _ _ := False
  symm h := h
  loopless _ h := h

def Graph.Le {V : Type} (G H : Graph V) : Prop := ∀ {u v : V}, G.Adj u v → H.Adj u v

theorem Graph.le_complete {V : Type} (G : Graph V) : G.Le (complete V) := fun h => G.ne_of_adj h

def Graph.compl {V : Type} (G : Graph V) : Graph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v
  symm h := ⟨Ne.symm h.1, fun h' => h.2 (G.symm h')⟩
  loopless _ h := h.1 rfl

theorem Graph.compl_compl_adj {V : Type} (G : Graph V) (u v : V) :
    G.compl.compl.Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨hne, hn⟩
    by_cases h : G.Adj u v
    · exact h
    · exact absurd ⟨hne, h⟩ hn
  · intro h
    exact ⟨G.ne_of_adj h, fun h' => h'.2 h⟩

/-! ## §2 handoff -/

def Graph.toSimpleGraph {V : Type} (G : Graph V) : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨fun v h => G.loopless v h⟩

def toGraph {V : Type} (G : SimpleGraph V) : Graph V where
  Adj := G.Adj
  symm h := h.symm
  loopless v h := h.ne rfl

-- not a problem: `rfl` closes it; explained in prose
example {V : Type} (G : SimpleGraph V) : (toGraph G).toSimpleGraph = G := rfl

-- not a problem: `simp` closes it
theorem le_top' {V : Type} (G : SimpleGraph V) : G ≤ ⊤ := fun _ _ h => (toGraph G).le_complete h

-- not a problem: `rfl` closes it; explained in prose
theorem compl_toSimpleGraph {V : Type} (G : Graph V) :
    G.compl.toSimpleGraph = G.toSimpleGraphᶜ := by
  ext u v
  rw [SimpleGraph.compl_adj]
  rfl

/-! ## §3 finite sets and counting (no graphs) -/

def evensBelow (n : ℕ) : Finset ℕ := (range n).filter (fun k => k % 2 = 0)

theorem double_injective : Function.Injective (fun j : ℕ => 2 * j) := by
  intro a b h
  simp only at h
  omega

theorem evensBelow_eq_image (n : ℕ) : evensBelow (2 * n) = (range n).image (fun j => 2 * j) := by
  ext k
  rw [evensBelow, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hk, h2⟩
    exact ⟨k / 2, by rw [mem_range]; omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    omega

theorem card_evensBelow (n : ℕ) : #(evensBelow (2 * n)) = n := by
  rw [evensBelow_eq_image, card_image_of_injective _ double_injective, card_range]

-- ℕ → ℕ, k ↦ k + 1, carrying the evens below 2n onto the odds below 2n
def oddsBelow (n : ℕ) : Finset ℕ := (range n).filter (fun k => k % 2 = 1)

theorem oddsBelow_eq_image (n : ℕ) : oddsBelow (2 * n) = (evensBelow (2 * n)).image (fun k => k + 1) := by
  ext k
  rw [oddsBelow, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hk, h1⟩
    refine ⟨k - 1, ?_, by omega⟩
    rw [evensBelow, mem_filter, mem_range]; omega
  · rintro ⟨j, hj, rfl⟩
    rw [evensBelow, mem_filter, mem_range] at hj
    omega

theorem disjoint_evens_odds (n : ℕ) : Disjoint (evensBelow n) (oddsBelow n) := by
  rw [disjoint_left]
  intro k he ho
  rw [evensBelow, mem_filter] at he
  rw [oddsBelow, mem_filter] at ho
  omega

-- not a problem: `simp` closes it; replaced by image_swap_below
theorem image_swap_product (s t : Finset ℕ) : (s ×ˢ t).image Prod.swap = t ×ˢ s := by
  ext ⟨a, b⟩
  rw [mem_image, mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rw [mem_product] at hxy
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨hxy.2, hxy.1⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(b, a), mem_product.mpr ⟨hb, ha⟩, rfl⟩

-- order case analysis: the off-diagonal pairs below n split by orientation
def below (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

theorem offDiag_split (n : ℕ) :
    univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) = below n ∪ (below n).image Prod.swap := by
  ext ⟨a, b⟩
  rw [mem_filter, mem_union, below, mem_filter, mem_image]
  constructor
  · rintro ⟨-, hab⟩
    simp only at hab
    obtain h | h : a < b ∨ b < a := by omega
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨(b, a), by rw [mem_filter]; exact ⟨mem_univ _, h⟩, rfl⟩
  · rintro (⟨-, h⟩ | ⟨⟨x, y⟩, hxy, h⟩)
    · simp only at h
      exact ⟨mem_univ _, by simp only; omega⟩
    · rw [mem_filter] at hxy
      rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
      have := hxy.2
      simp only at this
      rw [← h.1, ← h.2]
      exact ⟨mem_univ _, by simp only; omega⟩

/-! ## §4 sums -/

-- not a problem: `simp [h]` closes it (rule 16); a supplied fact
example (n k : ℕ) (f : Fin n → ℕ) (h : ∀ i, f i = k) : ∑ i, f i = n * k := by simp [h]

-- calc warm-up on §3's counts
theorem card_evens_add_odds (n : ℕ) : #(evensBelow (2 * n)) + #(oddsBelow (2 * n)) = 2 * n := by
  calc #(evensBelow (2 * n)) + #(oddsBelow (2 * n))
      = n + #((evensBelow (2 * n)).image (fun k => k + 1)) := by rw [card_evensBelow, oddsBelow_eq_image]
    _ = n + n := by rw [card_image_of_injective _ (fun a b h => by omega), card_evensBelow]
    _ = 2 * n := by omega

-- counting rows: the worked parallel of the handshaking count
theorem card_le_pairs (n : ℕ) :
    #(univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2)) = ∑ i : Fin n, #(univ.filter (fun j => i ≤ j)) := by
  calc #(univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2))
      = ∑ q : Fin n × Fin n, if q.1 ≤ q.2 then 1 else 0 := by rw [card_filter]
    _ = ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then 1 else 0 := by rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin n, #(univ.filter (fun j => i ≤ j)) := by simp only [card_filter]

/-! ## §5 degree -/

def deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  #(univ.filter (fun w => G.Adj v w))

theorem deg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg G v = G.degree v := by
  rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

-- not a problem: `simp` closes it; replaced by degree_add_degree_compl
theorem degree_top (n : ℕ) (v : Fin n) : (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  rw [← deg_eq_degree, deg]
  have : univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w) = univ.erase v := by
    ext w
    rw [mem_filter, mem_erase, SimpleGraph.top_adj]
    constructor
    · intro h; exact ⟨fun e => h.2 e.symm, mem_univ _⟩
    · intro h; exact ⟨mem_univ _, fun e => h.1 e.symm⟩
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-! ## §6 handshaking, on Fin n -/

section Hand
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def pairs : Finset (Fin n × Fin n) := univ.filter (fun p => G.Adj p.1 p.2)
def edges : Finset (Fin n × Fin n) := univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)

-- the other natural encoding, which a spec must accept
example : edges G = (pairs G).filter (fun p => p.1 < p.2) := by
  ext p; simp [edges, pairs]

theorem mem_edges_or_swap {u v : Fin n} (h : G.Adj u v) : (u, v) ∈ edges G ∨ (v, u) ∈ edges G := by
  rw [edges, mem_filter, mem_filter]
  obtain hlt | hlt : u < v ∨ v < u := by
    have := (toGraph G).ne_of_adj h
    omega
  · exact Or.inl ⟨mem_univ _, h, hlt⟩
  · exact Or.inr ⟨mem_univ _, h.symm, hlt⟩

theorem pairs_eq_union : pairs G = edges G ∪ (edges G).image Prod.swap := by
  ext ⟨u, v⟩
  rw [mem_union, mem_image]
  constructor
  · intro h
    rw [pairs, mem_filter] at h
    rcases mem_edges_or_swap G h.2 with he | he
    · exact Or.inl he
    · exact Or.inr ⟨(v, u), he, rfl⟩
  · rintro (he | ⟨⟨x, y⟩, he, hs⟩)
    · rw [edges, mem_filter] at he
      rw [pairs, mem_filter]
      exact ⟨mem_univ _, he.2.1⟩
    · rw [edges, mem_filter] at he
      rw [Prod.swap_prod_mk, Prod.mk.injEq] at hs
      rw [pairs, mem_filter, ← hs.1, ← hs.2]
      exact ⟨mem_univ _, he.2.1.symm⟩

theorem disjoint_edges_swap : Disjoint (edges G) ((edges G).image Prod.swap) := by
  rw [disjoint_left]
  rintro ⟨u, v⟩ h1 h2
  rw [mem_image] at h2
  obtain ⟨⟨x, y⟩, hxy, hs⟩ := h2
  rw [edges, mem_filter] at h1 hxy
  rw [Prod.swap_prod_mk, Prod.mk.injEq] at hs
  rw [← hs.1, ← hs.2] at h1
  have := h1.2.2
  have := hxy.2.2
  simp only at *
  omega

theorem card_pairs : #(pairs G) = ∑ u, G.degree u := by
  calc #(pairs G) = ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then 1 else 0 := by rw [pairs, card_filter]
    _ = ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by rw [Fintype.sum_prod_type]
    _ = ∑ u, G.degree u := by
        congr 1
        ext u
        rw [← card_filter, ← deg_eq_degree, deg]

theorem card_image_swap_edges : #((edges G).image Prod.swap) = #(edges G) :=
  card_image_of_injective _ Prod.swap_injective

theorem handshake : ∑ u, G.degree u = 2 * #(edges G) := by
  calc ∑ u, G.degree u = #(pairs G) := (card_pairs G).symm
    _ = #(edges G ∪ (edges G).image Prod.swap) := by rw [pairs_eq_union]
    _ = #(edges G) + #((edges G).image Prod.swap) := card_union_of_disjoint (disjoint_edges_swap G)
    _ = #(edges G) + #(edges G) := by rw [card_image_of_injective _ Prod.swap_injective]
    _ = 2 * #(edges G) := by omega

theorem even_sum_degree : Even (∑ u, G.degree u) := ⟨#(edges G), by rw [handshake]; omega⟩

theorem two_mul_card_edges_of_regular (k : ℕ) (h : ∀ v, G.degree v = k) :
    2 * #(edges G) = n * k := by
  rw [← handshake]
  simp [h]

theorem card_edges_of_regular (k : ℕ) (h : ∀ v, G.degree v = k) : #(edges G) = n * k / 2 := by
  have := two_mul_card_edges_of_regular G k h
  omega

end Hand

theorem no_cubic_on_five (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] : ¬ ∀ v, G.degree v = 3 := by
  intro h
  have := two_mul_card_edges_of_regular G 3 h
  omega

/-! ## §7 cycles, omega-friendly -/

-- vertices 0 … n+2, the path plus the edge from the last back to 0
def cycle (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 2) ∨ (j.val = 0 ∧ i.val = n + 2)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

-- every vertex has exactly two neighbours, for every n
theorem cycle_two_neighbours (n : ℕ) (v : Fin (n + 3)) :
    ∃ a b, a ≠ b ∧ ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b := by
  by_cases h0 : v.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨n + 2, by omega⟩, by simp [Fin.ext_iff], fun w => ?_⟩
    simp only [cycle, Fin.ext_iff]; omega
  · by_cases hl : v.val = n + 2
    · refine ⟨⟨n + 1, by omega⟩, ⟨0, by omega⟩, by simp [Fin.ext_iff], fun w => ?_⟩
      simp only [cycle, Fin.ext_iff]; omega
    · refine ⟨⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, fun w => ?_⟩
      simp only [cycle, Fin.ext_iff]; omega

-- K_{m,n} on Fin (m+n): one end below m, the other not
def completeBipartite (m n : ℕ) : SimpleGraph (Fin (m + n)) where
  Adj u v := (u.val < m ∧ m ≤ v.val) ∨ (v.val < m ∧ m ≤ u.val)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

-- student's bipartition: every vertex in exactly one part, every edge crossing
def IsBipartition {V : Type} (G : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ u v, G.Adj u v → (P u ↔ ¬ P v)

-- even cycles: parity is a bipartition (n odd gives n + 3 even)
theorem cycle_bipartition (m : ℕ) :
    IsBipartition (cycle (2 * m + 1)) (fun v => v.val % 2 = 0) := by
  intro u v h
  simp only [cycle] at h
  omega

/-! ## §8 isomorphism -/

structure Iso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_adj : ∀ u v, G.Adj u v ↔ H.Adj (toFun u) (toFun v)

def P4 : SimpleGraph (Fin 4) := (path4).toSimpleGraph
instance : DecidableRel P4.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

-- the same path drawn 1 – 3 – 0 – 2
def P4' : SimpleGraph (Fin 4) where
  Adj i j := (i.val, j.val) ∈ [(1,3),(3,1),(3,0),(0,3),(0,2),(2,0)]
  symm := ⟨fun i j h => by revert i j; decide⟩
  loopless := ⟨fun i h => by revert i; decide⟩
instance : DecidableRel P4'.Adj := fun i j => inferInstanceAs (Decidable (_ ∈ _))

def relabel : Fin 4 → Fin 4 := fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 0 else 2
def unlabel : Fin 4 → Fin 4 := fun i => if i = 1 then 0 else if i = 3 then 1 else if i = 0 then 2 else 3

def isoP4 : Iso P4 P4' where
  toFun := relabel
  invFun := unlabel
  left_inv := by decide
  right_inv := by decide
  map_adj := by decide

-- the handoff to Mathlib's ≃g
def Iso.toRelIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : Iso G H) : G ≃g H where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := (e.map_adj _ _).symm

-- degree is an invariant, through §3's counting by injective image
theorem Iso.degree_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : Iso G H) (v : Fin n) :
    H.degree (e.toFun v) = G.degree v := by
  rw [← deg_eq_degree, ← deg_eq_degree, deg, deg]
  have inj : Function.Injective e.toFun := fun a b h => by
    rw [← e.left_inv a, ← e.left_inv b, h]
  have : univ.filter (fun w => H.Adj (e.toFun v) w) = (univ.filter (fun w => G.Adj v w)).image e.toFun := by
    ext w
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨e.invFun w, ?_, e.right_inv w⟩
      rw [mem_filter, e.map_adj, e.right_inv]
      exact ⟨mem_univ _, h⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_filter] at hx
      exact ⟨mem_univ _, (e.map_adj v x).mp hx.2⟩
  rw [this, card_image_of_injective _ inj]

-- the star K_{1,3}: centre 0
def star : SimpleGraph (Fin 4) where
  Adj i j := (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩
instance : DecidableRel star.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

theorem star_not_iso_path : Iso star P4 → False := by
  intro e
  have h := e.degree_eq 0
  have h3 : star.degree 0 = 3 := by decide
  have hle : ∀ v, P4.degree v ≤ 2 := by decide
  have := hle (e.toFun 0)
  omega

/-! ## §9 connectivity: a supplied closed-set lemma, then components -/

-- supplied (library module): the vertices reachable from a closed set stay in it
theorem reachable_closed {V : Type} {G : SimpleGraph V} (S : V → Prop)
    (hS : ∀ u v, G.Adj u v → S u → S v) {u v : V} (h : G.Reachable u v) (hu : S u) : S v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hS _ _ hadj hu)

def twoEdges : SimpleGraph (Fin 4) where
  Adj i j := (i.val + j.val = 1) ∨ (i.val + j.val = 5)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

theorem twoEdges_not_connected : ¬ twoEdges.Connected := by
  intro hc
  have := reachable_closed (G := twoEdges) (fun v => v.val < 2)
    (fun u v h hu => by simp only [twoEdges] at *; omega) (hc.preconnected 0 2)
  simp at this

theorem twoEdges_components : twoEdges.connectedComponentMk 0 ≠ twoEdges.connectedComponentMk 2 := by
  rw [Ne, SimpleGraph.ConnectedComponent.eq]
  intro h
  have := reachable_closed (G := twoEdges) (fun v => v.val < 2)
    (fun u v h hu => by simp only [twoEdges] at *; omega) h
  simp at this

/-! ## §10 Euler: K4 has no Euler trail at all -/

theorem K4_no_euler {u v : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk u v) : ¬ p.IsEulerian := by
  intro hp
  have := hp.card_filter_odd_degree rfl
  have h4 : #({v | Odd ((⊤ : SimpleGraph (Fin 4)).degree v)} : Finset (Fin 4)) = 4 := by
    simp only [degree_top]; decide
  omega

/-! ## §11 distance: the goal problem -/

def w03 : P4.Walk 0 3 :=
  .cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2) (.cons (by decide : P4.Adj 2 3) .nil))

theorem dist_P4_0_3 : P4.dist 0 3 = 3 := by
  have hup : P4.dist 0 3 ≤ 3 := SimpleGraph.dist_le w03
  obtain ⟨w, hw⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (⟨w03⟩ : P4.Reachable 0 3)
  by_contra hne
  have hlt : w.length < 3 := by omega
  have h0 := w.getVert_zero
  have hL := w.getVert_length
  obtain hl | hl | hl : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 := by omega
  · rw [hl, h0] at hL
    exact absurd hL (by decide)
  · have a := w.adj_getVert_succ (i := 0) (by omega)
    rw [h0, zero_add, ← hl, hL] at a
    exact absurd a (by decide)
  · have a1 := w.adj_getVert_succ (i := 0) (by omega)
    have a2 := w.adj_getVert_succ (i := 1) (by omega)
    rw [h0, zero_add] at a1
    rw [show 1 + 1 = w.length by omega, hL] at a2
    revert a1 a2
    generalize w.getVert 1 = a
    revert a
    decide

/-! ## §12 coloring -/

def IsProperColoring {V : Type} (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def toColoring {V : Type} {G : SimpleGraph V} {k : ℕ} (c : V → Fin k) (h : IsProperColoring G k c) :
    G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c (fun hadj => h _ _ hadj)

theorem cycle_colorable_two (m : ℕ) : (cycle (2 * m + 1)).Colorable 2 :=
  ⟨toColoring (fun v => ⟨v.val % 2, by omega⟩) (fun u v h => by
    simp only [cycle] at h; simp only [Ne, Fin.ext_iff]; omega)⟩

theorem C5_not_two (c : Fin 5 → Fin 2) : ¬ IsProperColoring (cycle 2) 2 c := by
  intro h
  have h01 := h 0 1 (by simp [cycle])
  have h12 := h 1 2 (by simp [cycle])
  have h23 := h 2 3 (by simp [cycle])
  have h34 := h 3 4 (by simp [cycle])
  have h40 := h 4 0 (by simp [cycle])
  revert h01 h12 h23 h34 h40
  generalize c 0 = a; generalize c 1 = b; generalize c 2 = d; generalize c 3 = e; generalize c 4 = f
  omega

-- candidate replacements, with reference proofs
def above (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.2 < p.1)

theorem image_swap_below (n : ℕ) : (below n).image Prod.swap = above n := by
  ext ⟨a, b⟩
  rw [mem_image, above, mem_filter]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rw [below, mem_filter] at hxy
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨mem_univ _, hxy.2⟩
  · rintro ⟨-, h⟩
    exact ⟨(b, a), by rw [below, mem_filter]; exact ⟨mem_univ _, h⟩, rfl⟩

theorem card_above (n : ℕ) : #(above n) = #(below n) := by
  rw [← image_swap_below, card_image_of_injective _ Prod.swap_injective]

theorem Graph.ext_adj {V : Type} {G H : Graph V} (h : G.Adj = H.Adj) : G = H := by
  cases G; cases H
  simp only at h
  subst h
  rfl

theorem toSimpleGraph_injective {V : Type} {G H : Graph V}
    (h : G.toSimpleGraph = H.toSimpleGraph) : G = H := by
  apply Graph.ext_adj
  have := congrArg SimpleGraph.Adj h
  exact this

theorem degree_add_degree_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v + Gᶜ.degree v = n - 1 := by
  rw [← deg_eq_degree, ← deg_eq_degree, deg, deg]
  have hd : Disjoint (univ.filter (fun w => G.Adj v w)) (univ.filter (fun w => Gᶜ.Adj v w)) := by
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_filter] at h1 h2
    rw [SimpleGraph.compl_adj] at h2
    exact h2.2.2 h1.2
  have hu : univ.filter (fun w => G.Adj v w) ∪ univ.filter (fun w => Gᶜ.Adj v w) = univ.erase v := by
    ext w
    rw [mem_union, mem_filter, mem_filter, mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h, -⟩)
      · exact ⟨fun e => (toGraph G).ne_of_adj h e.symm, mem_univ _⟩
      · exact ⟨fun e => h e.symm, mem_univ _⟩
    · rintro ⟨hne, -⟩
      by_cases h : G.Adj v w
      · exact Or.inl ⟨mem_univ _, h⟩
      · exact Or.inr ⟨mem_univ _, fun e => hne e.symm, h⟩
  rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]


-- §9 candidates
theorem P4_reach_0_3 : P4.Reachable 0 3 :=
  ⟨.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2) (.cons (by decide : P4.Adj 2 3) .nil))⟩

theorem P4_connected : P4.Connected := by
  have h : ∀ v, P4.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact ⟨.cons (by decide : P4.Adj 0 1) .nil⟩
    · exact ⟨.cons (by decide : P4.Adj 0 1) (.cons (by decide : P4.Adj 1 2) .nil)⟩
    · exact P4_reach_0_3
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem second_vertex {v : Fin 4} (w : P4.Walk 0 v) (hw : 0 < w.length) : w.getVert 1 = 1 := by
  have a := w.adj_getVert_succ (i := 0) hw
  rw [w.getVert_zero, zero_add] at a
  revert a
  generalize w.getVert 1 = x
  revert x
  decide

-- §11 candidates
theorem twoEdges_dist_0_2 : twoEdges.dist 0 2 = 0 := by
  apply SimpleGraph.dist_eq_zero_of_not_reachable
  intro h
  have := reachable_closed (G := twoEdges) (fun v => v.val < 2)
    (fun u v h hu => by simp only [twoEdges] at *; omega) h
  simp at this

theorem dist_triangle' {V : Type} {G : SimpleGraph V} (hG : G.Connected) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hG u v)
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hG v w)
  calc G.dist u w ≤ (p.append q).length := SimpleGraph.dist_le _
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

theorem triangle_fails : ¬ (twoEdges.dist 0 1 ≤ twoEdges.dist 0 2 + twoEdges.dist 2 1) := by
  have h01 : twoEdges.dist 0 1 = 1 := by
    rw [SimpleGraph.dist_eq_one_iff_adj]; exact Or.inl rfl
  have h21 : twoEdges.dist 2 1 = 0 := by
    apply SimpleGraph.dist_eq_zero_of_not_reachable
    intro h
    have := reachable_closed (G := twoEdges) (fun v => 2 ≤ v.val)
      (fun u v h hu => by simp only [twoEdges] at *; omega) h
    simp at this
  rw [h01, twoEdges_dist_0_2, h21]
  omega



-- further exercises of the plan
theorem path4_nbrs_zero (w : Fin 4) : path4.Adj 0 w ↔ w = 1 := by
  rw [Fin.ext_iff]
  constructor
  · intro h
    cases h with
    | inl h => simp only [Fin.val_zero] at h; omega
    | inr h => simp only [Fin.val_zero] at h; omega
  · intro h
    left
    simp only [Fin.val_zero]
    omega

theorem below_or_swap {n : ℕ} {a b : Fin n} (h : a ≠ b) : (a, b) ∈ below n ∨ (b, a) ∈ below n := by
  rw [below, mem_filter, mem_filter]
  obtain hlt | hlt : a < b ∨ b < a := by omega
  · exact Or.inl ⟨mem_univ _, hlt⟩
  · exact Or.inr ⟨mem_univ _, hlt⟩

theorem sum_indicator_evens (n : ℕ) : ∑ k ∈ range (2 * n), (if k % 2 = 0 then 1 else 0) = n := by
  rw [← card_filter]
  exact card_evensBelow n

theorem compl_regular {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ∀ v, G.degree v = k) :
    ∀ v, Gᶜ.degree v = n - 1 - k := by
  intro v
  have := degree_add_degree_compl G v
  rw [h v] at this
  omega

theorem completeBipartite_bipartition (m n : ℕ) :
    IsBipartition (completeBipartite m n) (fun v => v.val < m) := by
  intro u v h
  simp only [completeBipartite] at h
  omega

theorem even_degree_of_euler_circuit {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u : Fin n} (p : G.Walk u u) (hp : p.IsEulerian) (x : Fin n) : Even (G.degree x) :=
  hp.even_degree_iff.mpr (fun h => absurd rfl h)

theorem K4_no_euler' {u v : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk u v) : ¬ p.IsEulerian := by
  intro hp
  have := hp.card_filter_odd_degree rfl
  have h4 : #({v | Odd ((⊤ : SimpleGraph (Fin 4)).degree v)} : Finset (Fin 4)) = 4 := by decide
  omega

theorem complete_not_colorable (n : ℕ) (c : Fin (n + 1) → Fin n) :
    ¬ IsProperColoring (⊤ : SimpleGraph (Fin (n + 1))) n c := by
  intro h
  obtain ⟨a, b, hab, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  exact h a b hab hc


-- §10 P2 on the subject's own cycle: a Hamilton cycle in cycle 1 (four vertices)
instance : DecidableRel (cycle 1).Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

def cyc4 : (cycle 1).Walk 0 0 :=
  .cons (by decide : (cycle 1).Adj 0 1) (.cons (by decide : (cycle 1).Adj 1 2)
    (.cons (by decide : (cycle 1).Adj 2 3) (.cons (by decide : (cycle 1).Adj 3 0) .nil)))

theorem cyc4_isHamiltonianCycle : cyc4.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  constructor
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]; decide
    · simp [cyc4]
    · decide
  · intro a; fin_cases a <;> rfl

-- §10 P1: a Hamilton path in P4
def hamP4 : P4.Walk 0 3 := w03

theorem hamP4_isHamiltonian : hamP4.IsHamiltonian := by
  intro a; fin_cases a <;> rfl


-- §4 warm-up: a double sum, the diagonal of a square
theorem diagonal_sum (n : ℕ) : ∑ q : Fin n × Fin n, (if q.1 = q.2 then 1 else 0) = n := by
  rw [Fintype.sum_prod_type]
  simp

-- not a problem: `simp` closes it (the rectangle), explained in §4's prose
theorem rectangle_sum (m n : ℕ) : ∑ q : Fin m × Fin n, (1 : ℕ) = m * n := by
  rw [Fintype.sum_prod_type]; simp

-- §9 walk operations: reversing, and joining with lengths added
theorem P4_reach_3_0 : P4.Reachable 3 0 := ⟨w03.reverse⟩

theorem walk_join {V : Type} {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    ∃ r : G.Walk u w, r.length = p.length + q.length :=
  ⟨p.append q, SimpleGraph.Walk.length_append p q⟩

-- §12 without `classical`: the two directions of "bipartite iff 2-colorable"
theorem bipartition_of_colorable {V : Type} {G : SimpleGraph V} (h : G.Colorable 2) :
    ∃ P : V → Prop, IsBipartition G P := by
  obtain ⟨c⟩ := h
  refine ⟨fun v => c v = 0, fun u v huv => ?_⟩
  have := c.valid huv
  have hu := (c u).isLt
  have hv := (c v).isLt
  simp only [Fin.ext_iff] at *
  omega

theorem colorable_of_bipartition {V : Type} {G : SimpleGraph V} (P : V → Prop) [DecidablePred P]
    (h : IsBipartition G P) : G.Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if P v then 0 else 1) (fun {u v} huv => ?_)⟩
  have := h u v huv
  by_cases hu : P u
  · have hv : ¬ P v := this.mp hu
    rw [if_pos hu, if_neg hv]
    decide
  · have hv : P v := by
      by_contra hv
      exact hu (this.mpr hv)
    rw [if_neg hu, if_pos hv]
    decide

end GraphTheory
