"""Which proposed exercises does one tactic close? (polya-author, rule 16)

Appends each statement below to plans/probes/Course.lean, once per tactic, compiles it, and
prints every statement a single tactic proves. Run from the project root:

    python plans/probes/onetactic.py

Expect the five statements marked "not a problem" in Course.lean, and nothing else.
"""
import os
import re
import subprocess
import sys

TACTICS = ["simp", "decide", "aesop", "grind", "omega", "rfl", "simp_all"]
G = "{n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]"
TARGETS = {
    # marked "not a problem" in Course.lean: expected to close
    "image_swap_product": "(s t : Finset ℕ) : (s ×ˢ t).image Prod.swap = t ×ˢ s",
    "degree_top": "(n : ℕ) (v : Fin n) : (⊤ : SimpleGraph (Fin n)).degree v = n - 1",
    "compl_toSimpleGraph": "{V : Type} (G : Graph V) : G.compl.toSimpleGraph = G.toSimpleGraphᶜ",
    "le_top": "{V : Type} (G : SimpleGraph V) : G ≤ ⊤",
    "rectangle_sum": "(m n : ℕ) : ∑ q : Fin m × Fin n, (1 : ℕ) = m * n",
    # the plan's exercises: expected not to close
    "compl_compl_adj": "{V : Type} (G : Graph V) (u v : V) : G.compl.compl.Adj u v ↔ G.Adj u v",
    "toSimpleGraph_injective": "{V : Type} {G H : Graph V} (h : G.toSimpleGraph = H.toSimpleGraph) : G = H",
    "evensBelow_eq_image": "(n : ℕ) : evensBelow (2 * n) = (range n).image (fun j => 2 * j)",
    "card_evensBelow": "(n : ℕ) : #(evensBelow (2 * n)) = n",
    "disjoint_evens_odds": "(n : ℕ) : Disjoint (evensBelow n) (oddsBelow n)",
    "image_swap_below": "(n : ℕ) : (below n).image Prod.swap = above n",
    "card_above": "(n : ℕ) : #(above n) = #(below n)",
    "offDiag_split": "(n : ℕ) : univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) = below n ∪ (below n).image Prod.swap",
    "card_le_pairs": "(n : ℕ) : #(univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2)) = ∑ i : Fin n, #(univ.filter (fun j => i ≤ j))",
    "deg_eq_degree": f"{G} (v : Fin n) : deg G v = G.degree v",
    "degree_add_degree_compl": f"{G} (v : Fin n) : G.degree v + Gᶜ.degree v = n - 1",
    "mem_edges_or_swap": f"{G} {{u v : Fin n}} (h : G.Adj u v) : (u, v) ∈ edges G ∨ (v, u) ∈ edges G",
    "pairs_eq_union": f"{G} : pairs G = edges G ∪ (edges G).image Prod.swap",
    "disjoint_edges_swap": f"{G} : Disjoint (edges G) ((edges G).image Prod.swap)",
    "card_pairs": f"{G} : #(pairs G) = ∑ u, G.degree u",
    "handshake": f"{G} : ∑ u, G.degree u = 2 * #(edges G)",
    "two_mul_regular": f"{G} (k : ℕ) (h : ∀ v, G.degree v = k) : 2 * #(edges G) = n * k",
    "no_cubic_on_five": "(G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] : ¬ ∀ v, G.degree v = 3",
    "cycle_two_neighbours": "(n : ℕ) (v : Fin (n + 3)) : ∃ a b, a ≠ b ∧ ∀ w, (cycle n).Adj v w ↔ w = a ∨ w = b",
    "cycle_bipartition": "(m : ℕ) : IsBipartition (cycle (2 * m + 1)) (fun v => v.val % 2 = 0)",
    "isoP4": ": Nonempty (Iso P4 P4')",
    "Iso_degree_eq": "{n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : Iso G H) (v : Fin n) : H.degree (e.toFun v) = G.degree v",
    "star_not_iso_path": ": Iso star P4 → False",
    "P4_reach_0_3": ": P4.Reachable 0 3",
    "P4_connected": ": P4.Connected",
    "second_vertex": "{v : Fin 4} (w : P4.Walk 0 v) (hw : 0 < w.length) : w.getVert 1 = 1",
    "twoEdges_not_connected": ": ¬ twoEdges.Connected",
    "twoEdges_components": ": twoEdges.connectedComponentMk 0 ≠ twoEdges.connectedComponentMk 2",
    "same_comp_0_1": ": twoEdges.connectedComponentMk 0 = twoEdges.connectedComponentMk 1",
    "K4_no_euler": "{u v : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk u v) : ¬ p.IsEulerian",
    "twoEdges_dist_0_2": ": twoEdges.dist 0 2 = 0",
    "dist_triangle": "{V : Type} {G : SimpleGraph V} (hG : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w",
    "triangle_fails": ": ¬ (twoEdges.dist 0 1 ≤ twoEdges.dist 0 2 + twoEdges.dist 2 1)",
    "dist_P4_0_3": ": P4.dist 0 3 = 3",
    "cycle_colorable_two": "(m : ℕ) : (cycle (2 * m + 1)).Colorable 2",
    "path4_nbrs_zero": "(w : Fin 4) : path4.Adj 0 w ↔ w = 1",
    "below_or_swap": "{n : ℕ} {a b : Fin n} (h : a ≠ b) : (a, b) ∈ below n ∨ (b, a) ∈ below n",
    "sum_indicator_evens": "(n : ℕ) : ∑ k ∈ range (2 * n), (if k % 2 = 0 then 1 else 0) = n",
    "compl_regular": "{n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ∀ v, G.degree v = k) : ∀ v, Gᶜ.degree v = n - 1 - k",
    "completeBipartite_bipartition": "(m n : ℕ) : IsBipartition (completeBipartite m n) (fun v => v.val < m)",
    "even_degree_of_euler_circuit": "{n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u : Fin n} (p : G.Walk u u) (hp : p.IsEulerian) (x : Fin n) : Even (G.degree x)",
    "complete_not_colorable": "(n : ℕ) (c : Fin (n + 1) → Fin n) : ¬ IsProperColoring (⊤ : SimpleGraph (Fin (n + 1))) n c",
    "card_image_swap_edges": f"{G} : #((edges G).image Prod.swap) = #(edges G)",
    "cyc4_isHamiltonianCycle": ": cyc4.IsHamiltonianCycle",
    "hamP4_isHamiltonian": ": hamP4.IsHamiltonian",
    "diagonal_sum": "(n : ℕ) : ∑ q : Fin n × Fin n, (if q.1 = q.2 then 1 else 0) = n",
    "P4_reach_3_0": ": P4.Reachable 3 0",
    "walk_join": "{V : Type} {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) : ∃ r : G.Walk u w, r.length = p.length + q.length",
    "bipartition_of_colorable": "{V : Type} {G : SimpleGraph V} (h : G.Colorable 2) : ∃ P : V → Prop, IsBipartition G P",
    "colorable_of_bipartition": "{V : Type} {G : SimpleGraph V} (P : V → Prop) [DecidablePred P] (h : IsBipartition G P) : G.Colorable 2",
    "C5_not_two": "(c : Fin 5 → Fin 2) : ¬ IsProperColoring (cycle 2) 2 c",
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    src = open(os.path.join(here, "Course.lean"), encoding="utf-8").read()
    body = src[: src.rindex("end GraphTheory")]
    out, where = [body], {}
    line = body.count("\n") + 1
    for name, stmt in TARGETS.items():
        for t in TACTICS:
            out.append(f"example {stmt} := by {t}\n")
            where[line] = f"{name}: {t}"
            line += 1
    out.append("end GraphTheory\n")
    tmp = os.path.join(here, "_onetactic.lean")
    open(tmp, "w", encoding="utf-8").write("".join(out))
    try:
        r = subprocess.run(["lake", "env", "lean", "-DmaxErrors=100000", tmp],
                           capture_output=True, text=True, encoding="utf-8")
    finally:
        os.remove(tmp)
    text = r.stdout + r.stderr
    errs = {int(m) for m in re.findall(r"_onetactic\.lean:(\d+):\d+: error", text)}
    first = min(where)
    if any(e < first for e in errs):
        print("Course.lean itself fails; fix it first", file=sys.stderr)
        return 1
    closes = [v for k, v in sorted(where.items()) if k not in errs]
    print("\n".join(closes) if closes else "no statement closes with one tactic")
    print(f"({len(TARGETS)} statements x {len(TACTICS)} tactics)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
