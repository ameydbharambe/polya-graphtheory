/-
Is Mathlib's handshaking theorem outside the subject's fence? Checked by module, not by one
name: the fence's imports, then whether the module that proves it (DegreeSum) is loaded, and a
scan of every SimpleGraph declaration whose name relates degrees to sums, darts, parity or edge
counts. Expect `DegreeSum loaded: false`, no project module, and no sum-of-degrees theorem in
the list.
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

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"DegreeSum loaded: {(env.getModuleIdx? `Mathlib.Combinatorics.SimpleGraph.DegreeSum).isSome}"
  IO.println s!"Bipartite loaded: {(env.getModuleIdx? `Mathlib.Combinatorics.SimpleGraph.Bipartite).isSome}"
  -- the whole environment: every module these imports load, and none of the project's
  let mods := env.header.moduleNames
  IO.println s!"modules loaded: {mods.size}; of this project (MyContent.*): {(mods.filter (fun m => m.toString.startsWith "MyContent")).size}"
  -- the planned library module MyContent.GraphLemmas imports only this one, already loaded,
  -- so it adds itself and nothing else
  IO.println s!"GraphLemmas's one import loaded: {(env.getModuleIdx? `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected).isSome}"
  -- the parity-of-sums lemma the odd-degree corollary would need
  IO.println s!"Algebra.BigOperators.Ring.Nat loaded: {(env.getModuleIdx? `Mathlib.Algebra.BigOperators.Ring.Nat).isSome}"
  let has (s t : String) := (s.splitOn t).length > 1
  let mut out := #[]
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.startsWith "SimpleGraph." && !n.isInternal &&
       ((has s "degree" && (has s "sum" || has s "card_edge" || has s "dart" || has s "even" || has s "odd"))
        || has s "card_dart" || has s "twice" || has s "dart_card" || has s "card_edgeFinset") then
      out := out.push s
  IO.println (out.qsort (· < ·)).toList
