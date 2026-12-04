/-
Copyright (c) 2026 Amey Bharambe. All rights reserved.
Released under CC-BY-4.0 license as described in the file MyContent/GraphTheory/LICENSE.
Authors: Amey Bharambe
-/
import MyContent.GraphTheory.Graphs
import MyContent.GraphTheory.SimpleGraphs
import MyContent.GraphTheory.Degree
import MyContent.GraphTheory.Connectivity
import MyContent.GraphTheory.Bipartition
import MyContent.GraphTheory.Isomorphism
import MyContent.GraphTheory.Distance
import MyContent.GraphTheory.Trees
import MyContent.GraphTheory.Euler
import MyContent.GraphTheory.Counting
import MyContent.GraphTheory.Coloring
import MyContent.GraphTheory.SpecialGraphs
import MyContent.GraphTheory.Invariants
import MyContent.GraphTheory.Handshaking
/-! @subject graphtheory
@title Graph Theory

@reference Kenneth H. Rosen, Discrete Mathematics and Its Applications, 8th ed. (McGraw-Hill, 2019), Chapter 10, Graphs. https://www.mheducation.com/highered/product/discrete-mathematics-and-its-applications-rosen.html

@author Amey Bharambe
@license CC-BY-4.0
Graph theory studies how things are connected: vertices joined by edges. This subject is written
for computer science students, so its early sections favor what a computer scientist needs first:
networks of machines and the walks a message takes through them, connectivity, distance, and
trees and directed graphs, which every computer science curriculum puts in its core. You will
define graphs and meet Mathlib's, count neighbors and degrees, follow walks and decide whether a
network is connected, split graphs into two sides and two colors, tell graphs apart by
isomorphism, measure distance, and work with trees. Then come Euler trails and Hamilton paths,
counting, coloring, and special families of graphs. The subject ends with your own proof, in Lean,
of the handshaking theorem: the degrees of a graph add up to twice its edges.


-/
