/-
Copyright 2026 The Formal Conjectures Authors.
Modifications copyright 2026 CRX.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 600: the Ruzsa–Szemerédi upper bound

Let `e(n, r)` be the least `e` such that every graph on `n` vertices with at least `e` edges, each
edge in at least one triangle, has an edge in at least `r` triangles. Ruzsa and Szemerédi [RuSz78]
proved that `e(n, r) = o(n²)` for every fixed `r` (https://www.erdosproblems.com/600). This file
states that bound.

`SimpleGraph.trianglesContaining` is copied from google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`. `Erdos600Prop`, `eFunction`
and `erdos_600.variants.ruzsa_szemeredi_upper_bound` are copied from
`FormalConjectures/ErdosProblems/600.lean` (Apache-2.0). The Formal Conjectures attribute line
`@[category research solved, AMS 5]` is omitted. Parts (i) and (ii) of the problem are open and
are not claimed here.

[RuSz78] Ruzsa, I. Z. and Szemerédi, E., _Triple systems with no six points carrying three
triangles_. Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely, 1976), Vol. II (1978),
939-945.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SimpleGraph

open scoped Classical in
/-- The triangles of `G` containing the edge `uv`, that is, the `3`-cliques of `G` whose vertex
set contains both endpoints of `uv`. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)

end SimpleGraph

namespace Erdos600

open scoped Classical in
/--
Let $e(n,r)$ be minimal such that every graph on $n$ vertices with at least $e(n,r)$ edges,
each edge contained in at least one triangle, must have an edge contained in at least
$r$ triangles.
-/
def Erdos600Prop (n : ℕ) (e : ℕ) (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≥ e →
  (∀ uv ∈ G.edgeFinset, (G.trianglesContaining uv).Nonempty) →
  ∃ uv ∈ G.edgeFinset, r ≤ (G.trianglesContaining uv).card

noncomputable def eFunction (n : ℕ) (r : ℕ) : ℕ := sInf {e : ℕ | Erdos600Prop n e r}

/--
Ruzsa and Szemerédi [RuSz78] proved that $e(n,r)=o(n^2)$ for any fixed $r$.
-/
theorem erdos_600.variants.ruzsa_szemeredi_upper_bound :
    ∀ r : ℕ, (fun (n : ℕ) ↦ (eFunction n r : ℝ)) =o[atTop] (fun (n : ℕ) ↦ (n : ℝ)^2) := by
  sorry

end Erdos600

end
