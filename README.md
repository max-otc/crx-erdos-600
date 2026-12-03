# crx-erdos-600: the Ruzsa–Szemerédi bound in Erdős Problem 600

Lean 4 proof of `erdos_600.variants.ruzsa_szemeredi_upper_bound`, the solved variant of
[Erdős Problem 600](https://www.erdosproblems.com/600) in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/600.lean).

Let `e(n, r)` be the least `e` such that every graph on `n` vertices with at least `e` edges, each
edge in at least one triangle, has an edge in at least `r` triangles. For every fixed `r`,
`e(n, r) = o(n²)`.

- `Challenge.lean`: the statement and its definitions, copied from Formal Conjectures, over Mathlib alone.
- `Solution.lean`: its proof. `Erdos600/RuzsaSzemeredi.lean`: the development, from the triangle removal lemma of Mathlib.
- Lean `v4.35.0`, Mathlib `56a00585`. No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Parts (i) and (ii) of the problem are open. This repository does not claim them.

## Credits

- The theorem: I. Z. Ruzsa and E. Szemerédi, *Triple systems with no six points carrying three
  triangles*, Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely, 1976), Vol. II, Colloq. Math.
  Soc. János Bolyai 18 (1978), 939–945.
- The problem: P. Erdős, *Some problems on finite and infinite graphs*, Logic and combinatorics
  (Arcata, 1985), Contemp. Math. 65 (1987), 223–228; [erdosproblems.com/600](https://www.erdosproblems.com/600) (T. F. Bloom).
- The formal statement: the Formal Conjectures authors
  ([`600.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/600.lean),
  pull request #3996 by Zachary Feng).
- The triangle removal lemma: Yaël Dillies and Bhavik Mehta, Mathlib, `SimpleGraph.triangle_removal`.
- The first Lean proof of this statement: Left to Solve user senamakel, 27 Nov 2026
  ([problem page](https://lefttosolve.com/p/Erdos600.erdos_600.variants.ruzsa_szemeredi_upper_bound)).
  This repository is an independent formalization.

## Use of AI

The Lean development was written by AI systems (Claude models, Anthropic) in a research process run
by [CRX](https://crxfx.com).
