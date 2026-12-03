module

public import Erdos600.Defs
public import Erdos600.RuzsaSzemeredi

/-!
# Erdős Problem 600: the proof of the theorem of `Challenge.lean`

`Erdos600Unconditional.ruzsa_szemeredi_upper_bound` proves the bound for the definitions of
`Erdos600.RuzsaSzemeredi`. `eFunction_eq` shows that they give the same `eFunction` as the
definitions of `Challenge.lean`, copied in `Erdos600.Defs`.
-/

public section

open Filter
open scoped Topology

namespace Erdos600Unconditional

/-- The two definitions of `trianglesContaining` agree on graphs with vertex set `Fin n`. -/
theorem trianglesContaining_eq {n : ℕ} (G : SimpleGraph (Fin n)) (uv : Sym2 (Fin n)) :
    G.trianglesContaining uv = trianglesContaining G uv := by
  ext t
  simp only [SimpleGraph.trianglesContaining, trianglesContaining, Finset.mem_filter,
    SimpleGraph.mem_cliqueFinset_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ h ?_, fun h x hx ↦ h ?_⟩ <;>
    simpa only [Sym2.mem_toFinset] using hx

/-- The two definitions of `eFunction` agree. -/
theorem eFunction_eq (n r : ℕ) : Erdos600.eFunction n r = eFunction n r := by
  unfold Erdos600.eFunction eFunction Erdos600.Erdos600Prop Erdos600Prop
  simp only [trianglesContaining_eq]

end Erdos600Unconditional

namespace Erdos600

theorem erdos_600.variants.ruzsa_szemeredi_upper_bound :
    ∀ r : ℕ, (fun (n : ℕ) ↦ (eFunction n r : ℝ)) =o[atTop] (fun (n : ℕ) ↦ (n : ℝ)^2) := by
  intro r
  have h : (fun (n : ℕ) ↦ (eFunction n r : ℝ)) =
      fun (n : ℕ) ↦ (Erdos600Unconditional.eFunction n r : ℝ) :=
    funext fun n ↦ by rw [Erdos600Unconditional.eFunction_eq]
  rw [h]
  exact Erdos600Unconditional.ruzsa_szemeredi_upper_bound r

end Erdos600

end
