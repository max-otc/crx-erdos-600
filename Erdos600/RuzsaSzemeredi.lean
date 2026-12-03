module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Erdős Problem 600: the Ruzsa–Szemerédi upper bound from the triangle removal lemma

`ruzsa_szemeredi_upper_bound`: `e(n, r) = o(n²)` for every fixed `r`, where `e(n, r)` is the least
`e` such that every graph on `n` vertices with at least `e` edges, each edge in at least one
triangle, has an edge in at least `r` triangles.

Proof. Take a graph `H` on `n` vertices with `e(n, r) - 1` edges, each edge in at least one and at
most `r - 1` triangles. Then `H` has at most `r n²` triangles, which is fewer than `δ n³` for large
`n`. The triangle removal lemma of Mathlib (`SimpleGraph.triangle_removal`) removes fewer than
`η n²` edges to make `H` triangle-free. Every edge of `H` lies in a triangle that contains a removed
edge, so `|E(H)| ≤ 6 r · (removed edges) < 6 r η n²`.

The definitions in this file restate those of `Erdos600.Defs` with a `DecidableEq` argument;
`Solution.lean` proves that the two `eFunction`s are equal.
-/

@[expose] public section

open Filter Asymptotics Finset SimpleGraph

namespace Erdos600Unconditional

open scoped Classical

noncomputable def trianglesContaining {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)

def Erdos600Prop (n : ℕ) (e : ℕ) (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≥ e →
  (∀ uv ∈ G.edgeFinset, (trianglesContaining G uv).Nonempty) →
  ∃ uv ∈ G.edgeFinset, r ≤ (trianglesContaining G uv).card

noncomputable def eFunction (n : ℕ) (r : ℕ) : ℕ :=
  sInf {e : ℕ | Erdos600Prop n e r}

lemma erdos600Prop_nonempty (n r : ℕ) : {e : ℕ | Erdos600Prop n e r}.Nonempty := by
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, ?_⟩
  intro G hcard _
  have hle : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  omega

lemma erdos600Prop_eFunction (n r : ℕ) : Erdos600Prop n (eFunction n r) r :=
  Nat.sInf_mem (erdos600Prop_nonempty n r)

lemma not_erdos600Prop_zero (n r : ℕ) : ¬ Erdos600Prop n 0 r := by
  intro h
  have hbot := h (⊥ : SimpleGraph (Fin n)) (Nat.zero_le _) (by simp)
  rcases hbot with ⟨uv, huv, _⟩
  simp at huv

lemma eFunction_pos (n r : ℕ) : 1 ≤ eFunction n r := by
  by_contra h
  have h0 : eFunction n r = 0 := by omega
  have hmem := erdos600Prop_eFunction n r
  rw [h0] at hmem
  exact not_erdos600Prop_zero n r hmem

lemma exists_extremal_graph (n r : ℕ) :
    ∃ H : SimpleGraph (Fin n),
      eFunction n r - 1 ≤ H.edgeFinset.card ∧
      (∀ uv ∈ H.edgeFinset, (trianglesContaining H uv).Nonempty) ∧
      (∀ uv ∈ H.edgeFinset, (trianglesContaining H uv).card < r) := by
  have hpos := eFunction_pos n r
  have hlt : eFunction n r - 1 < eFunction n r := by omega
  have hnot : ¬ Erdos600Prop n (eFunction n r - 1) r :=
    fun h ↦ not_le.mpr hlt (Nat.sInf_le h)
  unfold Erdos600Prop at hnot
  push Not at hnot
  exact hnot


/-! ### Part 4: Unconditional Ruzsa–Szemerédi Upper Bound via Mathlib's Triangle Removal Lemma -/

lemma edgeFinset_card_le_sq {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.edgeFinset.card ≤ n ^ 2 := by
  have h1 : 2 * H.edgeFinset.card = ∑ v : Fin n, H.degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
  have h2 : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, n :=
    Finset.sum_le_sum fun v _ ↦ (H.degree_lt_card_verts v).le.trans (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  nlinarith

lemma card_cliqueFinset_three_le_of_edge_bound {n r : ℕ} (H : SimpleGraph (Fin n))
    (hmax : ∀ uv ∈ H.edgeFinset, (trianglesContaining H uv).card < r) :
    (H.cliqueFinset 3).card ≤ r * n ^ 2 := by
  have hsub : H.cliqueFinset 3 ⊆ H.edgeFinset.biUnion (trianglesContaining H) := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨a, b, c, hab, _, _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, ?_⟩
    rw [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, ‹_›, ‹_›, rfl⟩, ?_⟩
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  calc (H.cliqueFinset 3).card
      ≤ (H.edgeFinset.biUnion (trianglesContaining H)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.edgeFinset, (trianglesContaining H e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ H.edgeFinset, r := Finset.sum_le_sum fun e he ↦ (hmax e he).le
    _ = H.edgeFinset.card * r := by simp
    _ ≤ n ^ 2 * r := Nat.mul_le_mul_right r (edgeFinset_card_le_sq H)
    _ = r * n ^ 2 := Nat.mul_comm _ _

lemma edgeFinset_card_le_six_mul_deleted {n r : ℕ} {H G' : SimpleGraph (Fin n)}
    [DecidableRel G'.Adj]
    (hle : G' ≤ H)
    (hcov : ∀ uv ∈ H.edgeFinset, (trianglesContaining H uv).Nonempty)
    (hmax : ∀ uv ∈ H.edgeFinset, (trianglesContaining H uv).card < r)
    (htf : G'.CliqueFree 3) :
    H.edgeFinset.card ≤ 6 * r * (H.edgeFinset.card - G'.edgeFinset.card) := by
  let D : Finset (Sym2 (Fin n)) := H.edgeFinset \ G'.edgeFinset
  let triEdges (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    t.offDiag.image (fun p ↦ s(p.1, p.2))
  have hGsub : G'.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have hD_card : D.card = H.edgeFinset.card - G'.edgeFinset.card :=
    Finset.card_sdiff_of_subset hGsub
  have hcover : H.edgeFinset ⊆ D.biUnion (fun d ↦ (trianglesContaining H d).biUnion triEdges) := by
    intro e he
    obtain ⟨t, ht⟩ := hcov e he
    rw [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
    rcases ht with ⟨hcl, hesub⟩
    rcases SimpleGraph.is3Clique_iff.mp hcl with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hnot_all : ¬ (G'.Adj a b ∧ G'.Adj a c ∧ G'.Adj b c) := by
      intro ⟨g1, g2, g3⟩
      exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, g1, g2, g3, rfl⟩)
    have hex_del : ∃ d ∈ D, d.toFinset ⊆ ({a, b, c} : Finset (Fin n)) := by
      by_cases g1 : G'.Adj a b
      · by_cases g2 : G'.Adj a c
        · have g3 : ¬ G'.Adj b c := fun h ↦ hnot_all ⟨g1, g2, h⟩
          refine ⟨s(b, c), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hbc,
            fun h ↦ g3 (SimpleGraph.mem_edgeFinset.mp h)⟩, ?_⟩
          intro x hx; simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> simp
        · refine ⟨s(a, c), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hac,
            fun h ↦ g2 (SimpleGraph.mem_edgeFinset.mp h)⟩, ?_⟩
          intro x hx; simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> simp
      · refine ⟨s(a, b), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab,
          fun h ↦ g1 (SimpleGraph.mem_edgeFinset.mp h)⟩, ?_⟩
        intro x hx; simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp
    rcases hex_del with ⟨d, hdD, hdsub⟩
    refine Finset.mem_biUnion.mpr ⟨d, hdD, Finset.mem_biUnion.mpr ⟨{a, b, c}, ?_, ?_⟩⟩
    · rw [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
      exact ⟨hcl, hdsub⟩
    · induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := H.ne_of_adj huv
        have hu : u ∈ ({a, b, c} : Finset (Fin n)) := hesub (by simp)
        have hv : v ∈ ({a, b, c} : Finset (Fin n)) := hesub (by simp)
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩, rfl⟩
  have htri_card : ∀ t ∈ H.cliqueFinset 3, (triEdges t).card ≤ 6 := by
    intro t ht
    have hcard : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp ht).2
    calc (triEdges t).card
        ≤ t.offDiag.card := Finset.card_image_le
      _ = t.card * t.card - t.card := Finset.offDiag_card t
      _ = 6 := by rw [hcard]
  calc H.edgeFinset.card
      ≤ (D.biUnion (fun d ↦ (trianglesContaining H d).biUnion triEdges)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ d ∈ D, ((trianglesContaining H d).biUnion triEdges).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D, ∑ t ∈ trianglesContaining H d, (triEdges t).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D, ∑ _t ∈ trianglesContaining H d, 6 := by
        refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
        exact htri_card t (Finset.mem_filter.mp ht).1
    _ = ∑ d ∈ D, (trianglesContaining H d).card * 6 := by simp
    _ ≤ ∑ _d ∈ D, r * 6 := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hdH : d ∈ H.edgeFinset := (Finset.mem_sdiff.mp hd).1
        exact Nat.mul_le_mul_right 6 (hmax d hdH).le
    _ = D.card * (r * 6) := by simp
    _ = 6 * r * (H.edgeFinset.card - G'.edgeFinset.card) := by rw [hD_card]; ring

/-- Unconditional Ruzsa–Szemerédi upper bound: `e(n, r) = o(n^2)` for every fixed `r`.
    Matches `Erdos600.erdos_600.variants.ruzsa_szemeredi_upper_bound`. -/
theorem ruzsa_szemeredi_upper_bound (r : ℕ) :
    (fun n : ℕ ↦ (eFunction n r : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set η : ℝ := c / (12 * ((r : ℝ) + 1))
  have hη : 0 < η := by positivity
  set δ : ℝ := SimpleGraph.triangleRemovalBound η
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((r : ℝ) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / c)
  refine eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos_nat : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnormL : ‖(eFunction n r : ℝ)‖ = (eFunction n r : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hnormR : ‖(n : ℝ) ^ 2‖ = (n : ℝ) ^ 2 :=
    Real.norm_of_nonneg (by positivity)
  rw [hnormL, hnormR]
  rcases exists_extremal_graph n r with ⟨H, hcardH, hcovH, hmaxH⟩
  have htri_nat : (H.cliqueFinset 3).card ≤ r * n ^ 2 :=
    card_cliqueFinset_three_le_of_edge_bound H hmaxH
  have hr_lt : (r : ℝ) < δ * (n : ℝ) := by
    have h1 : (r : ℝ) / δ < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn1)
    have h2 : (r : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    linarith
  have htri_lt : ((H.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound η * (Fintype.card (Fin n) : ℝ) ^ 3 := by
    have htri_r : ((H.cliqueFinset 3).card : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast htri_nat
    simp only [Fintype.card_fin]
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    calc ((H.cliqueFinset 3).card : ℝ)
        ≤ (r : ℝ) * (n : ℝ) ^ 2 := htri_r
      _ < (δ * (n : ℝ)) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hr_lt hsq_pos
      _ = δ * (n : ℝ) ^ 3 := by ring
  obtain ⟨G', hle, instG', hdel, htf⟩ := SimpleGraph.triangle_removal htri_lt
  let : DecidableRel G'.Adj := instG'
  have hGsub : G'.edgeFinset ⊆ H.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
  have hGle : G'.edgeFinset.card ≤ H.edgeFinset.card := Finset.card_le_card hGsub
  have hedge_nat : H.edgeFinset.card ≤ 6 * r * (H.edgeFinset.card - G'.edgeFinset.card) :=
    edgeFinset_card_le_six_mul_deleted hle hcovH hmaxH htf
  have hedge_r : (H.edgeFinset.card : ℝ) ≤
      6 * (r : ℝ) * ((H.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) := by
    have hsub_cast : ((H.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℝ) =
        (H.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := Nat.cast_sub hGle
    have hcast : (H.edgeFinset.card : ℝ) ≤
        6 * (r : ℝ) * ((H.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hedge_nat
    rw [hsub_cast] at hcast
    exact hcast
  have hdel_r : (H.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) < η * (n : ℝ) ^ 2 := by
    have hcard_fin : ((Fintype.card (Fin n) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp
    rw [hcard_fin] at hdel
    exact hdel
  have hedge_small : (H.edgeFinset.card : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by
    have h1 : 6 * (r : ℝ) * ((H.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) ≤
        6 * (r : ℝ) * (η * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hdel_r.le (by positivity)
    have h2 : 6 * (r : ℝ) * η ≤ c / 2 := by
      dsimp only [η]
      have hden : (0 : ℝ) < 12 * ((r : ℝ) + 1) := by positivity
      rw [show 6 * (r : ℝ) * (c / (12 * ((r : ℝ) + 1))) =
          (6 * (r : ℝ) * c) / (12 * ((r : ℝ) + 1)) by ring]
      rw [div_le_iff₀ hden]
      nlinarith
    have h3 : 6 * (r : ℝ) * (η * (n : ℝ) ^ 2) ≤ (c / 2) * (n : ℝ) ^ 2 := by
      calc 6 * (r : ℝ) * (η * (n : ℝ) ^ 2)
          = (6 * (r : ℝ) * η) * (n : ℝ) ^ 2 := by ring
        _ ≤ (c / 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have h1_small : (1 : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by
    have h1 : 2 / c < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
    have h2 : (2 : ℝ) < (n : ℝ) * c := (div_lt_iff₀ hc).mp h1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    nlinarith
  have he_le_nat : eFunction n r ≤ H.edgeFinset.card + 1 := by
    have := eFunction_pos n r; omega
  have he_le : (eFunction n r : ℝ) ≤ (H.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast he_le_nat
  linarith

end Erdos600Unconditional

end
