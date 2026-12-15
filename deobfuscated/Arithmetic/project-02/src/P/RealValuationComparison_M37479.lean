import P.GradedOperatorExpansion_M36065
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem real_valuation_comparison_1 : bounded_place_condition := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R hS hq
  have nd : ∀ β, β ∈ E ∨ S.adj_100 β ∈ E → β ∈ S.filtration_data_of_injective_cast := fun β hβ =>
    hβ.elim (fun h => (hE _ h).1) fun h => S.adjoint_mem_iff.mp (hE _ h).1
  have d0 : ∀ β, β ∈ E ∨ S.adj_100 β ∈ E → S.d β.1 = 0 := fun β hβ => ((hq β (nd β hβ)).mp hβ).1
  have v2 : ∀ β, β ∈ E ∨ S.adj_100 β ∈ E → S'.val (e.ι β.1) = 2 := fun β hβ => by
    have h1 := (h L S).1 β.1
    rw [d0 β hβ, (hS _).2 (d0 β hβ)] at h1
    rw [R.val]
    omega
  have nb : ∀ β, (∃ ε ∈ E, (β = ε ∨ β = S.adj_100 ε) ∧ (S'.adj_100 (e.up β)).1 = new ε) ∨
      (¬(β ∈ E ∨ S.adj_100 β ∈ E) ∧ (S'.adj_100 (e.up β)).1 = e.ι (S.adj_100 β).1) := by
    intro β
    by_cases h1 : β ∈ E
    · exact .inl ⟨β, h1, .inl rfl, (R.cut β h1).1⟩
    by_cases h2 : S.adj_100 β ∈ E
    · exact .inl ⟨_, h2, .inr (S.pointwise_refl_eq_1 β).symm, by simpa [S.pointwise_refl_eq_1] using (R.cut _ h2).2⟩
    · exact .inr ⟨not_or.mpr ⟨h1, h2⟩, by rw [R.keep β h1 h2, e.fst]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
    exact ⟨(e.prime_matrix_condition_of_siegel_geometry _).trans ((hS _).2 (d0 β hβ)), .inr (v2 β hβ)⟩
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ ⟨_, ⟨δ, rfl, hδ⟩, h2⟩
    obtain ⟨β, rfl⟩ := e.exists_theta_mem_mul_with_smul_identity β' _ h1.symm
    rcases nb β with ⟨ε, hε, -, h3⟩ | ⟨h3, h4⟩
    · exact (R.scaled_box_comparison ε hε).1 _ (h2.trans h3)
    · refine h3 ((hq β ((R.nodes β).mp hn)).mpr ⟨?_, ?_⟩)
      · rw [← e.ι.injective (h1.trans (e.fst β))]
        exact d0 γ hγ
      · rw [← e.ι.injective (h2.trans h4)]
        exact d0 δ hδ
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ - hf
    obtain ⟨f1, f2, -, map_ring_bifiltration_exp_mul_exp⟩ := (h L S').2.2.2.1 β' hn (h1 ▸ v2 γ hγ)
    have h2 := (map_ring_bifiltration_exp_mul_exp _ (S'.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
    obtain ⟨γ₁, g1⟩ := e.exists_theta_mem_mul_with_smul_identity _ _ h1.symm
    obtain ⟨γ₂, g2⟩ := e.exists_theta_mem_mul_with_smul_identity _ _ (h2.trans h1.symm)
    have ne : γ₂ ≠ γ₁ := fun h => f2 (S'.adjoint_relation_injective_1 (by rw [← g1, ← g2, h]))
    have sta_101 : γ₂.1 = γ₁.1 := e.ι.injective (by rw [← e.fst, ← e.fst, g1, g2, h2])
    have h3 := (map_ring_bifiltration_exp_mul_exp (e.up γ) ((R.nodes γ).mpr (nd γ hγ))).mp ((e.fst γ).trans h1)
    rw [← g1, ← g2] at h3
    have h4 : (S'.adj_100 (e.up γ₂)).1 = (S'.adj_100 (e.up γ₁)).1 := by rw [g1, g2, S'.pointwise_refl_eq_1, S'.pointwise_refl_eq_1, hf]
    rcases nb γ₁ with ⟨ε, hε, a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nb γ₂ with ⟨ε', hε', evr_100, blm_100⟩ | ⟨evr_100, blm_100⟩
    · obtain rfl : ε' = ε := R.inj hε' hε (by rw [← a2, ← blm_100, h4])
      have submodule_estimate_of_analytic_bounds := S.other ε' (S.mem_moved_set_iff_1.mp (hE _ hε).1)
      rcases a1 with rfl | rfl <;> rcases evr_100 with rfl | rfl
      exacts [ne rfl, submodule_estimate_of_analytic_bounds sta_101, submodule_estimate_of_analytic_bounds sta_101.symm, ne rfl]
    · exact (R.scaled_box_comparison ε hε).1 _ (by rw [← a2, ← blm_100, h4])
    · exact (R.scaled_box_comparison ε' hε').1 _ (by rw [← a2, ← blm_100, h4])
    · rcases h3 with h3 | h3
      exacts [a1 (e.up.injective h3 ▸ hγ), evr_100 (e.up.injective h3 ▸ hγ)]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
