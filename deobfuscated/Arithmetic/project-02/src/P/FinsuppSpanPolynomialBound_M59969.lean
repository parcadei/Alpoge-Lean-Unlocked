import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finsupp_span_polynomial_bound : polynomial_multiplicity_condition_2 := by
  intro hC hSt hK analytic_condition_12 derivation_mem_2 h_mem_2065 h_le_5627 k F _ _ _ _ X hg Q h_arg_1283 Δ hΔ
  have gen : ∀ (o : Place_1 k F) (m : ℤ) (i : ℕ), m ≤ 4 * prime_matrix_condition_of_siegel_geometry k F - 4 →
      ∀ s ∈ box (galois_double_theta_translate k (.single o m)) (galois_double_theta_translate k (.single o m)) ⊓ exists_computable_phase_bound X.D i, s ≠ 0 → Δ.valuation_pow_degree_le_of_total_degree_le (Q.ι s) = i →
        Q.IndependentTriple Δ 12 12 i := by
    intro o m i hm s hs hs0 h_loc_11950 P'
    rcases Q.exists_finsupp_finite_place_exponents P' with ⟨P, hP⟩ | h_loc_6271
    · obtain ⟨s', hs', eva_108, he⟩ :=
        h_mem_2065 k F X hg Q (.single o m) i (by rw [weight_single_1]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have h_loc_10157 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', eva_108, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg h_loc_10157,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := h_le_5627 k F X hg Q h_arg_1283 Δ hΔ o m i hm s hs hs0 P' h_loc_6271
      have hK0 := ((hK k F X hg Q).2 P' h_loc_6271).1
      by_cases h_loc_10157 : P' = Δ
      · obtain ⟨s', hs', eva_108, he⟩ := h2
        refine ⟨s', hs', eva_108, ?_⟩
        rw [h_loc_10157] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, h_loc_11950]
        ring
      · obtain ⟨s', hs', eva_108, he⟩ := h3 h_loc_10157
        refine ⟨s', hs', eva_108, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm h_loc_10157), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (Place_1 k F) := by
    have := hC.algebraic_field_condition_1 k F
    exact inferInstance
  have h_le_5710 : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [FrameFields.tensor_embedding_apply, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ galois_double_theta_translate k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using constant_mem_zero_divisor_space hC.algebraic_extension_condition_1 hC.field_algebra_condition (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [h_le_5710, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨tmul_mem_box h1 h1, by rw [eq_zero_of_valuation_independence]; trivial⟩) hne1
    (by rw [h_le_5710, Δ.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * prime_matrix_condition_of_siegel_geometry k F - 4)) hj (by rw [weight_single_1])
  have hinj := (analytic_condition_12 k F X hg Q).1
  have h_loc_22390 : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have h_mem_816 := ((derivation_mem_2 k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.valuation_pow_degree_le_of_total_degree_le (Q.ι s) := (Δ.filtration_iff_le_valuation h_loc_22390).1 h_mem_816
  obtain ⟨⟨h0, abv_100⟩, -, -⟩ := h_le_5627 k F X hg Q h_arg_1283 Δ hΔ o (4 * prime_matrix_condition_of_siegel_geometry k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have degree_budget : ((Δ.valuation_pow_degree_le_of_total_degree_le (Q.ι s)).toNat : ℤ) = Δ.valuation_pow_degree_le_of_total_degree_le (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.valuation_pow_degree_le_of_total_degree_le (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((derivation_mem_2 k F X hg Q Δ hΔ _).1 s).2 (Or.inr degree_budget.le)⟩) hs0
    degree_budget.symm⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
