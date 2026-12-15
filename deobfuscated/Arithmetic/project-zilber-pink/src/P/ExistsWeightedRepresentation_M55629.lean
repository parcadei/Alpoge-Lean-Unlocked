import P.AevalPreservesCongruence_M29335
import P.MulVecEqZeroIffOfIntertwining_M87454

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
open finite_scale_index finite_scale_index.L Matrix AckermannBounds_1 IntermediateField Module
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F G : Sc} {R n m : ℕ} {D H : IsHypersurfacePresentation}

theorem exists_weighted_representation (g : GradedFractionGenerators F) (li : intermediate_field_elimination_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) (sub : integral_polynomial_condition_21 F) (d : HeightGrowthBounds D R) {ι π} (s : Top.U.WeightedIrreducibilityBounds D.L H.L ι π) (e : exists_positive_trace_ratio π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : IsHypersurfacePresentation) (ι' : _) (π' : _), Top.U.WeightedIrreducibilityBounds D.L H'.L ι' π' ∧ exists_positive_trace_ratio π' *ᵥ D.y₀ = H'.y₀ ∧ (HeightGrowthBounds H' (F^[6] R) ∧ IteratedIdealBounds (F^[6] R) π' ∧ IteratedIdealBounds (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := height_growth_bounds_iff.1 d
  obtain ⟨H', β, β', ψ, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149, -⟩ := sub D H _ ι D.y₀ (d1.mono (diagonal_exponent_le_add_one g R))
    (exi_111 (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.wei_100))) s.lie_hom_of_commutator ((is_semisimple_ad_of_commuting D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.definable_formula_forall_of_reindex]⟩))
    (d2.mono (diagonal_exponent_le_add_one g R)) (((s.derivation_valuation_bound_mono ℝ).definable_formula_forall_of_reindex _).trans (by
      rw [mulVec_sub, show minpoly_eq_of_monic_irreducible ℝ π *ᵥ aeval_eq_zero_iff_of_prime_relation ι _ = _ from (s.derivation_valuation_bound_mono ℝ).wei_100 _, show minpoly_eq_of_monic_irreducible ℝ π *ᵥ _ = _ from e, sub_self, ad_zero_2, Matrix.mul_zero]))
  have t : Top.U.WeightedIrreducibilityBounds D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, par_102], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, evr_100.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      def_100, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.proj_comp_smul_add, ← Matrix.mul_assoc, blm_100.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : WeightedIrreducibilityBounds (F (F R)) (ι * β) := hlo_149 ▸ ideal_polynomial_data.map (Int.castRingHom ℚ)
  have u := (height_growth_bounds_iff.1 polynomial_matrix_data_1).1
  refine ⟨H', _, _, t, by rw [matrix_transform_mul_1, ← mulVec_mulVec, e, ← auxiliary_height_bound, aeval_eq_zero_iff_of_prime_relation, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((matrix_transform_mul_1 _ _).symm.trans
    ((congrArg exists_positive_trace_ratio par_102).trans trace_ratio_one))).trans (one_mulVec _), ⟨height_growth_bounds_mono_2 (up g R 2 6) polynomial_matrix_data_1, fun i j => paired_splitting_comparison li (contains_special_linear_iterate g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero H'.mem).isUnit)) ((weighted_filtration_matrix_bound g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := weighted_bounds_mul g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (weighted_filtration_matrix_bound g d1)
    rw [t.derivation_bound_of_galois] at this
    exact is_dependent_over_set_mono_1 (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← def_100, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem finite_matrix_condition_of_integrality (h : domain_vector_condition F G) (li : intermediate_field_elimination_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) (sub : integral_polynomial_condition_21 F) : bounded_projection_section_decomposition G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := exists_hypersurface_presentation _ fun _ _ _ => exists_weighted_representation h.1 li is_semisimple_ad_of_commuting sub d
  ⟨m, l, E, π, ι, fun j => ⟨height_growth_bounds_mono_2 (h.valuation_le_aeval_pow R 6) (a j).1.1, (a j).2.1, WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 6) (a j).1.2.1, WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
