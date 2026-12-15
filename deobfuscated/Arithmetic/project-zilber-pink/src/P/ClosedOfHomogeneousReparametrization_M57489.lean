import P.AevalPreservesCongruence_M29335
import P.ExistsAdjoinRootsField_M38328

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
open finite_scale_index finite_scale_index.L Matrix AckermannBounds_1 IntermediateField Module
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F G : Sc} {R n m : ℕ} {D H : IsHypersurfacePresentation}

theorem closed_of_homogeneous_reparametrization (h : domain_vector_condition F G) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : finite_scale_index.F.lie_normalizer_reduction_2) (sp : fib_100.tagged_matrix_inverse_separation_condition) (li : intermediate_field_elimination_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) (partial_derivative_relations : root_coroot_compatible_card_bound F) (sub : integral_polynomial_condition_21 F) :
    integral_matrix_witness_of_compatibility G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (height_growth_bounds_iff.1 b.1).1.mono (diagonal_exponent_le_add_one g R)
  have u := (partial_derivative_relations.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.IntegralMatrices_2.exists_injective_intertwiner count_le_succ_height_mul_pi sp r.1.1 ((lie_normalizer_reduction_1 D U c).2 r.1).2.1
  have iq := Top.IntegralMatrices_2.ker_mul_vec_eq_bot inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.IntegralMatrices_2.map_frobenius_matrix_equation la).trans (Submodule.map_top _)
  have hq := Top.IntegralMatrices_2.map_mul_ad_eq_ad_mul hom ℚ
  rw [← Top.IntegralMatrices_2.representation_cast_eq] at z
  obtain ⟨H', β, β', ψ, evr_100, -, -, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩ := sub D H _ (φ.map Int.cast) c s (exi_111 iq) hq (e ▸ u) (b.2.2.2.mono (diagonal_exponent_le_add_one g R)) z
  rw [← e] at hlo_149
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [ideal_polynomial_data, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [def_100] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = exists_positive_trace_ratio (φ.map Int.cast) * exists_positive_trace_ratio β := by rw [← matrix_transform_mul_1, ← ideal_polynomial_data]; exact (Top.IntegralMatrices_2.representation_cast_eq ψ).symm
  have Λ := ValuationLinearAlgebra.IntegralSubmodule.injective_lie_intertwining count_le_succ_height_mul_pi lie_normalizer_reduction_1 sp b.2.1 r (φ := ψ) (fun x y q => fib_100.integer_matrix_map_injective (i ((fib_100.int_mul_vec_cast_rat ψ x).symm.trans
      ((congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q).trans (fib_100.int_mul_vec_cast_rat ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : IntegralLieBracket n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from joint_observable_filtration.map_matrix_ad (c := L.c) _ x
    simp only [Matrix.map_mul, a, aeval_preserves_congruence]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from ideal_polynomial_data, Matrix.mul_assoc, evr_100.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    hlo_149 (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show exists_positive_trace_ratio β *ᵥ _ = _ from par_102]; exact (congrArg (· * exists_positive_trace_ratio β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := height_growth_bounds_iff.1 auxiliary_height_bound
  refine ⟨H', _, ψ, _, Λ, height_growth_bounds_mono_2 (h.valuation_le_aeval_pow R 2) auxiliary_height_bound, InvariantLieSubalgebra.mono (h.valuation_le_aeval_pow R 3) fun x q => ?_, polynomial_matrix_data_1.mono (h.valuation_le_aeval_pow R 2), fun k => is_dependent_over_set_mono_1 (dependence_sub g (definable_vector_combination g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (valuation_tuple_equivalent_mul_vec g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (polynomial_matrix_data_1.map (Int.castRingHom ℝ)) s2 k)) (h.valuation_le_aeval_pow R 4)⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | valuation_tuple_equivalent (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨mixed_anticommutator_eq_scaled_delta, paired_splitting_comparison li s1.1 s1.2.1 i (polynomial_matrix_data_1.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((is_semisimple_ad_of_commuting D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (diagonal_exponent_le_add_one g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ mixed_anticommutator_eq_scaled_delta

end PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
