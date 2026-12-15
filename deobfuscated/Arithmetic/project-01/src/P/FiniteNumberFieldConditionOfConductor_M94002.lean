import P.ShafarevichOfFieldBounds_M99734
import P.ExistsUniformValuationBoundOfIsAlgebra_M02018
import P.ExistsExponentialCountingParameters_M11360
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C Set Module

namespace ProjectiveVarieties_1.L

theorem finite_number_field_condition_of_conductor : SharpConductorHypotheses → dedekind_norm_hypothesis_1 := by
  intro o
  obtain ⟨q, cartier_operator_of_perfect_field, hq⟩ := o.number_field_condition_3
  have ad := fun {f g} a b => ((o.primitive_recursive f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.EffectiveFiberHypotheses.exists_computable_bound o.primitive_recursive cartier_operator_of_perfect_field) (ad (cartier_operator_of_perfect_field.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨pro_100, R₀, _, _, x₀, h_arg_6530, -, exists_iterate_stable_prime_subset, -⟩ ⟨e, -, χ, a, f, chart_zero, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.EffectiveFiberHypotheses.bounded_generated_family_transfer (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, h_loc_14263, chart_distance_le_norm⟩ := C.EffectiveFiberHypotheses.alg_hom_eq_of_separable_pow o.polynomial_family_condition_14 hχ
  have exists_extension_matrix_data := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.finite_field_condition_10 N d K R₀ J G x₀ pro_100.1 h_arg_6530).2.2.2 L (algebraMap K L)
  obtain ⟨compatible_lift_of_unit_eval, -⟩ := up R j exists_iterate_stable_prime_subset li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have normalized_inverse_invariant_family := g₂ n d 0 0 pro_100
  have mm : ∀ (M : ℕ) (P : is_polynomial_map M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have map_polynomial_family_comp : eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K ℂ) G = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap L ℂ) (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : is_polynomial_map M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [map_polynomial_family_comp] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.finite_field_condition_10 N d L R J _ _ normalized_inverse_invariant_family.1 compatible_lift_of_unit_eval).1.1
  obtain ⟨t, t₁, t₂⟩ := C.EffectiveFiberHypotheses.homogeneous_descent_of_ratio_generation (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) compatible_lift_of_unit_eval.1.1 compatible_lift_of_unit_eval.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.EffectiveFiberHypotheses.exists_computable_phase_bound o.toReductionAndAtlasHypotheses normalized_inverse_invariant_family.2.1 H).2 u)) (fun H m u z => (C.EffectiveFiberHypotheses.exists_computable_phase_bound o.toReductionAndAtlasHypotheses normalized_inverse_invariant_family.2.1 H).1 ((compatible_lift_of_unit_eval.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have odd_box_size_mul_square : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, exists_extension_matrix_data, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, compatible_lift_of_unit_eval.2⟩, t₁,
    fun z => chart_zero (by rw [z, map_zero]), t₂, h_loc_14263.trans ((local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.EffectiveFiberHypotheses.exists_exponential_counting_parameters (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (chart_distance_le_norm α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((local_matrix_subgroup.exists_bounded_conjugate_cocharacter (local_matrix_subgroup.commute_or_bounded_common_multiple _) (dg.trans (local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact compatible_lift_of_unit_eval.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (local_matrix_subgroup.exists_bounded_conjugate_cocharacter (local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 _) (local_matrix_subgroup.ad r2 (local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 s) (local_matrix_subgroup.commute_or_bounded_common_multiple _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ProjectiveVarieties_1.L
