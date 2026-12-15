import P.SharpConductorHypotheses_M17918
import P.ExistsExponentialCountingParameters_M11360
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B Set Module

theorem finite_bound_of_sharp_conductor : SharpConductorHypotheses → dedekind_prime_bound := by
  intro o
  obtain ⟨q, cartier_operator_of_perfect_field, hq⟩ := o.number_field_condition_3
  refine ⟨_, EffectiveFiberHypotheses.exists_computable_bound o.primitive_recursive cartier_operator_of_perfect_field, ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨pro_100, R₀, _, _, x₀, h_arg_6530, -, exists_iterate_stable_prime_subset, -⟩ ⟨e, -, χ, a, f, chart_zero, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := EffectiveFiberHypotheses.bounded_generated_family_transfer (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, h_loc_14263, chart_distance_le_norm⟩ := EffectiveFiberHypotheses.alg_hom_eq_of_separable_pow o.polynomial_family_condition_14 hχ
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
  obtain ⟨t, t₁, t₂⟩ := EffectiveFiberHypotheses.homogeneous_descent_of_ratio_generation (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) compatible_lift_of_unit_eval.1.1 compatible_lift_of_unit_eval.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((EffectiveFiberHypotheses.exists_computable_phase_bound o.toReductionAndAtlasHypotheses normalized_inverse_invariant_family.2.1 H).2 u)) (fun H m u z => (EffectiveFiberHypotheses.exists_computable_phase_bound o.toReductionAndAtlasHypotheses normalized_inverse_invariant_family.2.1 H).1 ((compatible_lift_of_unit_eval.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  refine ⟨L, R, inferInstance, exists_extension_matrix_data, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, compatible_lift_of_unit_eval.2⟩, t₁, fun z => chart_zero (by rw [z, map_zero]), t₂,
    (h_loc_14263.trans ((by omega : k ≤ s + 2).trans (Nat.le_mul_of_pos_right _ pos))).trans (Nat.le_add_right _ _),
    fun α => EffectiveFiberHypotheses.exists_exponential_counting_parameters (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (chart_distance_le_norm α))⟩
  · exact ((finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul (by omega) dg)).trans (Nat.le_add_right _ _)
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact compatible_lift_of_unit_eval.1.2 H m u
end ProjectiveVarieties_1.C
