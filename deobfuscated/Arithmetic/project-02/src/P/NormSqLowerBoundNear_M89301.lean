module

public import P.ExistsBoundedIntegralRealization_M44470

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open dedekind_bound_1

lemma norm_sq_lower_bound_near (m l : ℕ) : Nonempty (modular_matrix_space m × modular_matrix_space l ≃+ modular_matrix_space (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (modular_matrix_space m × modular_matrix_space l) (modular_matrix_space (m + l)) (by simp)).toAddEquiv⟩

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters}
lemma differential_flat (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) : (P.DifferentialGeneratingSystem k).Flat 1 (1 + k.e * P.I₁) P.left_dyadic_scale :=
  ⟨le_rfl, by simpa [FiniteScaleParameters.DifferentialGeneratingSystem] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [FiniteScaleParameters.DifferentialGeneratingSystem]; rw [if_neg (by omega), if_pos b']⟩
lemma generating_system_flat (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) : (P.DifferentialGeneratingSystem k).Flat (P.i₁ k) (P.finite_configuration_data k) P.right_scale_spec := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold FiniteScaleParameters.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [FiniteScaleParameters.DifferentialGeneratingSystem]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold FiniteScaleParameters.i₁; omega
    simp only [FiniteScaleParameters.DifferentialGeneratingSystem]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma generating_system_flat_1 (r) : (P.DifferentialGeneratingSystem k).Flat (P.finite_configuration_data k + 1) r P.h := by
  have : P.i₁ k ≤ P.finite_configuration_data k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [FiniteScaleParameters.DifferentialGeneratingSystem] <;> split_ifs <;> omega

lemma homogeneous_elimination_bound (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) (X : finite_configuration_counting_bound scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₂) (Y : complex_realization_condition scaled_product_le_scaled_sq.e' scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₃) (hK : 0 < scaled_product_le_scaled_sq.K) {φ}
    (hφ : sign_labeling_condition (scaled_product_le_scaled_sq.x + 1) scaled_product_le_scaled_sq.K P.C₀ P.C₀' scaled_product_le_scaled_sq.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) (h2 : card J₂ ≤ P.W₀ + P.OrbitChartFamily)
    (h3 : card Kv ≤ P.finite_index_system_data k) (i) (hi : P.finite_configuration_data k + 1 ≤ i) (hr : i + (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq).f670928 ≤ P.r k scaled_product_le_scaled_sq) :
    @Box _ _ (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) P.h i (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq) _ (both
      (indexed_differential_height_data (T := P.T) (J := J₁) (PrimeAdicLiftingHypotheses := Fin P.T ⊕ Fin P.T) (Kv := modular_matrix_space (P.l + 1)))
      (both (indexed_differential_height_data (J := J₂) (PrimeAdicLiftingHypotheses := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (differential_height_of_family (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images))) (PrimeAdicLiftingHypotheses := Fin (P.transfer_of_algebraic_independent_images - 2)) (Kv := Fin 2)))) := by
  let _ := P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ
  have env : frame_parameter_condition (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C P.T P.h (P.finite_configuration_data k + 1) (P.r k scaled_product_le_scaled_sq) P.v₀ scaled_product_le_scaled_sq.K P.n :=
    ⟨generating_system_flat_1 _, h.delta_le_initial_mul_pow_two, h.adjoint_relation_of_local_coordinates, h.differential_criterion_of_chordal_bounds, h.index_le_threshold, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.signed_function_base_change_on_range a b).mono Val.le_filtration_sum_left, h.scaled_height_le_dyadic_bound, h.scaled_sq_le_base_constant, h.scaled_product_le_constant, h.scaled_sum_le_degree⟩
  have e : (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq).f670928 = 3 * P.Ari_100 + 0 + (3 * P.Ari_100 + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J PrimeAdicLiftingHypotheses Kv : Type} (x : modular_matrix_space P.T → J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F), is_admissible_scalar (indexed_differential_height_data x) :=
    fun x => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  have sc : ∀ x, is_admissible_scalar (differential_height_of_family (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images))) (PrimeAdicLiftingHypotheses := Fin (P.transfer_of_algebraic_independent_images - 2))
    (Kv := Fin 2) x) := fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  have evr_100 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.Ari_100 hi (by omega) rfl h.triple_pow_le_dyadic h.weighted_card_sum_le_volume h.pow_mul_pow_le h.scaled_initial_volume_le_volume h.scaled_volume_le_two_pow
    J₁ (Fin P.T ⊕ Fin P.T) (modular_matrix_space (P.l + 1)) h1 (by simp) (by simp)
  have blm_100 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.Ari_100 + 0)) _ (P.T + P.T) _ P.v P.Ari_100 (by omega) (by omega) rfl h.triple_pow_le_index h.weight_sum_mul_index_le
    h.two_pow_mul_index_le h.scaled_initial_volume_le_volume h.scaled_volume_le_two_pow J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have def_100 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.Ari_100 + 0) + (3 * P.Ari_100 + 0)) P.W₃ P.transfer_of_algebraic_independent_images P.kt P.z P.lam P.v (by omega)
    (by omega) h.transfer_le_scale h.transfer_sq_le_pow h.constant_le_z h.log_shift_pow_le_lambda h.log_sq_bound_le_kt h.weighted_transfer_product_le h.two_pow_mul_scale_pow_le h.constant_mul_initial_le h.sq_mul_lam_mul_le_two_pow (Fin P.W₃) (Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images)))
    (Fin (P.transfer_of_algebraic_independent_images - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_transfer; simp; omega)
  exact evr_100.both (blm_100.both def_100 (sp (ι := Unit)) sc ((generating_system_flat_1 (P.r k scaled_product_le_scaled_sq)).fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by
    change _ + (3 * P.Ari_100 + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((generating_system_flat_1 (P.r k scaled_product_le_scaled_sq)).fg_adjoin_and_is_transcendence_basis hi (by omega) hr)

lemma eli_100 (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) (L : IterateUpperBound k.a k.e k.K k.n₀) (X : finite_configuration_counting_bound scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₂) (Y : complex_realization_condition scaled_product_le_scaled_sq.e' scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₃)
    (hK : 0 < scaled_product_le_scaled_sq.K) {φ} (hφ : sign_labeling_condition (scaled_product_le_scaled_sq.x + 1) scaled_product_le_scaled_sq.K P.C₀ P.C₀' scaled_product_le_scaled_sq.β P.n φ) {V₁ : Val} {E : (P.generating_system_index_family k → F) → DifferentialHeightData}
    (v1 : V₁.AffineRelationSystem P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.WeightedColumnData ≤ 2 * (k.e * P.I₁))
    (hE : @joint_weight_filtration V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @differential_counting_bound (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) (P.modular_coordinate_reindexing k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.finite_configuration_data k + 1) (P.r k scaled_product_le_scaled_sq) (P.p k scaled_product_le_scaled_sq) := by
  obtain ⟨ε₂⟩ := norm_sq_lower_bound_near P.T₂ P.l₂
  have jacobian_matrix_identity : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.finite_configuration_data k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold FiniteScaleParameters.finite_configuration_data; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, tez_100, twm_100, -, analytic_tensor_entry⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.is_valuation_admissible P.right_exponent_spec P.integral_matrix_hypotheses_of_growth
    (k.a * P.I₂ + 1) P.γ₂ P.dyadic_bound_eq (v1.mono le_rfl le_rfl (by omega)) h.ist_101 (v2 ▸ h.ite_101) h.ite_102 h.fou_104 h.iterate_five_apply h.iterate_six_apply h.mul_le_two_pow h.parameter_product_le_degree_1 h.one_le_gamma_right
    h.gamma_le_two_pow le_rfl (lt_of_le_of_lt (by rw [card_padic_presentation, v2]; gcongr) h.error_lt_two_pow)
  have s1 := analytic_tensor_entry P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.generating_system_index_family k) ⟨P.DifferentialGeneratingSystem k, P.right_scale_spec, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.linear_independence_field_intersection h.one_le_secondary_scale h.card_le_y (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.shifted_sq_mul_le_two_pow) h.two_pow_mul_sigma_le h.D1 rfl ((generating_system_flat h).fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by omega))
    h.scaled_sum_le_bound h.auxiliary_size_bounds h.weighted_card_sum_le h.dyadic_index_product_le _ (@ValuationExponentLaws.loc V₁ (@exists_nonzero_twisted_power_sum V₁) _ _ _ _ hE)
  clear analytic_tensor_entry
  revert E'
  rw [v2]
  intro E' tez_100 twm_100 s1
  let _ := P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ
  have complex_of_rooted_direction_system : card (modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k) = P.finite_family_1 k := by simp [FiniteScaleParameters.finite_family_1]
  have s2 := indexed_frame_reindex (X := modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (complex_of_rooted_direction_system ▸ h.double_sum_le_two_pow) h.finite_size_lt_two_pow_lambda h.second_q_le_two_pow
  have mul_vec_eq_zero_of_det_ne_zero := valued_frame_estimate (T := P.T) (Q := Fin P.W₀) s2 tez_100 h.adjoint_relation_of_local_coordinates (by simp) h.sigma_orbit_bound (by simpa using h.weight_mul_time_pow_five_le_x) h.x_le_two_pow_time
    (by simpa [FiniteScaleParameters.finite_index_family_17] using h.weight_mul_size_le_two_pow_time)
  have relation_idempotent_presentation : card (Fin P.W₀ × Fin (P.linear_independence_field_intersection false) ⊕ Fin P.OrbitChartFamily × Fin (P.linear_independence_field_intersection true)) = P.finite_index_family_1 := by simp [FiniteScaleParameters.finite_index_family_1, FiniteScaleParameters.linear_independence_field_intersection]
  have determinant_product_equations_of_pos := bounded_height_family_estimate (DifferentialGeneratingSystem := P.DifferentialGeneratingSystem k) (T := P.T) (W := P.W₃) (k := P.transfer_of_algebraic_independent_images)
    (J := Fin P.W₀ × Fin (P.linear_independence_field_intersection false) ⊕ Fin P.OrbitChartFamily × Fin (P.linear_independence_field_intersection true))
    (c := P.c + (P.sum_mul_map_sub_sum k + (P.p₂ k).S) * 2 ^ P.T) twm_100 h.padic_field_derivation h.d1 h.d2
    (fun i hi => (Val.signed_function_base_change_on_range i.zero_le (by omega)).mono Val.right_le_filtration_sum)
    (le_trans (by gcongr; omega) h.d3) (relation_idempotent_presentation ▸ h.analytic_complexity_bound) ((generating_system_flat h).fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by omega)) (relation_idempotent_presentation ▸ h.valuation_bound_of_zero_free_polydisc)
  rw [complex_of_rooted_direction_system, Fintype.card_fin] at mul_vec_eq_zero_of_det_ne_zero
  rw [relation_idempotent_presentation] at determinant_product_equations_of_pos
  have det_102 : FermionicVacuumRelations (P.DifferentialGeneratingSystem k) (P.i₁ k + j * P.k₁ k) (P.c + P.sum_mul_map_sub_sum k * 2 ^ P.T) (P.p₂ k + P.p₃) (indexed_height_data (J := P.complex_parameter_condition_1) E) _ :=
    ((FermionicVacuumRelations.reindex_bounded_family (joint_complexity_zero E)).trans ((((mul_vec_eq_zero_of_det_ne_zero.mono (q := P.p₂ k) h.base_add_scaled_cost_le rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((determinant_product_equations_of_pos.both fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mono (q := P.p₃) (by simp [FiniteScaleParameters.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have dominates_ackermann_of_graded_generators : FermionicVacuumRelations (P.DifferentialGeneratingSystem k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.modular_coordinate_reindexing k ε ψ cn).one_le_valuation_of_integral_ratios (indexed_height_data E)) _ :=
    (FermionicVacuumRelations.reindex_bounded_family (joint_differential_height_bound (P.modular_coordinate_reindexing k ε ψ cn) _)).trans (det_102.both fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)
  have spe_100 : (P.pre k).f670928 = P.k₁ k := Nat.zero_add _
  have := indexed_height_estimate (h := P.h) (i₂ := P.finite_configuration_data k + 1) (r := P.r k scaled_product_le_scaled_sq) dominates_ackermann_of_graded_generators (fun x => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul
    (is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))) (by omega) fun i a b =>
    homogeneous_elimination_bound h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, complex_of_rooted_direction_system]; rfl) i a b
  rwa [spe_100] at this

end
end Ari_102.PolynomialEliminationData
