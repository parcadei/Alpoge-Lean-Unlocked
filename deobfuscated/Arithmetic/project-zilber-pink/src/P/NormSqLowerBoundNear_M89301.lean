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
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters}

private lemma generating_system_height_apply (j : ℕ) : (P.DifferentialGeneratingSystem k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.left_dyadic_scale else if j < P.finite_configuration_data k then P.right_scale_spec else P.h := rfl
private lemma one_le_counting_index : 1 ≤ P.i₁ k := by unfold FiniteScaleParameters.i₁; omega
private lemma initial_index_le_configuration : P.i₁ k ≤ P.finite_configuration_data k := by unfold FiniteScaleParameters.finite_configuration_data; omega

lemma differential_flat (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) : (P.DifferentialGeneratingSystem k).Flat 1 (1 + k.e * P.I₁) P.left_dyadic_scale :=
  ⟨le_rfl, by rw [generating_system_height_apply, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [generating_system_height_apply, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma generating_system_flat (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) : (P.DifferentialGeneratingSystem k).Flat (P.i₁ k) (P.finite_configuration_data k) P.right_scale_spec := by
  have := one_le_counting_index (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [generating_system_height_apply, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [generating_system_height_apply, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [generating_system_height_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma generating_system_flat_1 (r) : (P.DifferentialGeneratingSystem k).Flat (P.finite_configuration_data k + 1) r P.h := by
  have := one_le_counting_index (k := k) (P := P); have := initial_index_le_configuration (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [generating_system_height_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma FiniteCountingParameters.counting_parameters_le_refl (p : FiniteCountingParameters) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma FiniteCountingParameters.zero_add_le (p : FiniteCountingParameters) : FiniteCountingParameters.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma FiniteCountingParameters.zero_add_component (p : FiniteCountingParameters) : (⟨0, 0, 0, 0, 0⟩ + p : FiniteCountingParameters).f670928 = p.f670928 := zero_add _

lemma homogeneous_elimination_bound (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) (X : finite_configuration_counting_bound scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₂) (Y : complex_realization_condition scaled_product_le_scaled_sq.e' scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₃) (hK : 0 < scaled_product_le_scaled_sq.K) {φ}
    (hφ : sign_labeling_condition (scaled_product_le_scaled_sq.x + 1) scaled_product_le_scaled_sq.K P.C₀ P.C₀' scaled_product_le_scaled_sq.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) (h2 : card J₂ ≤ P.W₀ + P.OrbitChartFamily)
    (h3 : card Kv ≤ P.finite_index_system_data k) (i) (hi : P.finite_configuration_data k + 1 ≤ i) (hr : i + (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq).f670928 ≤ P.r k scaled_product_le_scaled_sq) :
    @Box _ _ (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) P.h i (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq) _ (both
      (indexed_differential_height_data (T := P.T) (J := J₁) (PrimeAdicLiftingHypotheses := Fin P.T ⊕ Fin P.T) (Kv := modular_matrix_space (P.l + 1)))
      (both (indexed_differential_height_data (J := J₂) (PrimeAdicLiftingHypotheses := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (differential_height_of_family (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images))) (PrimeAdicLiftingHypotheses := Fin (P.transfer_of_algebraic_independent_images - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ
  have env : frame_parameter_condition (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C P.T P.h (P.finite_configuration_data k + 1) (P.r k scaled_product_le_scaled_sq) P.v₀ scaled_product_le_scaled_sq.K P.n :=
    ⟨generating_system_flat_1 _, h.delta_le_initial_mul_pow_two, h.adjoint_relation_of_local_coordinates, h.differential_criterion_of_chordal_bounds, h.index_le_threshold, hK, P.C₀, P.C₀', scaled_product_le_scaled_sq.β, φ, hφ,
      fun j h1 h2 => (Val.signed_function_base_change_on_range h1 h2).mono Val.le_filtration_sum_left, h.scaled_height_le_dyadic_bound, h.scaled_sq_le_base_constant, h.scaled_product_le_constant, h.scaled_sum_le_degree⟩
  have e0 : (P.filtration_height_data scaled_product_le_scaled_sq (2 ^ (P.l + 1))).f670928 = 3 * P.Ari_100 := rfl
  have e1 : (P.filtration_height_data scaled_product_le_scaled_sq (P.finite_index_system_data k)).f670928 = 3 * P.Ari_100 := rfl
  have finite_prime_condition_of_max_valuation_diff : (P.valuation_det_le_of_span scaled_product_le_scaled_sq).f670928 = P.lam := rfl
  have e2 : (P.filtration_height_data scaled_product_le_scaled_sq (P.finite_index_system_data k) + P.valuation_det_le_of_span scaled_product_le_scaled_sq).f670928 = 3 * P.Ari_100 + P.lam := rfl
  have spe_100 : (P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq).f670928 = 3 * P.Ari_100 + (3 * P.Ari_100 + P.lam) := rfl
  have hF := generating_system_flat_1 (k := k) (P := P) (P.r k scaled_product_le_scaled_sq)
  have vector_submodule_of_matrix := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.Ari_100 hi (by omega) rfl h.triple_pow_le_dyadic h.weighted_card_sum_le_volume h.pow_mul_pow_le h.scaled_initial_volume_le_volume
    h.scaled_volume_le_two_pow J₁ (Fin P.T ⊕ Fin P.T) (modular_matrix_space (P.l + 1)) h1 (by simp) (by simp)
  have differential_field_condition_11 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.Ari_100 + 0)) (P.W₀ + P.OrbitChartFamily) (P.T + P.T) (P.finite_index_system_data k) P.v P.Ari_100 (by omega)
    (by omega) rfl h.triple_pow_le_index h.weight_sum_mul_index_le h.two_pow_mul_index_le h.scaled_initial_volume_le_volume h.scaled_volume_le_two_pow J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have block_matrix_data := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.Ari_100 + 0) + (3 * P.Ari_100 + 0)) P.W₃ P.transfer_of_algebraic_independent_images P.kt P.z P.lam P.v (by omega)
    (by omega) h.transfer_le_scale h.transfer_sq_le_pow h.constant_le_z h.log_shift_pow_le_lambda h.log_sq_bound_le_kt h.weighted_transfer_product_le h.two_pow_mul_scale_pow_le h.constant_mul_initial_le h.sq_mul_lam_mul_le_two_pow (Fin P.W₃) (Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images)))
    (Fin (P.transfer_of_algebraic_independent_images - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_transfer; simp; omega)
  have product_mem_shifted_level : ∀ {J PrimeAdicLiftingHypotheses Kv : Type} (x : modular_matrix_space P.T → J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F), is_admissible_scalar (indexed_differential_height_data x) := fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  have period_series_value : ∀ x, is_admissible_scalar (differential_height_of_family (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.transfer_of_algebraic_independent_images))) (PrimeAdicLiftingHypotheses := Fin (P.transfer_of_algebraic_independent_images - 2))
    (Kv := Fin 2) x) := fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  exact Box.both vector_submodule_of_matrix (Box.both differential_field_condition_11 block_matrix_data product_mem_shifted_level period_series_value (hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by omega))) product_mem_shifted_level
    (fun x => (product_mem_shifted_level _).mul (period_series_value _)) (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) (by omega))

lemma eli_100 (h : HomogeneousEliminationData k scaled_product_le_scaled_sq P) (L : IterateUpperBound k.a k.e k.K k.n₀) (X : finite_configuration_counting_bound scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₂) (Y : complex_realization_condition scaled_product_le_scaled_sq.e' scaled_product_le_scaled_sq.x scaled_product_le_scaled_sq.C scaled_product_le_scaled_sq.C₃)
    (hK : 0 < scaled_product_le_scaled_sq.K) {φ} (hφ : sign_labeling_condition (scaled_product_le_scaled_sq.x + 1) scaled_product_le_scaled_sq.K P.C₀ P.C₀' scaled_product_le_scaled_sq.β P.n φ) {V₁ : Val} {E : (P.generating_system_index_family k → F) → DifferentialHeightData}
    (v1 : V₁.AffineRelationSystem P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.WeightedColumnData ≤ 2 * (k.e * P.I₁))
    (hE : @joint_weight_filtration V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @differential_counting_bound (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) (P.modular_coordinate_reindexing k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.finite_configuration_data k + 1) (P.r k scaled_product_le_scaled_sq) (P.p k scaled_product_le_scaled_sq) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have h_loc_15195 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.finite_configuration_data k := by simp only [FiniteScaleParameters.finite_configuration_data, FiniteScaleParameters.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := norm_sq_lower_bound_near P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, h_loc_1940, h_loc_1323, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.is_valuation_admissible P.right_exponent_spec P.integral_matrix_hypotheses_of_growth
    (k.a * P.I₂ + 1) P.γ₂ P.dyadic_bound_eq (v1.mono le_rfl le_rfl (by omega)) h.ist_101 (by rw [v2]; exact h.ite_101) h.ite_102 h.fou_104 h.iterate_five_apply
    h.iterate_six_apply h.mul_le_two_pow h.parameter_product_le_degree_1 h.one_le_gamma_right h.gamma_le_two_pow le_rfl (by
      rw [card_padic_presentation, v2]; have := h.error_lt_two_pow; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.generating_system_index_family k)
    ⟨P.DifferentialGeneratingSystem k, P.right_scale_spec, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.linear_independence_field_intersection h.one_le_secondary_scale h.card_le_y
    (by rw [v2]; rfl) (by rw [v2]; exact h.shifted_sq_mul_le_two_pow) h.two_pow_mul_sigma_le h.D1 rfl
    ((generating_system_flat h).fg_adjoin_and_is_transcendence_basis (by simp only [FiniteScaleParameters.i₁]; omega) (by omega) (by omega)) h.scaled_sum_le_bound h.auxiliary_size_bounds h.weighted_card_sum_le h.dyadic_index_product_le
    (fun x => ∏ g, E (x g)) (@ValuationExponentLaws.loc V₁ (@exists_nonzero_twisted_power_sum V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' h_loc_1940 h_loc_1323 hS'
  let e : modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k ≃ (P.generating_system_index_family k × modular_matrix_space P.T₂) × modular_matrix_space P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k) = P.finite_family_1 k := by simp [FiniteScaleParameters.finite_family_1]
  have hN := indexed_frame_reindex (Λ := P.Λ) e (f := fun x : modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.double_sum_le_two_pow b) h.finite_size_lt_two_pow_lambda h.second_q_le_two_pow
  let _ : Val := P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ
  have hR := valued_frame_estimate (T := P.T) (OrbitChartFamily := P.OrbitChartFamily) (x := P.x₂) (Q := Fin P.W₀) hN h_loc_1940 h.adjoint_relation_of_local_coordinates (by simp) h.sigma_orbit_bound
    (by simpa using h.weight_mul_time_pow_five_le_x) h.x_le_two_pow_time (by simpa [FiniteScaleParameters.finite_index_family_17] using h.weight_mul_size_le_two_pow_time)
  have h_le_389 := hR.mono (c' := P.c + (P.sum_mul_map_sub_sum k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.base_add_scaled_cost_le; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact FiniteCountingParameters.counting_parameters_le_refl _)
  have blo_104 : card (Fin P.W₀ × Fin (P.linear_independence_field_intersection false) ⊕ Fin P.OrbitChartFamily × Fin (P.linear_independence_field_intersection true)) = P.finite_index_family_1 := by simp [FiniteScaleParameters.finite_index_family_1, FiniteScaleParameters.linear_independence_field_intersection]
  have hs : (P.DifferentialGeneratingSystem k).s = P.s := rfl
  have commute_adjoin_of_commute_pow : (P.p₂ k).cm = 0 := rfl
  have period_coordinates_2 := bounded_height_family_estimate (V := P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (DifferentialGeneratingSystem := P.DifferentialGeneratingSystem k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.sum_mul_map_sub_sum k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.right_scale_spec) (D₁ := P.D₁) (m := P.differential_system_finite_index_family k) (d := P.d) (k := P.transfer_of_algebraic_independent_images) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.linear_independence_field_intersection false) ⊕ Fin P.OrbitChartFamily × Fin (P.linear_independence_field_intersection true)) (E := E')
    h_loc_1323 h.padic_field_derivation h.d1 h.d2 (fun j' hj' => (Val.signed_function_base_change_on_range (Nat.zero_le _) (by omega)).mono Val.right_le_filtration_sum)
    (by
      show card (P.finite_index_family_4 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.transfer_of_algebraic_independent_images
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.finite_configuration_data k + 1 by omega)
      omega)
    (by rw [blo_104]; exact h.analytic_complexity_bound) ((generating_system_flat h).fg_adjoin_and_is_transcendence_basis (by simp only [FiniteScaleParameters.i₁]; omega) (by omega) (by omega))
    (by have := h.valuation_bound_of_zero_free_polydisc; rw [blo_104, hs, commute_adjoin_of_commute_pow]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have h_loc_17285 := (period_coordinates_2.mono le_rfl rfl (q := P.p₃) (by rw [blo_104]; exact FiniteCountingParameters.counting_parameters_le_refl _)).both
    (k := indexed_differential_height_data (T := P.T) (J := Fin P.W₀ ⊕ Fin P.OrbitChartFamily) (PrimeAdicLiftingHypotheses := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.finite_index_family_17 k) ⊕ (modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k))) (fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)
  have combine_arithmetic_bounds := ((FermionicVacuumRelations.reindex_bounded_family (joint_complexity_zero (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (h_le_389.trans h_loc_17285)).mono
    le_rfl (FiniteCountingParameters.zero_add_component _) (FiniteCountingParameters.zero_add_le _)
  have hP : FermionicVacuumRelations (P.DifferentialGeneratingSystem k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (FermionicVacuumRelations.reindex_bounded_family (joint_differential_height_bound (P.modular_coordinate_reindexing k ε ψ cn) (indexed_height_data E))).trans (combine_arithmetic_bounds.both (k := indexed_differential_height_data) (fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
  have hpe : (P.pre k).f670928 = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.modular_coordinate_reindexing k ε ψ cn).complex_scalar_tuple_condition ≤ card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction))) := by simp
  have curve_point_vanishing_of_fiber_hypotheses : card (Fin (P.finite_index_family_17 k) ⊕ (modular_matrix_space (P.T₂ + P.l₂) × P.generating_system_index_family k)) ≤ P.finite_index_system_data k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := indexed_height_estimate (h := P.h) (r := P.r k scaled_product_le_scaled_sq) (i₂ := P.finite_configuration_data k + 1) (q := P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq) hP
    (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)))
    (by rw [hpe]; omega) (fun i hi hr => homogeneous_elimination_bound h X Y hK hφ c1 (by simp) curve_point_vanishing_of_fiber_hypotheses i hi hr)
  rw [hpe] at key
  exact key

end
end Ari_102.PolynomialEliminationData
