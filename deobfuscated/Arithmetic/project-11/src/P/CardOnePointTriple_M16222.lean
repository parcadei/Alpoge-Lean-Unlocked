module

public import P.ScalarExtensionOfValues_M60385
public import P.RationalAdjointSpan_M30052

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K}
namespace PrimeMeasureOperators

section coprime_plane_polynomial_conditions
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem sum_projective_line_const (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul]; push_cast; rfl
theorem apply_projective_representative (z : OnePoint (ZMod p) → M.F) (s) : lift_projective_values p z (exists_intermediate_field_with_indep_generators (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective s)
theorem sum_projective_representatives {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ prime_field_projective_points p K, F v = ∑ s, F (exists_intermediate_field_with_indep_generators p s) := Finset.sum_map _ _ _
theorem forall_prime_representatives {P : OnePoint K → Prop} (h : ∀ s, P (exists_intermediate_field_with_indep_generators p s)) : ∀ v ∈ prime_field_projective_points p K, P v := fun v wed_100 => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
  exact h s
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [exists_intermediate_field_with_indep_generators]
theorem representative_infty : exists_intermediate_field_with_indep_generators p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem cartier_image_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    exists_intermediate_field_with_indep_generators (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • exists_intermediate_field_with_indep_generators (K := K) p s := OnePoint.map_smul _ γ s
end coprime_plane_polynomial_conditions

variable (z z' : OnePoint (ZMod p) → M.F)
theorem projective_values_lift : scalar_extension_of_values z = linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p z) := rfl
theorem scalar_extension_residue_value (t : OnePoint K) : (scalar_extension_of_values z).exi_113 t = projective_residue_value_3 z t := finite_fiber_map_eq_modification ..
theorem projective_lift_compatibility : TranscendentalParameter.ExtremalGrowthParameter (prime_field_projective_points p K) (lift_projective_values p z) (scalar_extension_of_values z) := transcendental_submodule_condition ..
theorem scalar_extension_weight_eq : isi_100 (scalar_extension_of_values z) = projective_family_weight_2 z := finite_modification_invariant ..
theorem scalar_extension_error_bound (ξ : scalar_extension_condition_1 p M) :
    TranscendentalParameter.PolynomialGrowthFiltration (prime_field_projective_points p K) (lift_projective_values p z) ξ = ∑ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) ξ - ξ.coefficient_bound_of_algebraic_independence := by
  simp only [TranscendentalParameter.PolynomialGrowthFiltration, sum_projective_representatives, apply_projective_representative]
theorem dist_scalar_extension_le_sum : dist (scalar_extension_of_values z) (scalar_extension_of_values z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_projective_representatives, apply_projective_representative] using (projective_lift_compatibility z).dist_le_of_approx_minimizers (projective_lift_compatibility z')
theorem projective_weight_le_sum : projective_family_weight_2 z ≤ ∑ s, isi_100 (z s) := by
  simpa only [sum_projective_representatives, apply_projective_representative] using! finite_modification_le_sum p (prime_field_projective_points p K) (lift_projective_values p z) OnePoint.infty
theorem projective_weight_le_add_sum_dist : projective_family_weight_2 z ≤ projective_family_weight_2 z' + ∑ s, dist (z s) (z' s) := by
  rw [← scalar_extension_weight_eq, ← scalar_extension_weight_eq]
  unfold isi_100
  linarith [dist_scalar_extension_le_sum z z', dist_triangle (scalar_extension_of_values z) (scalar_extension_of_values z') 0]
theorem action_value_sum (t : OnePoint K) : (projective_residue_value_3 z t).mul_volume_ball_le_lintegral_of_circle_average = ∑ s, (z s).mul_volume_ball_le_lintegral_of_circle_average := by
  simpa only [sum_projective_representatives, apply_projective_representative] using! projection_finite_modification p (prime_field_projective_points p K) (lift_projective_values p z) t
theorem scalar_extension_pairing_bound (y : M.F) : ∑ s, matrix_family_bilinear_form (z s) y ≤ matrix_family_bilinear_form (scalar_extension_of_values z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) := by
  have fin : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) y).transcendental_parameter_condition := by rw [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]; exact ENNReal.zero_ne_top
  simpa only [TranscendentalParameter.pairing_eq_sum_local_pairings, sum_projective_representatives, apply_projective_representative, matrix_family_pairing_comm (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y)] using (projective_lift_compatibility z).le _ fin
theorem exists_rank_measure_multiplier (φ : M.toint_102.Hom N.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    scalar_extension_of_values (fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)) = (scalar_extension_of_values z).hom φ hφ := measure_hom_scalar_extension p (prime_field_projective_points p K) (lift_projective_values p z) φ hφ
theorem mobius_transform_scalar_extension [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    scalar_extension_of_values (fun s => z (γ • s)) = (scalar_extension_of_values z).exists_polynomial_mobius_transform (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (prime_field_projective_points p K).image (γ' • ·) = prime_field_projective_points p K := by
    refine Finset.eq_of_subset_of_card_le (fun v wed_100 => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 wed_100
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, cartier_image_smul γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun t => ?_
  rw [TranscendentalParameter.finite_fiber_matrix_action, projective_values_lift, projective_values_lift, finite_fiber_map_eq_modification, finite_fiber_map_eq_modification, ← finite_point_modification_smul p _ _ t γ', image]
  refine finite_point_modification_congr p _ _ _ _ (forall_prime_representatives fun s => ?_)
  have : γ'⁻¹ • exists_intermediate_field_with_indep_generators (K := K) p s = exists_intermediate_field_with_indep_generators p (γ⁻¹ • s) := by rw [cartier_image_smul, map_inv]
  rw [this, apply_projective_representative, apply_projective_representative, smul_inv_smul]
theorem compatible_pair_projective_shift {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (t : ℝ≥0) :
    scalar_extension_of_values (fun s => z s ⊞₂ t • n) = scalar_extension_of_values z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (((p + 1) * t) • n) := by
  have := specialization_smul_sum p (prime_field_projective_points p K) (lift_projective_values p z) hn (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact hk s) fun _ => t
  rw [sum_projective_representatives, Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem projective_value_translate {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    projective_residue_value_3 (fun s => z s ⊞₂ t • n) v = projective_residue_value_3 z v ⊞₂ ((p + 1) * t) • n := by
  have := finite_modification_add_smul p (prime_field_projective_points p K) (lift_projective_values p z) v hn (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact hk s) fun _ => t
  rw [sum_projective_representatives, Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem projective_weight_smul (γ : GL (Fin 2) (ZMod p)) : projective_family_weight_2 (fun s => z (γ • s)) = projective_family_weight_2 z := by
  classical
  have h := ((scalar_extension_of_values z).depth_weight_transform (scalar_extension_of_values z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, ← mobius_transform_scalar_extension, scalar_extension_weight_eq, scalar_extension_weight_eq] at h
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h
theorem projective_weight_map (φ : M.toint_102.Hom N.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    projective_family_weight_2 (fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)) = projective_family_weight_2 z := by
  rw [projective_family_weight_2, ← scalar_extension_residue_value, exists_rank_measure_multiplier, TranscendentalParameter.hom_apply_fiber, map_preserves_integral_test, scalar_extension_residue_value, projective_family_weight_2]

omit [Infinite K] in
theorem core_action_fixed (c : CoreHypotheses M) {y : M.F} (h : Mri_100.weighted_witt_matrix_condition c.z c.z' y) : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y = y :=
  Mri_100.ext (funext fun t => c.compatible_submodule_fixed (h t))
omit [Infinite K] in
theorem finite_rank_ratio_estimate (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    ∃ c' : CoreHypotheses N, c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z ∧ c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (compatible_pair_map_iff φ hφ).2 c.adj_100, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem core_hypotheses_of_bounded_ratio (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') (y : M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) = c'.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Fin_101.map_mem_cone_of_maps_generators φ hφ y) := by
  have algebraic_relation_of_cofinite_specializations : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) y).hom φ hφ = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (Fin_101.map_mem_cone_of_maps_generators φ hφ y) :=
    TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [TranscendentalParameter.hom_apply_fiber, TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.recover_lattice_coordinate]
  rw [← TranscendentalParameter.matrix_action_eq_adjoint (Λ := ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0 OnePoint.infty c, ← TranscendentalParameter.matrix_action_eq_adjoint (Λ := ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0 OnePoint.infty c',
    ← algebraic_relation_of_cofinite_specializations, TranscendentalParameter.measure_preserving_hom_extension _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M)
theorem matrix_action_representative (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (scalar_extension_of_values fun s => z (γ • s)).matrix_action_value j (exists_intermediate_field_with_indep_generators p u) c = (scalar_extension_of_values z).matrix_action_value j (exists_intermediate_field_with_indep_generators p (γ • u)) c := by
  classical
  rw [mobius_transform_scalar_extension, TranscendentalParameter.matrix_action_equivariant, cartier_image_smul]
theorem rank_measure_comparison (φ : M.toint_102.Hom N.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (c' : CoreHypotheses N) (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    Fin_101.map_mem_cone_of_maps_generators φ hφ ((scalar_extension_of_values z).matrix_action_value j s c) = (scalar_extension_of_values fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)).matrix_action_value j s c' := by
  rw [exists_rank_measure_multiplier, TranscendentalParameter.measure_preserving_hom_extension _ _ _ c φ hφ c' hz hz']
theorem theta_level_eq_infty : ((scalar_extension_of_values z).matrix_action_value j s c).exists_computable_theta_level = (projective_residue_value_3 z OnePoint.infty).exists_computable_theta_level := by
  rw [TranscendentalParameter.theta_level_matrix_action, ← scalar_extension_residue_value, TranscendentalParameter.period_action_permutation]
theorem matrix_action_weight_eq : isi_100 ((scalar_extension_of_values z).matrix_action_value j s c) = projective_family_weight_2 z := by rw [TranscendentalParameter.integrality_matrix_action, scalar_extension_weight_eq]
variable {c}
omit [Algebra (ZMod p) K] in
theorem pairing_le_matrix_bilinear_form (ξ : scalar_extension_condition_1 p M) {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition c.z c.z' y) :
    matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) ≤ matrix_family_bilinear_form (ξ.matrix_action_value j s c) y := by
  have := ξ.bilinear_form_matrix_action (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) j s c
  rwa [TranscendentalParameter.matrix_action_eq_adjoint, core_action_fixed c hy] at this
theorem matrix_action_pairing {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition c.z c.z' y) : ∑ s, matrix_family_bilinear_form (z s) y ≤ matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) y :=
  (scalar_extension_pairing_bound z y).trans (pairing_le_matrix_bilinear_form j s _ hy)
variable {z} {n n' : M.F}
theorem bilinear_form_scalar_extension (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (h₁ : Mri_100.weighted_witt_matrix_condition c.z c.z' n)
    (h₂ : Mri_100.weighted_witt_matrix_condition c.z c.z' n') : matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) n = ∑ s, matrix_family_bilinear_form (z s) n ∧
      matrix_family_bilinear_form (scalar_extension_of_values z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ n) = ∑ s, matrix_family_bilinear_form (z s) n ∧ HomogeneousEliminationData n n' ((scalar_extension_of_values z).matrix_action_value j s c) := by
  have sum : ∑ s, matrix_family_bilinear_form (z s) n + ∑ s, matrix_family_bilinear_form (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.filtration_split_iff _).1 (hk s)
  have := hn.bilinear_le_adjoint_transform ((scalar_extension_of_values z).matrix_action_value j s c)
  have := scalar_extension_pairing_bound z n
  have := pairing_le_matrix_bilinear_form j s (scalar_extension_of_values z) h₁
  have := matrix_action_pairing z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [HomogeneousEliminationData]; linarith
theorem matrix_action_translate (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (h₁ : Mri_100.weighted_witt_matrix_condition c.z c.z' n)
    (h₂ : Mri_100.weighted_witt_matrix_condition c.z c.z' n') (t : ℝ≥0) :
    (scalar_extension_of_values fun s => z s ⊞₂ t • n).matrix_action_value j s c ⊞₂ ((p + 1) * t) • n' = (scalar_extension_of_values z).matrix_action_value j s c := by
  obtain ⟨e₁, e₂, par⟩ := bilinear_form_scalar_extension j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition c.z c.z' (r • n) := (c.adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.smul ((c.adj_100.filtration_split_iff _).1 h₁) r)
  have algebraic_relation_of_cofinite_specializations : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (r • n)).matrix_action_value j s c = r • n := by rw [TranscendentalParameter.matrix_action_eq_adjoint, core_action_fixed c local_derivation_defect_le]
  have box : TranscendentalParameter.matrix_action_value (scalar_extension_of_values z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (r • n)) j s c =
      (scalar_extension_of_values z).matrix_action_value j s c ⊞₂ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (r • n)).matrix_action_value j s c := by
    refine Mri_100.transfer_cone_add _ _ _ _ _ ?_
    change matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) ((TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (r • n)).matrix_action_value j s c) = _
    rw [algebraic_relation_of_cofinite_specializations, TranscendentalParameter.filtration_transform_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, e₁, e₂]
  rw [compatible_pair_projective_shift z hn hk, box, algebraic_relation_of_cofinite_specializations]
  exact HomogeneousEliminationData.presentation_support_restriction (compatible_pair_smul_1 hn r) (par.bilinear_rat_smul_left r)

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
