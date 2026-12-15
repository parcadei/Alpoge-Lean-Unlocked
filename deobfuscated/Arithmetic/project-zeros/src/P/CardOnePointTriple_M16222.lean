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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K}
namespace PrimeMeasureOperators

section coprime_plane_polynomial_conditions
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem sum_projective_line_const (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul]; push_cast; ring
theorem apply_projective_representative (z : OnePoint (ZMod p) → M.F) (s) : lift_projective_values p z (exists_intermediate_field_with_indep_generators (K := K) p s) = z s := by
  simp only [lift_projective_values]; rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := K) p).injective s]
theorem sum_projective_representatives {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ prime_field_projective_points p K, F v = ∑ s, F (exists_intermediate_field_with_indep_generators p s) :=
  Finset.sum_map _ _ _
theorem forall_prime_representatives {P : OnePoint K → Prop} (h : ∀ s, P (exists_intermediate_field_with_indep_generators p s)) : ∀ v ∈ prime_field_projective_points p K, P v :=
  fun _ wed_100 => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100; exact h s
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem representative_infty : exists_intermediate_field_with_indep_generators p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem cartier_image_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    exists_intermediate_field_with_indep_generators (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • exists_intermediate_field_with_indep_generators (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_prime_projective_line : (prime_field_projective_points p K).card = p + 1 := by
  simp only [prime_field_projective_points, Finset.card_map, Finset.card_univ, card_one_point_triple]
end coprime_plane_polynomial_conditions

variable (z z' : OnePoint (ZMod p) → M.F)
theorem projective_values_lift : scalar_extension_of_values z = linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p z) := rfl
theorem scalar_extension_residue_value (t : OnePoint K) : (scalar_extension_of_values z).exi_113 t = projective_residue_value_3 z t := finite_fiber_map_eq_modification p _ _ t
theorem projective_lift_compatibility : TranscendentalParameter.ExtremalGrowthParameter (prime_field_projective_points p K) (lift_projective_values p z) (scalar_extension_of_values z) := transcendental_submodule_condition p _ _
theorem scalar_extension_weight_eq : isi_100 (scalar_extension_of_values z) = projective_family_weight_2 z := finite_modification_invariant p _ _ OnePoint.infty
theorem scalar_extension_error_bound (ξ : scalar_extension_condition_1 p M) :
    TranscendentalParameter.PolynomialGrowthFiltration (prime_field_projective_points p K) (lift_projective_values p z) ξ = ∑ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) ξ - ξ.coefficient_bound_of_algebraic_independence := by
  unfold TranscendentalParameter.PolynomialGrowthFiltration; rw [sum_projective_representatives]; simp only [apply_projective_representative]
theorem dist_scalar_extension_le_sum : dist (scalar_extension_of_values z) (scalar_extension_of_values z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_projective_representatives, apply_projective_representative] using (projective_lift_compatibility z).dist_le_of_approx_minimizers (projective_lift_compatibility z')
theorem projective_weight_le_sum : projective_family_weight_2 z ≤ ∑ s, isi_100 (z s) := by
  have h := finite_modification_le_sum p (prime_field_projective_points p K) (lift_projective_values p z) OnePoint.infty
  simp only [sum_projective_representatives, apply_projective_representative] at h; exact h
theorem projective_weight_le_add_sum_dist : projective_family_weight_2 z ≤ projective_family_weight_2 z' + ∑ s, dist (z s) (z' s) := by
  rw [← scalar_extension_weight_eq z, ← scalar_extension_weight_eq z']; unfold isi_100
  linarith [dist_triangle (scalar_extension_of_values z) (scalar_extension_of_values z') 0, dist_scalar_extension_le_sum z z']
theorem action_value_sum (t : OnePoint K) : (projective_residue_value_3 z t).mul_volume_ball_le_lintegral_of_circle_average = ∑ s, (z s).mul_volume_ball_le_lintegral_of_circle_average := by
  have h := projection_finite_modification p (prime_field_projective_points p K) (lift_projective_values p z) t
  simp only [sum_projective_representatives, apply_projective_representative] at h; exact h
theorem scalar_extension_pairing_bound (y : M.F) : ∑ s, matrix_family_bilinear_form (z s) y ≤ matrix_family_bilinear_form (scalar_extension_of_values z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) := by
  have h := (projective_lift_compatibility z).le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) (by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes])
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings, sum_projective_representatives] at h; simp only [apply_projective_representative] at h
  exact h.trans_eq (matrix_family_pairing_comm _ _)
theorem exists_rank_measure_multiplier (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    scalar_extension_of_values (fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)) = (scalar_extension_of_values z).hom φ hφ :=
  measure_hom_scalar_extension p _ _ φ hφ
theorem mobius_transform_scalar_extension [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    scalar_extension_of_values (fun s => z (γ • s)) = (scalar_extension_of_values z).exists_polynomial_mobius_transform (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun t => ?_
  rw [TranscendentalParameter.finite_fiber_matrix_action, scalar_extension_residue_value, scalar_extension_residue_value]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • exists_intermediate_field_with_indep_generators (K := K) p u = exists_intermediate_field_with_indep_generators p (γ⁻¹ • u) := fun u => by rw [cartier_image_smul, map_inv]
  have h_loc_2541 : (prime_field_projective_points p K).image (γ' • ·) = prime_field_projective_points p K := by
    ext v
    simp only [prime_field_projective_points, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, wed_100⟩ => ⟨γ • u, by rw [cartier_image_smul, hu, wed_100]⟩,
      fun ⟨u, hu⟩ => ⟨exists_intermediate_field_with_indep_generators p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← cartier_image_smul, smul_inv_smul, hu]⟩⟩
  have h := finite_point_modification_smul p (prime_field_projective_points p K) (lift_projective_values p fun s => z (γ • s)) t γ'
  rw [h_loc_2541] at h
  refine h.symm.trans (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 wed_100
  rw [hinv, apply_projective_representative, smul_inv_smul]; exact (apply_projective_representative z u).symm
theorem compatible_pair_projective_shift {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (t : ℝ≥0) :
    scalar_extension_of_values (fun s => z s ⊞₂ t • n) = scalar_extension_of_values z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (((p + 1) * t) • n) := by
  have h := specialization_smul_sum p (prime_field_projective_points p K) (lift_projective_values p z) hn
    (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_prime_projective_line, nsmul_eq_mul] at h; push_cast at h; exact h
theorem projective_value_translate {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    projective_residue_value_3 (fun s => z s ⊞₂ t • n) v = projective_residue_value_3 z v ⊞₂ ((p + 1) * t) • n := by
  have h := finite_modification_add_smul p (prime_field_projective_points p K) (lift_projective_values p z) v hn
    (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_prime_projective_line, nsmul_eq_mul] at h; push_cast at h; exact h
theorem projective_weight_smul (γ : GL (Fin 2) (ZMod p)) : projective_family_weight_2 (fun s => z (γ • s)) = projective_family_weight_2 z :=
  PrimeLocalAnalysis.projective_weight_smul γ z
theorem projective_weight_map (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    projective_family_weight_2 (fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)) = projective_family_weight_2 z :=
  rank_transfer_of_unit_bound φ hφ z

omit [Infinite K] in
theorem core_action_fixed (c : CoreHypotheses M) {y : M.F} (h : Mri_100.weighted_witt_matrix_condition c.z c.z' y) : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y = y :=
  Mri_100.filtration_ext_of_dense dense_univ fun a _ => by rw [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]; exact c.compatible_submodule_fixed (h a)
omit [Infinite K] in
theorem finite_rank_ratio_estimate (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) :
    ∃ c' : CoreHypotheses N, c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z ∧ c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨Fin_101.map_mem_cone_of_maps_generators φ hφ c.z, Fin_101.map_mem_cone_of_maps_generators φ hφ c.z', c.R, Fin_101.compatible_pair_map_iff φ hφ c.adj_100,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [Fin_101.map_filtration_step_2]
  · rw [h₁ a]
  · rw [h₂, int_102.Hom.app_top]
  · rw [h₃, int_102.Hom.app_bot]
theorem core_hypotheses_of_bounded_ratio (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') (y : M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) = c'.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Fin_101.map_mem_cone_of_maps_generators φ hφ y) := by
  have e : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) y).hom φ hφ = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (Fin_101.map_mem_cone_of_maps_generators φ hφ y) :=
    Mri_100.ext (funext fun _ => rfl)
  have h := TranscendentalParameter.measure_preserving_hom_extension (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, TranscendentalParameter.matrix_action_eq_adjoint, TranscendentalParameter.matrix_action_eq_adjoint, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M)
theorem matrix_action_representative (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (scalar_extension_of_values fun s => z (γ • s)).matrix_action_value j (exists_intermediate_field_with_indep_generators p u) c = (scalar_extension_of_values z).matrix_action_value j (exists_intermediate_field_with_indep_generators p (γ • u)) c := by
  classical
  rw [mobius_transform_scalar_extension, TranscendentalParameter.matrix_action_equivariant, cartier_image_smul]
theorem rank_measure_comparison (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (c' : CoreHypotheses N) (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    Fin_101.map_mem_cone_of_maps_generators φ hφ ((scalar_extension_of_values z).matrix_action_value j s c) =
      (scalar_extension_of_values fun s => Fin_101.map_mem_cone_of_maps_generators φ hφ (z s)).matrix_action_value j s c' := by
  rw [exists_rank_measure_multiplier z φ hφ, TranscendentalParameter.measure_preserving_hom_extension _ _ _ _ φ hφ c' hz hz']
theorem theta_level_eq_infty : ((scalar_extension_of_values z).matrix_action_value j s c).exists_computable_theta_level = (projective_residue_value_3 z OnePoint.infty).exists_computable_theta_level := by
  rw [TranscendentalParameter.theta_level_matrix_action, ← scalar_extension_residue_value, TranscendentalParameter.period_action_permutation]
theorem matrix_action_weight_eq : isi_100 ((scalar_extension_of_values z).matrix_action_value j s c) = projective_family_weight_2 z := by
  rw [TranscendentalParameter.integrality_matrix_action, scalar_extension_weight_eq]
variable {c}
omit [Algebra (ZMod p) K] in
theorem pairing_le_matrix_bilinear_form (ξ : scalar_extension_condition_1 p M) {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition c.z c.z' y) :
    matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) ≤ matrix_family_bilinear_form (ξ.matrix_action_value j s c) y := by
  simpa only [TranscendentalParameter.matrix_action_eq_adjoint, core_action_fixed c hy] using TranscendentalParameter.bilinear_form_matrix_action ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) j s c
theorem matrix_action_pairing {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition c.z c.z' y) :
    ∑ s, matrix_family_bilinear_form (z s) y ≤ matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) y :=
  (scalar_extension_pairing_bound z y).trans (pairing_le_matrix_bilinear_form j s (scalar_extension_of_values z) hy)
variable {z} {n n' : M.F}
theorem bilinear_form_scalar_extension (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s))
    (h₁ : Mri_100.weighted_witt_matrix_condition c.z c.z' n) (h₂ : Mri_100.weighted_witt_matrix_condition c.z c.z' n') :
    matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) n = ∑ s, matrix_family_bilinear_form (z s) n ∧
      matrix_family_bilinear_form (scalar_extension_of_values z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ n) = ∑ s, matrix_family_bilinear_form (z s) n ∧ HomogeneousEliminationData n n' ((scalar_extension_of_values z).matrix_action_value j s c) := by
  have : ∑ s, matrix_family_bilinear_form (z s) n + ∑ s, matrix_family_bilinear_form (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.filtration_split_iff (z u)).1 (hk u)
  have := matrix_action_pairing z j s h₁
  have := matrix_action_pairing z j s h₂
  have := hn.bilinear_le_adjoint_transform ((scalar_extension_of_values z).matrix_action_value j s c)
  have := pairing_le_matrix_bilinear_form j s (scalar_extension_of_values z) h₁
  have := scalar_extension_pairing_bound z n
  refine ⟨by linarith, by linarith, ?_⟩
  change matrix_family_bilinear_form _ n + matrix_family_bilinear_form _ n' = 0; linarith
theorem matrix_action_translate (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s))
    (h₁ : Mri_100.weighted_witt_matrix_condition c.z c.z' n) (h₂ : Mri_100.weighted_witt_matrix_condition c.z c.z' n') (t : ℝ≥0) :
    (scalar_extension_of_values fun s => z s ⊞₂ t • n).matrix_action_value j s c ⊞₂ ((p + 1) * t) • n' =
      (scalar_extension_of_values z).matrix_action_value j s c := by
  obtain ⟨e₁, e₂, to_homogeneous_elimination_data⟩ := bilinear_form_scalar_extension j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (m • n)).matrix_action_value j s c = m • n := by
    rw [TranscendentalParameter.matrix_action_eq_adjoint, core_action_fixed c (c.adj_100.weighted_matrix_condition_smul_2 h₁ m)]
  have hip : matrix_family_bilinear_form ((scalar_extension_of_values z).matrix_action_value j s c) ((TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (m • n)).matrix_action_value j s c) =
      matrix_family_bilinear_form (scalar_extension_of_values z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (m • n)) := by
    rw [hc, TranscendentalParameter.filtration_transform_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, e₁, e₂]
  have h := Mri_100.transfer_cone_add (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c) (IterateGrowthBounds.val_iterate_eq j s c) (IterateGrowthBounds.iterate_top j s c) _ _ hip
  change TranscendentalParameter.matrix_action_value _ j s c = TranscendentalParameter.matrix_action_value _ j s c ⊞₂ TranscendentalParameter.matrix_action_value _ j s c at h
  rw [compatible_pair_projective_shift z hn hk t, h, hc]
  exact (hn.smul m).double_translate_eq_self (hn.weighted_matrix_condition_smul_1 ((hn.weighted_condition_iff_elimination).2 to_homogeneous_elimination_data) m)

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
