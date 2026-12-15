module
public import P.MatrixBoundsOfEntrywiseApprox_M75951
public import P.EvalAppendRenameRight_M50171
public import P.ScaledDistanceLe_M13891
public import P.ResidueDistanceBound_M87672

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasures
variable [w_arith.Pri_100.Ari_100]
open MetricCone ModularMeasure_3
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section AdmissibleSequenceBounds
variable {lam η τ κ ℓ δ π : ℝ} {T : Tow_100 W n lam η} (ok : AffineRelationSystem (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (mid : AdjointInvariantProjector T j δ yh) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
  {distinguished_filtration : W.M.F} (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π)
include mid hE
include ok hp hj uniform_points_of_torsion_orbit_sum hπ
end AdmissibleSequenceBounds
variable {s : Sc} {T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)} {κ ℓ δ : ℝ} (ok : AffineRelationSystem (p ^ n) s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : CommonModulusApproximation_1 s (p ^ n) q q')
  {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (mid : AdjointInvariantProjector T j δ yh)
include ok hj mid
omit hp in
theorem _root_.w_arith.Pri_100.paired_transform_comparison {E₁ E₂ E₁' E₂' : characteristic_locus → ZMod (p ^ n)} {V₁ V₂ : characteristic_locus → ℤ} (h₁ : prime_power_residue_family_condition s E₁ V₁) (h₂ : prime_power_residue_family_condition s E₂ V₂)
    (h₁' : prime_power_residue_family_condition s E₁' V₁) (h₂' : prime_power_residue_family_condition s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) (yh E₁' ⊞₂ s.height_one_prime_weight • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.exists_uniform_approximation_exponent.mab_100 mid.eqv mid.up h₁.1 h₁'.1 (residue_disagreement_le_div h₁ h₁')
  rw [ok.coe_lambda_to_nnreal] at this
  linarith [dist_translate_scaled_sum (yh E₁) (s.height_one_prime_weight • T.G j E₂) (yh E₁') (s.height_one_prime_weight • T.G j E₂'), w_arith.Pri_100.scaled_distance_le (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.w_arith.Pri_100.residue_distance_bound_2 {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (h₁ : prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X)) (h₂ : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y)) :
    ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧ ∀ E₁' E₂', prime_power_residue_family_condition s E₁' (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂' (exists_uniform_adjoint_residual_bound B.Y) →
      dist z (yh E₁' ⊞₂ s.height_one_prime_weight • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have h_loc_5373 := (B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two).1
  refine ⟨filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂), bounded_filtration_map_mem _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have mab_100 := dist_filtration_map_le (exi_114 B.X B.Y) (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smul_box_add, mid.eqv g _ h₁.1, smul_comm g, (T.equivariant_filtration_of_le j hj.le).eqv g _ h₂.1]
    exact w_arith.Pri_100.paired_transform_comparison ok hj mid (prime_power_condition_reindex h₁ h_loc_5373 (by analytic_polynomial_condition_holds_2) hg) (prime_power_condition_reindex h₂ h_loc_5373 (by analytic_polynomial_condition_holds_2) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add mab_100 (w_arith.Pri_100.paired_transform_comparison ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.w_arith.Pri_100.uniform_approximation_error_bound : ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
    (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) →
      dist z (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z)) ≤ π →
      isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) →
        dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two
  obtain ⟨h_loc_7815, h_loc_7414, iterate_six_apply⟩ := uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)
  have sh := sz.share
  have finite_bound_of_canonical_heights := sz.exception_bound_nonneg
  obtain ⟨h_arg_11976, h_arg_3903, h_arg_12852⟩ := sz.lie_representation_subquotient _ h_loc_7815
  obtain ⟨adjoin_complex_parameters, us, is, zero_free_polydisc_iff_ring_bifiltration⟩ := exists_independent_uniform_coupling (V := derivation_residue_set _ (exists_uniform_adjoint_residual_bound (complex_vector_action B 6))) iterate_six_apply (fun _ _ e => by rw [derivation_residue_set, derivation_residue_set, exists_uniform_adjoint_residual_bound, exists_uniform_adjoint_residual_bound, e]) h_arg_3903
  obtain ⟨E₀, u₀, p₀⟩ := sz.exists_invariant_lift_mod_submodule _ h_loc_7414
  obtain ⟨E₂, finite_index_system_data, i₂, p₂⟩ := exists_independent_uniform_coupling (V := derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y)) is.symm (by analytic_polynomial_condition_holds_2) u₀
  replace zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration.trans h_arg_12852
  replace p₂ := p₂.trans p₀
  have h_loc_12332 : Indep E₂ (exi_114 adjoin_complex_parameters (complex_vector_action B 6)) := indep_of_observable_left i₂ (observable_relation_prime_power_zero_one _ _)
  set E₁ := homogeneous_gluing_base_change adjoin_complex_parameters E₂ (-6)
  have hE : siegel_uniformization_1 (exi_114 E₁ E₂) := uniformization_shear_3 (uniformization_of_pair_transform us finite_index_system_data (indep_of_observable_relation h_loc_12332 (observable_relation_prime_power_zero_one _ _)).symm) _
  have log_height_ratio_le : homogeneous_gluing_base_change E₁ E₂ 6 = adjoin_complex_parameters := funext fun ω => by simp [E₁, homogeneous_gluing_base_change]
  have p₁ := sz.gluing_exception_measure B zero_free_polydisc_iff_ring_bifiltration p₂
  have h_loc_2218 : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) := ⟨finite_index_system_data, by linarith⟩
  have h_loc_18381 : ∀ v : Fin 3, prime_power_residue_family_condition s (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) (exists_uniform_adjoint_residual_bound (complex_vector_action B (polynomial_bound_by_sixth_power v))) := fun v =>
    ⟨(uniform_pair_iff.1 (uniformization_shear_3 hE _)).1, by linarith [sz.gluing_exception_measure_bound B p₁ p₂ (polynomial_bound_le_six v)]⟩
  obtain ⟨z, finite_of_separating_valuations, mab_100⟩ := w_arith.Pri_100.residue_distance_bound_2 ok hj B sz mid ⟨(uniform_pair_iff.1 hE).1, by linarith⟩ h_loc_2218
  refine ⟨z, finite_of_separating_valuations, mab_100, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z
  have transform_polynomial_pair : bou_100 (exi_114 B.X B.Y) u := bounded_parameter_combination hp uXY.1 (fun v => parameter_set_smul B finite_of_separating_valuations _) _
  set distinguished_filtration := weighted_triple_value (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E₂ with uniform_points_of_torsion_orbit_sum
  have exists_map_of_commuting_action : ∀ v : Fin 3, bou_100 (exi_114 E₁ E₂) (yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E₂) := fun v =>
    exists_uniform_witt_bound_1 (bounded_parameter_gluing mid hE _) (bounded_and_zero_smul (((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data).mono (coordinate_pair_relation _ _)) _)
  have close : dist distinguished_filtration u ≤ 3 * e := by
    refine (dist_weighted_triple_le_sum hp hE.1 uXY.1 exists_map_of_commuting_action (fun v => parameter_set_smul B finite_of_separating_valuations _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (mab_100 _ _ (sz.residual_bound_reindex B (h_loc_18381 v)) (sz.residue_condition_reindex B h_loc_2218 (polynomial_bound_by_sixth_power v))).trans he
    rwa [← _root_.dist_smul (B.g (polynomial_bound_by_sixth_power v)), smul_box_add, smul_comm (B.g _), mid.eqv _ _ ((h_loc_18381 v).1.prime_power_lift_condition_reindex _),
      (T.equivariant_filtration_of_le j hj.le).eqv _ _ (finite_index_system_data.prime_power_lift_condition_reindex _), reindex_inv_cancel_1, reindex_inv_cancel_1, dist_comm] at this
  have close' : dist (filtration_level_condition_bounded_filtration_map adjoin_complex_parameters distinguished_filtration) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) u) ≤ 3 * e := by
    rw [← bounded_filtration_map_eq h_loc_12332 (observable_relation_prime_power_zero_one _ _) ((bounded_parameter_combination hp hE.1 exists_map_of_commuting_action _).mono
        (observable_relation_pair_1 (observable_relation_glue (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _) _) (observable_relation_prime_power_zero_one _ _))),
      ← bounded_filtration_map_eq is.symm (coordinate_pair_relation _ _) (transform_polynomial_pair.mono (trace_bound_composition B 6))]
    exact (dist_filtration_map_le_1 _ _ _).trans close
  have h_surj_33 := (projector_value_le_add_dist _ _).trans (add_le_add hπ close)
  have low := gluing_finite_approximation ok hp hj mid hE uniform_points_of_torsion_orbit_sum h_surj_33 (by positivity)
  have high := transported_observable_close ok hp hj mid hE uniform_points_of_torsion_orbit_sum h_surj_33
  rw [log_height_ratio_le] at low high
  have submodule_dimension_bound_of_span : 0 ≤ 2 * s.lam * κ := by have := ok.node_value_nonneg; have := ok.kappa_nonneg; positivity
  have main := equivariant_approximation_bound_1 (T.transfer_eq j hj) (T.conjugate_diagonal_quadratic_le j hj) us (bounded_filtration_map_mem adjoin_complex_parameters distinguished_filtration) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right submodule_dimension_bound_of_span))
    ((add_le_add_left ((projector_value_le_add_dist _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.prime_measure_identity j hj _ us).trans hQ)
  have last := (ok.exists_uniform_approximation_exponent.uniformized_family_estimate (T.transfer_eq j hj).eqv (T.conjugate_diagonal_quadratic_le j hj) us hat.1
    (residue_disagreement_le_div ⟨us, zero_free_polydisc_iff_ring_bifiltration.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.exp_factor_le_scale_sq ok.kappa_nonneg)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (filtration_level_condition_bounded_filtration_map adjoin_complex_parameters distinguished_filtration) _ ▸ close') main last)
end Ari_102.PrimeLocalAnalysis.ModularMeasures
