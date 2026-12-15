module

public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.Core_M77016
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem}

abbrev UniformBoxBounds (d : SubspaceDegree A) (C : ℝ) : Prop := d.UniformBoxBounds C

structure IsRat (d : SubspaceDegree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.type_a_weight_parity_condition y
  mean : y.mul_volume_ball_le_lintegral_of_circle_average = 0
  range : filtration_level_condition y R
  ht : d.D y ≤ B

theorem rational_place_system_dense (A : DenseRationalPlaceSystem) : A.toNormalizedMeasureAction.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toNormalizedMeasureAction.IsDense := rational_place_system_dense A

theorem paired_integrals_unit (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
theorem map_to_residue_field_smul (P) (g : residue_coordinate_space) (y : A.M.F) : A.map_105 P (g • y) = g • A.map_105 P y := DenseRationalPlaceSystem.residue_map_permute P g y
theorem residue_map_preserves_invariants (P) (y : A.M.F) : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (A.map_105 P y) = isi_100 y :=
  ⟨DenseRationalPlaceSystem.residue_map_preserves_invariants P y, DenseRationalPlaceSystem.integrality_test_map_residue P y⟩
theorem dist_map_to_residue_field_le (P) (y z : A.M.F) : dist (A.map_105 P y) (A.map_105 P z) ≤ dist y z := by
  simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul y z
theorem scale_radius_map_residue (P) {y : A.M.F} {δ R : ℝ} :
    (filtration_level_condition y R → filtration_level_condition (A.map_105 P y) R) ∧ (scale_radius_condition y δ R → scale_radius_condition (A.map_105 P y) δ R) :=
  scale_radius_pullback _ (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P)
theorem residue_map_valuation_matrix (P) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : A.map_105 P (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) = witt_lift_matrix_condition (A.res P) Z :=
  A.map_to_residue_field_apply_of_eventual_model P (eventual_residue_model_of_local h)
theorem restrict_coordinate_element (P) (I : Finset prime_measure_index) : A.map_105 P (finite_coordinate_element A.toNormalizedMeasureAction I) = finite_coordinate_element (A.res P) I :=
  A.map_to_residue_field_apply_of_eventual_model P (eventual_residue_model_top I)
theorem exists_finite_variable_support {y : A.M.F} (h : A.type_a_weight_parity_condition y) : ∃ I, supported_on_variables I y :=
  h.polynomial_subalgebra_restriction.imp fun I hI => residue_model_supported_on_variables fun t => Fin_101.generated_sublattice_mem_divisor_data_1 (hI I subset_rfl t)
theorem mem_polar_cone_of_action_eq_zero {y : A.M.F} (h : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : mem_polar_cone_1 y := mem_polar_cone_of_eq_zero A.prod h

variable {d : SubspaceDegree A} {C : ℝ}
private theorem height_scalar_action (y : A.M.F) (c : ℝ) : d.D (y.represents_ultralimit_scalar_action c) = d.D y := by simpa using d.density_shift_smul 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem exists_bounded_local_ideal_expansion (hA : UniformBoxBounds d C) : IsRat d 0 0 0 :=
  ⟨.exists_bounded_local_ideal_expansion, Mri_100.projection_eq_zero_of_galois, ⟨Mri_100.const_step_eq_top (by simp), fun _ => Mri_100.const_step_eq_bot_of_lt⟩, d.degree_zero_1.le⟩
theorem g (hA : UniformBoxBounds d C) (h : IsRat d y R B) (g : residue_coordinate_space) : IsRat d (g • y) R B :=
  ⟨h.fin.aeval_preserves_congruence g, (smul_preserves_invariants g y).2.trans h.mean, (filtration_conditions_smul (δ := 0) g).1 h.range, (d.degree_invariant_of_weight_parity g h.fin).trans_le h.ht⟩
theorem smul (hA : UniformBoxBounds d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [Mri_100.residue_weight_eq_succ, h.mean, mul_zero], h.range.smul c, by
    rw [← height_scalar_action _ 0, d.density_shift_smul]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem exists_maximal_ideal_of_valuation (hA : UniformBoxBounds d C) (h : A.type_a_weight_parity_condition y) (hR : filtration_level_condition y R) : IsRat d y.exists_maximal_ideal_of_valuation (R + |y.mul_volume_ball_le_lintegral_of_circle_average|) (d.D y) :=
  ⟨h.represents_ultralimit_scalar_action _, Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) y, abs_neg y.mul_volume_ball_le_lintegral_of_circle_average ▸ hR.represents_ultralimit_scalar_action _, (height_scalar_action y _).le⟩
theorem prime_weight_bound_of_uniform_estimate (hA : UniformBoxBounds d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (a + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average|) B :=
  (exists_maximal_ideal_of_valuation hA (h.fin.prime_weight_bound_of_uniform_estimate a) (filtration_level_of_weight_bound a y)).mono le_rfl ((d.level_bound_antitone h.fin a).trans h.ht)
theorem modular_transition (hA : UniformBoxBounds d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.type_a_weight_parity_condition w ∧ scale_radius_condition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨θ, ⟨measure_parameter, θ₁⟩, hD⟩ := d.exists_agreeing_functional h.fin hδ
  have step : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have mab_100 : dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y ≤ 2 * δ := by
    have shift := Mri_100.dist_scalar_action (paired_integrals_unit A) (y.modular_transition δ θ hδ) (-θ)
    have round := Mri_100.dist_discretization_le (θ := θ) hδ y
    rw [paired_integrals_unit A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg measure_parameter] at shift
    linarith [dist_triangle ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) y]
  refine ⟨_, (h.fin.modular_transition θ hδ).represents_ultralimit_scalar_action _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, mab_100,
    (dist_normalize_le_of_zero (paired_integrals_unit A) _ h.mean).2.trans mab_100⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (height_scalar_action _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem box_bound_filtration_sum (hA : UniformBoxBounds d C) {z : A.M.F} (h : A.type_a_weight_parity_condition z) {ϑ : ℝ} (theta_pos_1 : 0 < ϑ) {r : ℕ} (hz : scale_radius_condition z ϑ (r * ϑ)) :
    (∀ a, A.type_a_weight_parity_condition (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .algebraic_independent_of_adjoin_eq_top (h.2 a), ?_⟩
  rw [SubspaceDegree.D, scale_radius_condition_1.integral_step_eq_sum_1 theta_pos_1 hz d.deg d.degree_bound_of_coordinates_mem d.degree_top_1 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.residual_rank_eq_neg]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem exists_close_prime_approximation (hA : UniformBoxBounds d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.type_a_weight_parity_condition (y' ⊞₂ z') ∧ filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.map_105 P (y' ⊞₂ z')) (A.map_105 P y' ⊞₂ A.map_105 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.map_105 P y') (A.map_105 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', exists_map_of_commuting_action, my, derivation_y_eq, ny, -⟩ := hy.modular_transition hA hδ le_rfl
  obtain ⟨z', finite_of_separating_valuations, prime_ideal_matrix_lift, ReductionBounds, nz, -⟩ := hz.modular_transition hA hδ le_rfl
  have h_measurable : scale_radius_condition_1 y' δ S := ⟨my.1, my.2.mono hR⟩
  have satisfies_system_after_base_change : scale_radius_condition_1 z' δ S := ⟨prime_ideal_matrix_lift.1, prime_ideal_matrix_lift.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.nonneg_of_filtration_level (paired_integrals_unit A)]
  have h_loc_5334 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS exists_map_of_commuting_action finite_of_separating_valuations h_measurable satisfies_system_after_base_change
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg h_loc_5334)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.homogeneous_gradient_estimate P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summable_log_prime_weights hδ exists_map_of_commuting_action finite_of_separating_valuations h_measurable satisfies_system_after_base_change).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y' z')
    simp only [SubspaceDegree.profile_distance] at box
    simp only [mul_comm (A.homogeneous_gradient_estimate _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.homogeneous_gradient_estimate P y' z', ny, nz, exists_map_of_commuting_action.box finite_of_separating_valuations, (my.2.box prime_ideal_matrix_lift.2).mono (by linarith),
    by simpa using part ∅, fun P => DenseRationalPlaceSystem.scale_expression_nonneg P y' z',
    fun T => by linarith [part T, d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box finite_of_separating_valuations)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.gradient_square_bound hδ exists_map_of_commuting_action finite_of_separating_valuations h_measurable satisfies_system_after_base_change P
  refine ⟨gp, ?_⟩
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue]
  linarith

end Ari_102.PrimeLocalAnalysis
