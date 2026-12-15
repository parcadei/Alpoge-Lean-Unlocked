module
public import P.EvalDetMulDet_M65529
public import P.EvalAppendRenameRight_M50171
public import P.FiniteScaleParameters_M88361
public import P.CharacteristicLocusCongruence_M91534

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p) {T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (characteristic_locus → ZMod q) → W.M.F} (hS : HomogeneousMonomialCircuit T j δ yo) {ρ : ℝ≥0}
include h hS
theorem _root_.w_arith.Pri_100.uniformization_measure_estimate (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → siegel_uniformization_1 E' → isi_100 (ρ • T.q j E ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W E') ≤ D)
    (hν : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (padic_family_element s.height_one_prime_weight ρ yo E)) ≤ ν) :
    observable_family_close (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.height_one_prime_weight • T.G (j + 1) E) (padic_family_element s.height_one_prime_weight ρ yo) :=
    fun E' E hu => by
  obtain ⟨h_loc_3626, successor_subspace, h_loc_17204⟩ := uniform_pair_iff.1 hu
  obtain ⟨X, h_loc_6993, iX⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  have h_loc_14092 := uniformization_of_pair_transform h_loc_6993 successor_subspace (indep_of_observable_relation iX (coordinate_pair_relation _ _))
  obtain ⟨B, h_loc_23199, mem_period_index_set⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) (h_loc_3626.1.exi_114 h_loc_14092.1)
  have equivariant_filtration_assignment_of_approx := T.transfer_eq j hj
  have h_loc_10316 := uniformization_coordinate_bound h_loc_14092
  set matrix_pair_compatible_1 := valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω with h_loc_3366
  have h_loc_5420 : observable_relation matrix_pair_compatible_1 (exi_114 X E) := by rw [h_loc_3366]; analytic_polynomial_condition_holds_2
  have step : ∀ {B₁ A : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 (exi_114 B₁ A) → Indep (exi_114 B₁ A) (exi_114 X E) →
      dist (filtration_level_condition_bounded_filtration_map (exi_114 A E) ((ρ • T.q j B₁ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W fun ω => A ω + B₁ ω) ⊞₂ eva_110 s.height_one_prime_weight ρ yo X E))
        (s.height_one_prime_weight • T.G (j + 1) A ⊞₂ padic_family_element s.height_one_prime_weight ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W fun ω => A ω + B₁ ω) ⊞₂ eva_110 s.height_one_prime_weight ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo matrix_pair_compatible_1) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} h_loc_19197 h_loc_5389 => by
    obtain ⟨h_arg_2514, eval_det_mul_det_mem, i₁⟩ := uniform_pair_iff.1 h_loc_19197
    obtain ⟨uS, coefficient_ring_hom_1⟩ := shift eval_det_mul_det_mem i₁.symm (random_variable_relation_refl B₁)
    have quadratic_forms_eq_sum_embeddings := (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_arg_2514).smul ρ
    have h_loc_20774 := (mem_polar_cone_of_local (W := W) uS.1).smul s.height_one_prime_weight
    have projective_realization_bound : bou_100 (exi_114 B₁ A) (ρ • T.q j B₁) := bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_arg_2514 (observable_relation_prime_power_zero_one _ _) ρ
    have arithmetic_parameter_bound_3 : bou_100 (exi_114 B₁ A) (s.height_one_prime_weight • witt_lift_matrix_condition W fun ω => A ω + B₁ ω) := bounded_smul_of_uniform valuation_assignment_equivariant uS (by analytic_polynomial_condition_holds_2) _
    have mem_succ_of_bounded_iteration := (indep_sum_polar_properties coefficient_ring_hom_1.symm quadratic_forms_eq_sum_embeddings (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_arg_2514 (random_variable_relation_refl _) ρ) (bounded_and_zero_smul (bounded_parameter_set_of_loc uS.1) s.height_one_prime_weight)).2 h_loc_20774
    constructor
    · have e := equivariant_transport_eq (frame_smul_equiv equivariant_filtration_assignment_of_approx.eqv ρ) s.height_one_prime_weight (uniformization_of_pair_transform eval_det_mul_det_mem h_arg_2514 i₁.symm)
      obtain ⟨n₄, h_le_4040⟩ := T.scaled_mem_polar_cone j hj ρ hρ A eval_det_mul_det_mem
      have e' := padic_element_eq_filtered_image s.height_one_prime_weight ρ hS.eqv h_loc_14092
      have := independent_bounded_parameters h_loc_5389 (coordinate_pair_relation _ _) (coordinate_pair_relation _ _) (exists_uniform_witt_bound_1 projective_realization_bound arithmetic_parameter_bound_3) (determinant_evaluation_bounded s.height_one_prime_weight ρ hS.eqv h_loc_14092) mem_succ_of_bounded_iteration (e ▸ n₄)
        (hD _ _ h_arg_2514 uS) (e' ▸ hν E successor_subspace)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((uniform_pair_bounded_comparison _ _ _).trans (Real.le_sqrt_of_sq_le h_le_4040)))
    · rw [eva_110, ← (polar_cone_of_indep h_loc_5389 quadratic_forms_eq_sum_embeddings h_loc_20774 mem_succ_of_bounded_iteration projective_realization_bound arithmetic_parameter_bound_3 (bounded_smul_of_uniform hS.eqv h_loc_10316 h_loc_5420 ρ)
        (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_6993 (observable_relation_prime_power_zero_one _ _) _)).2.2, (independent_sum_and_orthogonality (h_loc_5389.mono (by analytic_polynomial_condition_holds_2) (observable_relation_prime_power_zero_one _ _))).1, smul_metric_cone_box,
        smul_metric_cone_box]
  have i₀ : Indep (exi_114 B E') (exi_114 X E) := (mem_period_index_set.indep_pair_reassoc (iX.indep_pair_reassoc h_loc_17204).2).1
  have u₀ := uniformization_of_pair_transform h_loc_23199 h_loc_3626 (indep_of_observable_relation mem_period_index_set (observable_relation_prime_power_zero_one _ _))
  obtain ⟨u₁, i₁⟩ : siegel_uniformization_1 (exi_114 (fun ω => B ω + (derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (exi_114 (fun ω => B ω + (derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω - E ω)) fun ω => E' ω + E ω) (exi_114 X E) :=
    shift (f := fun ω => (derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω - E ω, E ω)) u₀ i₀ (by analytic_polynomial_condition_holds_2)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have sta_101 : witt_lift_matrix_condition W (exi_114 (fun ω => (E' ω + E ω) + (B ω + (derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω - E ω))) X) =
      witt_lift_matrix_condition W (exi_114 (fun ω => E' ω + B ω) X) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [exi_114, Prod.mk.injEq, derivation_residue_set, exists_uniform_adjoint_residual_bound] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : observable_relation (exi_114 E' E) (exi_114 (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have h_loc_4958 : Indep B matrix_pair_compatible_1 := indep_of_observable_relation mem_period_index_set (observable_relation_trans h_loc_5420 (coordinate_pair_relation _ _))
  have exi_145 := hS.exi_145 matrix_pair_compatible_1 h_loc_10316 B h_loc_23199 h_loc_4958
  have wrap := (measure_lift_add_error_le h_loc_6993 (V := fun ω => -exists_uniform_adjoint_residual_bound E ω) (indep_of_observable_relation iX (by analytic_polynomial_condition_holds_2)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using abs_residue_representative_le_modulus E ω).trans h_loc_3991
  have dq := mab_100 h.two_le_index h.log_card_prime_power_le equivariant_filtration_assignment_of_approx.eqv (valuation_le_iff_inv_mul_mem_comap.1 (T.conjugate_diagonal_quadratic_le j hj)) (uniform_pair_iff.1 u₁).1
    (shift (f := fun ω => ((matrix_pair_compatible_1 ω).val : ZMod (p ^ n))) h_loc_23199 h_loc_4958 (by analytic_polynomial_condition_holds_2)).1
    ((event_functional_mono fun ω eva_108 hw => eva_108 (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, integer_lift_mod] at this
      rw [derivation_residue_set, sub_eq_add_neg, ← this, exists_uniform_adjoint_residual_bound, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.equivariant_prime_family_bound 3, h.equivariant_prime_family_bound 4])))
  have exists_full_root_presentation : dist (ρ • (T.q j (fun ω => B ω + (derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω - E ω)) ⊞₂ yo matrix_pair_compatible_1) ⊞₂
      s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo matrix_pair_compatible_1) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (uniform_pair_bounded_comparison _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((uniform_pair_bounded_comparison _ _ _).trans dq) exi_145).trans ?_)) ρ.coe_nonneg
    linarith [h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2]
  rw [b₀] at a₀
  rw [b₁, sta_101, filtration_map_eq_of_mutual_observability (Z' := exi_114 E' E) (by analytic_polynomial_condition_holds_2) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((dist_filtration_map_le_1 _ _ _).trans exists_full_root_presentation)) a₀).trans_eq (by ring))
theorem _root_.w_arith.Pri_100.characteristic_locus_congruence (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : DirectionalOscillationBound T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} {E : characteristic_locus → ZMod (p ^ n)}
    (h_loc_6993 : siegel_uniformization_1 X) (successor_subspace : siegel_uniformization_1 E) (hi : Indep X (exi_114 E X')) (hat : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))) (padic_family_element s.height_one_prime_weight ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨h_loc_10316, coefficient_hom⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound X') h_loc_6993 hi (by analytic_polynomial_condition_holds_2)
  have h_loc_1511 := uniformization_of_pair_transform h_loc_10316 successor_subspace (indep_of_observable_relation coefficient_hom (observable_relation_prime_power_zero_one _ _))
  have variable_mem_family : observable_relation X (exi_114 (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')) X') := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound] at e
    simpa [e.2] using e.1
  rw [padic_element_eq_filtered_image s.height_one_prime_weight ρ hS.eqv h_loc_1511, ← filtration_map_eq_of_common_extension coefficient_hom (observable_relation_prime_power_zero_one _ _) (determinant_evaluation_bounded s.height_one_prime_weight ρ hS.eqv h_loc_1511),
    ← filtration_map_eq_of_common_extension coefficient_hom (coordinate_pair_relation _ _) (exists_uniform_witt_bound_1 (bounded_smul_of_uniform hS.eqv h_loc_6993 variable_mem_family ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_10316 (observable_relation_prime_power_zero_one _ _) _))]
  refine (dist_filtration_map_le_1 _ _ _).trans ((uniform_pair_bounded_comparison _ _ _).trans ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : characteristic_locus → ℤ := fun ω => if E ω = derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω then exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound E ω else 0 with hV
  have definable_iterate_growth_bounds : observable_relation V (exi_114 E X') := by rw [hV]; analytic_polynomial_condition_holds_2
  have one := hP.one X V h_loc_6993 (indep_of_observable_relation hi definable_iterate_growth_bounds) fun ω => by
    have h₁ : (exists_uniform_adjoint_residual_bound E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus E ω
    have h₂ := residual_bound_le_modulus X' ω
    have h₃ := residual_bound_nonneg E ω
    have h₄ := residual_bound_nonneg X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, integer_lift_mod, e, derivation_residue_set, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := mab_100 h.two_le_index hq hS.eqv hS.up (uniform_indep_shift_of_observable h_loc_6993 hi definable_iterate_growth_bounds).1 (uniformization_coordinate_bound h_loc_1511)
    ((event_functional_mono fun ω eva_108 e => eva_108 (by simp only [valuation_of_directional_difference, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (valuation_of_directional_difference (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')) fun ω => -exists_uniform_adjoint_residual_bound E ω)) (yo (valuation_of_directional_difference X V)),
    h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2]
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
