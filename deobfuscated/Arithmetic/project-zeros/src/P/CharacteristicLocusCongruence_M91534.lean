module

public import P.EvalDetMulDet_M65529

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : Tow_100 W n lam η} {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : observable_family_close δ₁ yh fun E => lam.toNNReal • witt_lift_matrix_condition W E)
    (eve_101 : ∀ E E', siegel_uniformization_1 (exi_114 E E') →
      dist (c • T.G j E' ⊞₂ yh (homogeneous_gluing_base_change E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → siegel_uniformization_1 E' →
      isi_100 (lam.toNNReal • witt_lift_matrix_condition W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (yh E)) ≤ ν) :
    observable_family_close (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨successor_subspace, h_loc_3626, h_loc_13662⟩ := uniform_pair_iff.1 hu
  obtain ⟨E'', h_loc_14148, i''⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) hu.1
  have i₁ := indep_pair_rotate i'' h_loc_13662
  have h_loc_7708 := indep_of_observable_relation i'' (observable_relation_prime_power_zero_one _ _)
  obtain ⟨h_loc_24651, iL⟩ : siegel_uniformization_1 (homogeneous_gluing_base_change E' E'' p) ∧ Indep (homogeneous_gluing_base_change E' E'' p) (exi_114 E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) h_loc_3626 i₁ (by analytic_polynomial_condition_holds_2)
  have h_loc_16731 := indep_of_observable_relation iL (observable_relation_prime_power_zero_one _ _)
  have i₂ := indep_pair_rotate i₁ h_loc_7708
  have i₃ := indep_pair_rotate iL h_loc_7708
  obtain ⟨eval_det_mul_det_mem, iA⟩ := shift successor_subspace i₂ (observable_relation_prime_power_zero_one E' E'')
  obtain ⟨h_loc_23199, mem_period_index_set⟩ := shift successor_subspace i₃ (observable_relation_prime_power_zero_one (homogeneous_gluing_base_change E' E'' p) E'')
  have h_loc_4183 : observable_relation (exi_114 (homogeneous_gluing_base_change E' E'' p) E'') (exi_114 E' E'') := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    simp [homogeneous_gluing_base_change, e.1, e.2]
  have h_loc_20611 := indep_of_observable_relation iA h_loc_4183
  have valuation_algebra_map := indep_pair_rotate (indep_pair_rotate h_loc_20611 h_loc_16731) (indep_of_observable_relation h_loc_20611 (observable_relation_prime_power_zero_one _ _))
  have degree_weight_3 := indep_pair_rotate (indep_pair_rotate mem_period_index_set h_loc_16731) (indep_of_observable_relation mem_period_index_set (observable_relation_prime_power_zero_one _ _))
  have bilinear_mem_shifted_stage := indep_of_observable_relation (indep_pair_rotate mem_period_index_set h_loc_16731) (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have affine_product_remainder_le := indep_of_observable_relation (indep_pair_rotate i₃ h_loc_16731) (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have h_loc_20774 := (mem_polar_cone_of_local (W := W) h_loc_24651.1).smul lam.toNNReal
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have h_le_391 := (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_14148).smul c
  have maximal_valuation_difference : ∀ A, siegel_uniformization_1 A → Indep (homogeneous_gluing_base_change E' E'' p) (exi_114 E'' A) →
      lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A eval_det_mul_det_mem hi =>
    (indep_dist_and_assoc hi h_loc_20774 (bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_24651.1) _) (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_14148 (observable_relation_prime_power_zero_one _ _) c)
      ((hy.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem).mono (coordinate_pair_relation _ _))).2
  have has_prescribed_valuation_weights_1 : ∀ A, siegel_uniformization_1 A → Indep E'' (exi_114 (homogeneous_gluing_base_change E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p)) =
        (lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A eval_det_mul_det_mem hi => by
    rw [binary_sum_comm (yh A), (indep_dist_and_assoc hi h_le_391 (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_14148 (random_variable_relation_refl _) c)
      (bounded_and_zero_smul ((bounded_parameter_set_of_loc h_loc_24651.1).mono (observable_relation_prime_power_zero_one _ _)) _) ((hy.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem).mono (coordinate_pair_relation _ _))).2,
      binary_sum_comm (c • T.G j E'')]
  have line := T.uniform_scale_estimate_1 j hj c hc E' E'' (uniformization_of_pair_transform h_loc_3626 h_loc_14148 (indep_of_observable_relation i₁ (observable_relation_prime_power_zero_one _ _)))
  have fx := exists_uniform_witt_bound_1 (bounded_and_zero_smul ((bounded_parameter_set_of_loc h_loc_24651.1).mono (observable_relation_trans (observable_relation_prime_power_zero_one _ _) h_loc_4183)) lam.toNNReal)
      (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_14148 (coordinate_pair_relation _ _) c)
  have mem_succ_of_bounded_iteration := (indep_sum_polar_properties h_loc_16731 h_loc_20774 (bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_24651.1) _)
    (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_14148 (random_variable_relation_refl _) c)).2 h_le_391
  have exists_extension_matrix_data : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map E' (lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.filtration_assignment_equivariant j hj).preserved_under_nonneg_shift _ h_loc_3626).smul _
  have proj : ∀ A, siegel_uniformization_1 A → Indep (exi_114 E' E'') A →
      dist (filtration_level_condition_bounded_filtration_map (exi_114 E' A) ((lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A eval_det_mul_det_mem hi => by
    have := independent_bounded_parameters (D := D) (ν := ν) hi (observable_relation_prime_power_zero_one E' E'') (random_variable_relation_refl A) fx
      (hy.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) mem_succ_of_bounded_iteration exists_extension_matrix_data
      (hD _ _ h_loc_24651 h_loc_14148) (by rw [bounded_map_eq (hy.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem)]; exact hν A eval_det_mul_det_mem)
    rwa [line, bounded_map_eq (hy.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem)] at this
  have part : observable_relation (exi_114 E' E) (exi_114 E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ eval_det_mul_det_mem iA.symm
  rw [filtration_map_eq_of_mutual_observability (by analytic_polynomial_condition_holds_2) part] at d₁
  have d₂ := proj E successor_subspace i₂.symm
  have hδ₂ := dist_nonneg.trans (eve_101 E E'' (uniformization_of_pair_transform successor_subspace h_loc_14148 h_loc_7708.symm))
  rw [binary_sum_comm (yh _), binary_sum_comm (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((dist_filtration_map_le_1 (exi_114 E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have h_loc_9835 : homogeneous_gluing_base_change (fun ω => E ω + E' ω) E'' p = fun ω => E ω + homogeneous_gluing_base_change E' E'' p ω :=
    funext fun ω => by simp only [homogeneous_gluing_base_change]; ring
  have is_term_of_coordinate_selection := eve_101 _ _ (uniformization_of_pair_transform eval_det_mul_det_mem h_loc_14148 (indep_of_observable_relation iA (coordinate_pair_relation _ _)))
  rw [h_loc_9835] at is_term_of_coordinate_selection
  have lie_pushforward := up E (homogeneous_gluing_base_change E' E'' p) (uniformization_of_pair_transform successor_subspace h_loc_24651 (indep_of_observable_relation i₃ (observable_relation_prime_power_zero_one _ _)))
  rw [← maximal_valuation_difference _ eval_det_mul_det_mem valuation_algebra_map, ← has_prescribed_valuation_weights_1 E successor_subspace affine_product_remainder_le]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((dist_add_right_le _ _ _).trans ((dist_comm _ _).trans_le is_term_of_coordinate_selection))
    (show _ ≤ δ₁ by rw [maximal_valuation_difference _ h_loc_23199 degree_weight_3, ← has_prescribed_valuation_weights_1 _ h_loc_23199 bilinear_mem_shifted_stage]; exact (dist_add_right_le _ _ _).trans lie_pushforward)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : FiniteScaleParameters s n C₀ p) {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (characteristic_locus → ZMod q) → W.M.F} (hS : HomogeneousMonomialCircuit T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → siegel_uniformization_1 E' → isi_100 (ρ • T.q j E ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W E') ≤ D)
    (hν : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (padic_family_element s.height_one_prime_weight ρ yo E)) ≤ ν) :
    observable_family_close (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.height_one_prime_weight • T.G (j + 1) E) (padic_family_element s.height_one_prime_weight ρ yo) := by
  intro A B hu
  simp only [Sc.height_one_prime_weight] at hD hν ⊢
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 hu
  obtain ⟨W', h_loc_10316, coefficient_hom⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  obtain ⟨C₀, theta_coefficient_1, iC⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) (h_loc_10316.1.exi_114 hu.1)
  have h_loc_6728 : Indep W' B := indep_of_observable_relation coefficient_hom (coordinate_pair_relation _ _)
  have h_loc_6993 := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound B) h_loc_10316 h_loc_6728 (by analytic_polynomial_condition_holds_2)
  have h_loc_8617 := uniformization_of_pair_transform h_loc_6993.1 h_loc_23199 h_loc_6993.2
  have h_loc_20611 := indep_pair_rotate (indep_of_observable_relation coefficient_hom (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))) h_loc_19567.symm
  obtain ⟨uS, coefficient_ring_hom_1⟩ := shift eval_det_mul_det_mem h_loc_20611 (coordinate_pair_relation W' B)
  obtain ⟨h_arg_5682, h_arg_3753⟩ := shift (f := fun ω => ((valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B) ω).val - B ω : ZMod (p ^ n))) theta_coefficient_1 iC
    fun ω ω' e => by simp only [exi_114, Prod.mk.injEq] at e; simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e.1, e.2.2]
  obtain ⟨signed_trivariate_family, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) theta_coefficient_1
    (indep_of_observable_relation iC (observable_relation_prime_power_zero_one _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : characteristic_locus → ZMod (p ^ n)}, Indep C' (exi_114 A' (exi_114 W' B)) → Indep A' (exi_114 W' B) →
      Indep (exi_114 A' C') (exi_114 W' B) := fun h h' =>
    indep_of_observable_left (h.indep_pair_reassoc h').1 (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have b₀ := base (indep_of_observable_relation iC (by analytic_polynomial_condition_holds_2)) h_loc_20611
  have b₁ := base (indep_of_observable_relation h_arg_3753 (by analytic_polynomial_condition_holds_2)) coefficient_ring_hom_1
  have exi_136 := T.scaled_mem_polar_cone j hj ρ hρ
  have matrix_intertwines_complexification := T.transfer_eq j hj
  have side : ∀ A' C', siegel_uniformization_1 A' → siegel_uniformization_1 C' → Indep A' C' → Indep (exi_114 A' C') (exi_114 W' B) →
      dist (bounded_multiplier_of_cell_bounds W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ padic_family_element s.lam.toNNReal ρ yo B)
        (filtration_level_condition_bounded_filtration_map (exi_114 A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • witt_lift_matrix_condition W fun ω => A' ω + C' ω) ⊞₂
          eva_110 s.lam.toNNReal ρ yo (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B)) B)) ≤
          √(2 * D * ν) := fun A' C' h_loc_8035 h_arg_8754 h_loc_22761 b => by
    obtain ⟨h_arg_4455, h_arg_5038⟩ := shift h_loc_8035 h_loc_22761 (random_variable_relation_refl C')
    have minpoly_eq_of_monic_irreducible := equivariant_transport_eq (frame_smul_equiv matrix_intertwines_complexification.eqv ρ) s.lam.toNNReal (uniformization_of_pair_transform h_loc_8035 h_arg_8754 h_loc_22761)
    have := independent_bounded_parameters (D := D) (ν := ν) (indep_of_observable_relation b (by analytic_polynomial_condition_holds_2))
      (observable_relation_prime_power_zero_one A' C') (coordinate_pair_relation _ B)
      (exists_uniform_witt_bound_1 (bounded_smul_of_uniform matrix_intertwines_complexification.eqv h_arg_8754 (coordinate_pair_relation _ _) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_arg_4455 (by analytic_polynomial_condition_holds_2) _))
      (determinant_evaluation_bounded _ ρ hS.eqv h_loc_8617) ((indep_sum_polar_properties h_arg_5038.symm ((matrix_intertwines_complexification.preserved_under_nonneg_shift _ h_arg_8754).smul ρ)
        (bounded_smul_of_uniform matrix_intertwines_complexification.eqv h_arg_8754 (random_variable_relation_refl _) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_arg_4455 (random_variable_relation_refl _) _)).2
          ((mem_polar_cone_of_local h_arg_4455.1).smul _))
      (by have := (exi_136 A' h_loc_8035).1; rwa [minpoly_eq_of_monic_irreducible] at this) (hD _ _ h_arg_8754 h_arg_4455)
      (by have := hν B h_loc_23199; rwa [padic_element_eq_filtered_image _ ρ hS.eqv h_loc_8617] at this)
    rw [dist_comm, minpoly_eq_of_monic_irreducible, padic_element_eq_filtered_image _ ρ hS.eqv h_loc_8617]
    exact this
  have d₀ := side A C₀ eval_det_mul_det_mem theta_coefficient_1 (indep_of_observable_relation iC (by analytic_polynomial_condition_holds_2)).symm b₀
  have d₁ := side _ _ uS h_arg_5682 (indep_of_observable_relation h_arg_3753 (by analytic_polynomial_condition_holds_2)).symm b₁
  rw [filtration_map_eq_of_mutual_observability (Z := exi_114 (fun ω => A ω + B ω) B) (Z' := exi_114 A B) (by analytic_polynomial_condition_holds_2) (fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have filtration_estimate_of_indep : ∀ A' C', siegel_uniformization_1 A' → siegel_uniformization_1 C' → Indep A' C' →
      Indep (exi_114 A' C') (exi_114 W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • witt_lift_matrix_condition W fun ω => A' ω + C' ω) ⊞₂
          eva_110 s.lam.toNNReal ρ yo (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • witt_lift_matrix_condition W (exi_114 (fun ω => A' ω + C' ω) (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B))) :=
      fun A' C' h_loc_8035 h_arg_8754 h_loc_22761 b => by
    obtain ⟨h_arg_4455, h_arg_5038⟩ := shift h_loc_8035 h_loc_22761 (random_variable_relation_refl C')
    have i := indep_of_observable_relation (indep_of_observable_left b
      (by analytic_polynomial_condition_holds_2 : observable_relation (exi_114 C' fun ω => A' ω + C' ω) (exi_114 A' C')))
      (by analytic_polynomial_condition_holds_2 : observable_relation (exi_114 W' (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B))) (exi_114 W' B))
    have hW : valuation_of_directional_difference (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B)) (fun ω => -exists_uniform_adjoint_residual_bound B ω) = W' :=
      funext fun ω => by simp only [valuation_of_directional_difference]; push_cast; ring
    rw [eva_110, hW, ← (polar_cone_of_indep i ((matrix_intertwines_complexification.preserved_under_nonneg_shift _ h_arg_8754).smul ρ) ((mem_polar_cone_of_local h_arg_4455.1).smul _)
      ((indep_sum_polar_properties h_arg_5038.symm ((matrix_intertwines_complexification.preserved_under_nonneg_shift _ h_arg_8754).smul ρ) (bounded_smul_of_uniform matrix_intertwines_complexification.eqv h_arg_8754 (random_variable_relation_refl _) ρ)
        (bounded_smul_of_uniform valuation_assignment_equivariant h_arg_4455 (random_variable_relation_refl _) _)).2 ((mem_polar_cone_of_local h_arg_4455.1).smul _))
      (bounded_smul_of_uniform matrix_intertwines_complexification.eqv h_arg_8754 (observable_relation_prime_power_zero_one _ _) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_arg_4455 (coordinate_pair_relation _ _) _)
      (bounded_smul_of_uniform hS.eqv h_loc_10316 (observable_relation_prime_power_zero_one _ _) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_6993.1 (coordinate_pair_relation _ _) _)).2.2,
      ← smul_metric_cone_box, ← smul_metric_cone_box,
      ← (independent_sum_and_orthogonality (indep_of_observable_relation (indep_of_observable_left i (coordinate_pair_relation _ _)) (coordinate_pair_relation _ _))).1]
  have hF : witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω + (C₀ ω + ((valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B) ω).val - B ω : ZMod (p ^ n))))
      (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B))) =
      witt_lift_matrix_condition W (exi_114 (fun ω => A ω + C₀ ω) (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B))) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [exi_114, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (dist_filtration_map_le_1 (exi_114 A B) _ _).trans_eq (congrArg₂ dist
    (filtration_estimate_of_indep _ _ uS h_arg_5682 (indep_of_observable_relation h_arg_3753 (by analytic_polynomial_condition_holds_2)).symm b₁)
    (filtration_estimate_of_indep A C₀ eval_det_mul_det_mem theta_coefficient_1 (indep_of_observable_relation iC (by analytic_polynomial_condition_holds_2)).symm b₀))
  rw [hF] at core
  have galois_valuation_estimate := mab_100 (by linarith [h.scale_power_mul_succ_le]) h.log_card_prime_power_le matrix_intertwines_complexification.eqv (valuation_le_iff_inv_mul_mem_comap.1 (T.conjugate_diagonal_quadratic_le j hj)) h_arg_5682 signed_trivariate_family
    ((event_functional_mono (B := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference W' (exists_uniform_adjoint_residual_bound B)) ω ≠ exists_uniform_adjoint_residual_bound W' ω + exists_uniform_adjoint_residual_bound B ω) fun ω eva_108 heq => eva_108 (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((measure_lift_add_error_le (V := exists_uniform_adjoint_residual_bound B) h_loc_10316 (indep_of_observable_relation h_loc_6728 (by analytic_polynomial_condition_holds_2)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast abs_residue_representative_le_modulus B ω).trans (h_loc_3991.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.scale_power_mul_succ_le]))
          (inv_le_one_of_one_le₀ (by linarith [h.scale_power_mul_succ_le])) (by norm_num)))))
  have kw := h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2
  have degree_factor : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((uniform_pair_bounded_comparison _ _ (yo W')).trans galois_valuation_estimate)
    (hS.exi_145 W' h_loc_10316 C₀ theta_coefficient_1 (indep_of_observable_relation iC (observable_relation_prime_power_zero_one _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (exi_136 _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (exi_136 A eval_det_mul_det_mem).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((uniform_pair_bounded_comparison _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((uniform_pair_bounded_comparison _ _ _).trans
      ((MetricCone.dist_smul_smul _ _ _).trans_le (mul_le_mul_of_nonneg_left degree_factor ρ.coe_nonneg))))) d₀)))
        ((uniform_pair_bounded_comparison _ _ _).trans g₀)).trans_eq (by ring))

theorem characteristic_locus_congruence (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : DirectionalOscillationBound T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} {E : characteristic_locus → ZMod (p ^ n)}
    (h_loc_6993 : siegel_uniformization_1 X) (successor_subspace : siegel_uniformization_1 E) (hi : Indep X (exi_114 E X'))
    (hat : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))) (padic_family_element s.height_one_prime_weight ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨h_loc_7414, iY⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound X') h_loc_6993 hi (by analytic_polynomial_condition_holds_2)
  have h_loc_11849 := uniformization_of_pair_transform h_loc_7414 successor_subspace (indep_of_observable_relation iY (observable_relation_prime_power_zero_one _ _))
  rw [padic_element_eq_filtered_image s.height_one_prime_weight ρ hS.eqv h_loc_11849, ← filtration_map_eq_of_common_extension iY (observable_relation_prime_power_zero_one E X') (determinant_evaluation_bounded s.height_one_prime_weight ρ hS.eqv h_loc_11849), eva_110,
    ← filtration_map_eq_of_common_extension hi (coordinate_pair_relation E X') (exists_uniform_witt_bound_1 (bounded_smul_of_uniform hS.eqv h_loc_6993 (observable_relation_prime_power_zero_one _ _) ρ)
      (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_7414 (by analytic_polynomial_condition_holds_2) s.height_one_prime_weight))]
  refine (dist_filtration_map_le_1 _ _ _).trans ((uniform_pair_bounded_comparison _ _ _).trans ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show valuation_of_directional_difference (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')) (fun ω => -exists_uniform_adjoint_residual_bound E ω) =
    valuation_of_directional_difference X (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound E ω) from funext fun ω => by simp only [valuation_of_directional_difference]; push_cast; ring]
  have eve_101 := hP.one X (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) ω) h_loc_6993
    (indep_of_observable_relation hi (by analytic_polynomial_condition_holds_2)) fun ω => by
    have h₁ : (exists_uniform_adjoint_residual_bound (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, integer_lift_mod]
      simp [derivation_residue_set]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [residual_bound_le_modulus X' ω, residual_bound_nonneg (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) ω, residual_bound_nonneg X' ω]
  have galois_valuation_estimate := mab_100 (by linarith [h.scale_power_mul_succ_le]) hq hS.eqv hS.up
    (uniform_indep_shift_of_observable (V := (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) ω)) h_loc_6993 hi (by analytic_polynomial_condition_holds_2)).1
    (uniform_indep_shift_of_observable (V := (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound E ω)) h_loc_6993 hi (by analytic_polynomial_condition_holds_2)).1
    ((event_functional_mono fun ω eva_108 heq => eva_108 (by simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, heq])).trans hat)
  have kw := h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2
  have := dist_triangle (yo X) (yo (valuation_of_directional_difference X (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) ω)))
    (yo (valuation_of_directional_difference X (fun ω => exists_uniform_adjoint_residual_bound X' ω - exists_uniform_adjoint_residual_bound E ω)))
  rw [dist_comm] at eve_101
  linarith

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
