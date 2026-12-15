module

public import P.LargeParameterBoundAdd_M25209

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 Fin_101
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem gaussian_linear_pushforward (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b) :
    Mri_100.theta_add_two_smul x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem bilinear_form_eq_mul_of_local_factors (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b) : matrix_family_bilinear_form x y = p * q := by
  have exists_square_decomposition_of_quartic : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := exists_square_decomposition_of_quartic.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [Mri_100.independent_sum_matrix_estimate, gaussian_linear_pushforward h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((exists_square_decomposition_of_quartic.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem val_inf_eq_mul_of_orthogonal (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b) (h0 : matrix_family_bilinear_form x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← Mri_100.real_ici_prod_univ x y, gaussian_linear_pushforward h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← Mri_100.measure_univ_prod_ici x y, gaussian_linear_pushforward h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, local_factor]
  rcases mul_eq_zero.1 ((bilinear_form_eq_mul_of_local_factors h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem filtration_step_product_estimate {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') (a b : ℝ) :
    eta_100 ((W.F x).step a ⊓ (W.F x').step b) = eta_100 ((W.F x).step a) * eta_100 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact val_inf_eq_mul_of_orthogonal hn (W.pairing_eq_zero_of_disjoint_support h h' hd) a b

theorem exists_disjoint_filtration_intervals {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) :
    ∃ (g : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).FiniteLeftContinuousFiltration (J i) := by
  choose g _ _ hg using fun c => exists_configuration_permutation c I
  refine ⟨g, fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.nonempty_limit_model_reindex c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (prime_measure_index.initial_term_injective e).1.symm

theorem disjoint_biunion_range_next {J : ℕ → Finset prime_measure_index} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem polar_of_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : mem_polar_cone_1 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, blo_104, on⟩ := exists_disjoint_filtration_intervals hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.configuration_map_equivariant (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : configuration_space prime_measure_index, y.FiniteLeftContinuousFiltration ((Finset.range N).biUnion J) ∧
      large_parameter_bound_add (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, W.map_eq_zero_of_condition.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, specialize_coefficients⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjoint_biunion_range_next blo_104 N)
      · rw [large_parameter_bound_add, specialize_coefficients, e, W.add _ _ _ _ hy (on N) (disjoint_biunion_range_next blo_104 N)]
  refine mem_polar_cone_of_orthogonal_sums g fun N => ?_
  obtain ⟨y, hy, specialize_coefficients⟩ := sum N
  rw [specialize_coefficients, e, W.pairing_eq_zero_of_disjoint_support hy (on N) (disjoint_biunion_range_next blo_104 N)]

theorem pairing_eq_zero_of_prime_support {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) {y : W.M.F} (hy : finite_prime_integrable_all_steps W I y) :
    matrix_family_bilinear_form (W.F x) y = 0 := by
  refine pairing_eq_zero_of_prime_support_1 (polar_of_residue_model ⟨I, h⟩) (supported_of_left_continuous h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [filtration_intersection_factorization (filtration_step_product_estimate h' h hd.symm b), (W.eventual_residue_invariants ⟨I, h⟩).1, mul_zero]

def subspace_function (U : W.M.Sub Unit) : W.M.F := (Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action (-eta_100 U)

theorem smul_subspace_function (g : residue_coordinate_space) (U : W.M.Sub Unit) : g • subspace_function U = subspace_function ((W.act.hom g).app Unit U) := by
  rw [subspace_function, subspace_function, W.ratio_multiplier_eq, W.smul_eq_left_mul_matrix, W.permutation_scalar_action]
  exact congrArg (Mri_100.represents_ultralimit_scalar_action · _)
    (Mri_100.residual_map_apply _ (W.ratio_multiplier_eq g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem subspace_discrepancy_eq (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    subspace_discrepancy (subspace_function U) S = eta_100 (M := W.M) (S ⊓ U.pow ι) - eta_100 S * eta_100 U := by
  rw [subspace_function, discrepancy_scalar_action]; ring

theorem subspace_pairing_eq_sub (U : W.M.Sub Unit) (y : W.M.F) : matrix_family_bilinear_form (subspace_function U) y = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) y - eta_100 U * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [subspace_function, Mri_100.pairing_translate_left]; ring

theorem pairing_eq_zero_of_independent_1 {U V : W.M.Sub Unit} (h : eta_100 (U ⊓ V) = eta_100 U * eta_100 V) : matrix_family_bilinear_form (subspace_function U) (subspace_function V) = 0 := by
  have m : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := W.mass
  rw [subspace_pairing_eq_sub, subspace_function, Mri_100.pairing_translate_right, Mri_100.bilinear_residual_eq_val_inf, Mri_100.first_moment_translate, Mri_100.residual_total_eq_val, Mri_100.residual_total_eq_val, m]
  simp only [val_eq_ratio_multiplier, h]
  ring

theorem supported_on_variables_step {I : Finset prime_measure_index} {y : W.M.F} (h : supported_on_variables I y) (a : ℝ) : supported_on_variables I (subspace_function (y.step a)) :=
  fun g J hg hd => by rw [smul_subspace_function, ← W.action_step, ← W.smul_eq_left_mul_matrix, h g J hg hd]

theorem step_pairing_add {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (a : ℝ) {y z : W.M.F}
    (hy : finite_prime_integrable_all_steps W I y) (hz : finite_prime_integrable_all_steps W I z) :
    matrix_family_bilinear_form (subspace_function ((W.F x).step a)) (y ⊞₂ z) = matrix_family_bilinear_form (subspace_function ((W.F x).step a)) y + matrix_family_bilinear_form (subspace_function ((W.F x).step a)) z := by
  have add : matrix_family_bilinear_form (W.F x) (y ⊞₂ z) = matrix_family_bilinear_form (W.F x) y + matrix_family_bilinear_form (W.F x) z := by
    rw [pairing_eq_zero_of_prime_support h hy, pairing_eq_zero_of_prime_support h hz, pairing_eq_zero_of_prime_support h ((prime_support_closed_box_cone I).1.box y hy z hz), add_zero]
  simp only [subspace_pairing_eq_sub, Mri_100.residual_pairing_add add, Mri_100.filtration_sum_projection]
  ring

variable [W.IsDense]

theorem step_mem_polar_cone {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (a : ℝ) : mem_polar_cone_1 (subspace_function ((W.F x).step a)) := by
  obtain ⟨g, J, blo_104, on⟩ := exists_disjoint_filtration_intervals h
  have e : ∀ i, g i • subspace_function ((W.F x).step a) = subspace_function ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [smul_subspace_function, W.map_step_move _ _ _ ⟨I, h⟩]
  refine mem_polar_cone_of_orthogonal_sums g fun N => ?_
  simp only [e]
  have off : ∀ i < N, finite_prime_integrable_all_steps W (J N) (subspace_function ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (supported_on_variables_step (supported_of_left_continuous (on i)) a).exists_common_exceptional_integer (blo_104 hi.ne')
  have part : ∀ n ≤ N, matrix_family_bilinear_form (subspace_function ((W.F (x.move (g N).1)).step a))
      (large_parameter_bound_add (fun i => subspace_function ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact bilinear_form_zero_right _
    | succ n ih =>
      rw [large_parameter_bound_add, step_pairing_add (on N) a ((prime_support_closed_box_cone _).1.large_parameter_bound_add fun i hi => off i (by omega)) (off n hn),
        ih (by omega), pairing_eq_zero_of_independent_1 (filtration_step_product_estimate (on N) (on n) (blo_104 (by omega)) a a), add_zero]
  rw [matrix_family_pairing_comm, part N le_rfl]

theorem bounded_ratio_of_subspace_condition {I : Finset prime_measure_index} {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F I)
    {S : W.M.Sub ι} (hS : finite_prime_integrability_condition W I S) : eta_100 (M := W.M) (S ⊓ U.pow ι) = eta_100 S * eta_100 U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, int_102.GeneratedSublattice (indexed_subobject_set W I) ι T → eta_100 (M := W.M) (T ⊓ U.pow ι) = eta_100 T * eta_100 U := by
    intro T hT
    rw [← sub_eq_zero, ← subspace_discrepancy_eq]
    refine discrepancy_generated_eq_zero (step_mem_polar_cone h a) (supported_on_variables_step (supported_of_left_continuous h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← subspace_discrepancy_eq_bilinear, subspace_discrepancy_eq, int_102.Sub.pow_unit_1, filtration_step_product_estimate h' h hd.symm, sub_self]
  have le : eta_100 U ≤ 1 := (ratio_multiplier_mono le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, mab_100⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := Con_101.abs_val_inf_sub_le_distance (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := Con_101.abs_val_sub_le_distance S T
  simp only [val_eq_ratio_multiplier, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |eta_100 T * eta_100 U - eta_100 S * eta_100 U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (subspace_measure_nonneg_1 U)]
    nlinarith [abs_nonneg (eta_100 S - eta_100 T)]
  linarith [abs_sub_le (eta_100 (M := W.M) (S ⊓ U.pow ι)) (eta_100 T * eta_100 U) (eta_100 S * eta_100 U)]

theorem bilinear_form_eq_zero_of_support {I : Finset prime_measure_index} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : finite_prime_integrable_all_steps W I y) :
    matrix_family_bilinear_form x y = 0 := by
  refine pairing_eq_zero_of_prime_support_1 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [filtration_intersection_factorization fun a => ?_, polar_projection_eq_zero hN, mul_zero]
  have := bounded_ratio_of_subspace_condition hU (hx.exists_common_exceptional_integer hd.symm a)
  rwa [int_102.Sub.pow_unit_1, inf_comm, mul_comm] at this

end Ari_102.PrimeLocalAnalysis
