module

public import P.FiniteScaleParameters_M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : FiniteScaleParameters s n C₀ p) {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F}
  (hS : HomogeneousMonomialCircuit T j δ yo) (hP : EquivariantAnalyticProjection T s j δ q' yo)
  (lie_representation_subquotient : ∀ Y : characteristic_locus → ZMod q', siegel_uniformization_1 Y →
    ∃ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem box_add_assoc_of_bounded {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [binary_sum_comm y x, ← (indep_dist_and_assoc hi hN hx hy hy').2, independent_parameter_bound hi hN hx hy hy']

include h hq hS hP lie_representation_subquotient
theorem exists_modular_coordinates {Δ : Type} {X₁ : characteristic_locus → ZMod q} {A : characteristic_locus → Δ} {Z : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X₁)
    (hi : Indep X₁ A) (int_109 : observable_relation Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (parabolic_lie_automorphism_iff_real : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod (p ^ n)), siegel_uniformization_1 X ∧ siegel_uniformization_1 E ∧ Indep X (exi_114 E A) ∧
      Indep E (exi_114 X₁ A) ∧
      dist (yo (valuation_of_directional_difference X₁ fun ω => p * Z ω) ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j (valuation_of_directional_difference E Z))
        (yo X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j (valuation_of_directional_difference E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E) (yo X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, det_102⟩, ⟨-, determinant_product_equations_of_pos⟩, ⟨-, mul_vec_eq_zero_of_det_ne_zero⟩⟩ := And.intro (h.equivariant_prime_family_bound 4) (And.intro (h.equivariant_prime_family_bound 3) (h.equivariant_prime_family_bound 2))
  obtain ⟨Y, h_loc_7414, iY⟩ := exists_independent_subset_rank_bound (ZMod q') (hi.1.exi_114 hi.2.1)
  obtain ⟨E₀, h_arg_7045, h_loc_16118⟩ := lie_representation_subquotient Y h_loc_7414
  obtain ⟨E, successor_subspace, h_arg_608, hE⟩ := exists_independent_uniform_coupling iY (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound Y)) (by analytic_polynomial_condition_holds_2) h_arg_7045
  have h_loc_11434 : Indep Y A := indep_of_observable_left (indep_of_observable_relation h_arg_608 (coordinate_pair_relation X₁ A)) (coordinate_pair_relation E Y)
  have h_loc_40 : Indep E (exi_114 X₁ A) := indep_of_observable_left h_arg_608 (observable_relation_prime_power_zero_one E Y)
  have valuation_cutoff_1 : observable_relation (valuation_of_directional_difference Y Z) (exi_114 (exi_114 E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [valuation_of_directional_difference, e1, int_109 ω ω' (congrArg Prod.snd e)]
  set X := valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound Y ω) with hX'
  obtain ⟨h_loc_6993, iX⟩ := uniform_indep_shift_of_observable (V := fun ω => -(p * exists_uniform_adjoint_residual_bound Y ω)) hX
    (indep_pair_rotate (indep_of_observable_relation h_arg_608 (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))) hi.symm) (by analytic_polynomial_condition_holds_2)
  have wrap := measure_lift_add_error_le h_loc_7414 (indep_of_observable_relation h_loc_11434 int_109) hm
  have h_loc_18718 : prime_power_residue_family_condition s (valuation_of_directional_difference E Z) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z)) := by
    refine ⟨(uniform_indep_shift_of_observable successor_subspace (indep_of_observable_relation h_loc_40 (coordinate_pair_relation X₁ A)) int_109).1,
      (measure_le_add_of_cover (hE.trans h_loc_16118) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show valuation_of_directional_difference E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z)) ω = ((exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [derivation_residue_set]
  have u1 := (uniform_indep_shift_of_observable (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [int_109 ω ω' e]).1
  have mem_subfield_of_algebraic_sequence := (uniform_indep_shift_of_observable (V := fun ω => p * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z) ω) h_loc_6993 (indep_of_observable_relation iX valuation_cutoff_1)
    fun ω ω' e => by simp only [exists_uniform_adjoint_residual_bound, e]).1
  have galois_valuation_estimate := mab_100 h.two_le_index hq hS.eqv hS.up u1 mem_subfield_of_algebraic_sequence <| (event_functional_mono fun ω eva_108 hC => eva_108 (by
    simp only [valuation_of_directional_difference]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, h_loc_6993, successor_subspace, indep_of_observable_relation iX (observable_relation_pair_1 (observable_relation_trans (observable_relation_prime_power_zero_one E Y) (observable_relation_prime_power_zero_one _ A))
    (coordinate_pair_relation _ A)), h_loc_40, ((dist_triangle _ _ _).trans
    (add_le_add ((uniform_pair_bounded_comparison _ _ _).trans galois_valuation_estimate)
    (hP X _ _ (uniformization_of_pair_transform h_loc_6993 (uniform_indep_shift_of_observable h_loc_7414 h_loc_11434 int_109).1 (indep_of_observable_relation iX valuation_cutoff_1)) h_loc_18718))).trans ?_, ?_⟩
  · linarith [h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2]
  · have k := hP X Y E (uniformization_of_pair_transform h_loc_6993 h_loc_7414 (indep_of_observable_relation iX (observable_relation_trans (coordinate_pair_relation E Y)
      (observable_relation_prime_power_zero_one _ A)))) ⟨successor_subspace, (hE.trans h_loc_16118).trans (by linarith)⟩
    rwa [show (valuation_of_directional_difference X fun ω => p * exists_uniform_adjoint_residual_bound Y ω) = X₁ by
      funext ω; simp only [hX', valuation_of_directional_difference]; push_cast; ring] at k

include hj
theorem directional_difference_distance_bound {m : ℝ} (parabolic_lie_automorphism_iff_real : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ}
    (hX : siegel_uniformization_1 X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (valuation_of_directional_difference X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, h_loc_6993, successor_subspace, -, h_loc_17204, h1, h2⟩ := exists_modular_coordinates h hq hS hP lie_representation_subquotient (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) parabolic_lie_automorphism_iff_real
  have h_loc_3626 := (uniform_indep_shift_of_observable (V := fun ω => V ω / p) successor_subspace (indep_of_observable_relation h_loc_17204 (coordinate_pair_relation X₁ V))
    fun ω ω' e => by simp only [e]).1
  have h_loc_16674 : T.G j (valuation_of_directional_difference E fun ω => V ω / p) = T.G j E := T.congr_mod_prime_pow j hj.le _ _ h_loc_3626 successor_subspace fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show valuation_of_directional_difference E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [valuation_of_directional_difference], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (valuation_of_directional_difference X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), h_loc_16674] at h1
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  rw [← (indep_dist_and_assoc h_loc_17204 ((equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E successor_subspace).smul _) (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv successor_subspace (random_variable_relation_refl _) _)
    ((hS.eqv.exists_base_coordinates_of_galois_stable_line (uniform_indep_shift_of_observable hX hi (random_variable_relation_refl V)).1).mono (by analytic_polynomial_condition_holds_2))
    ((hS.eqv.exists_base_coordinates_of_galois_stable_line hX).mono (observable_relation_prime_power_zero_one _ _))).1, binary_sum_comm _ (yo (valuation_of_directional_difference X₁ V)), binary_sum_comm _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem twisted_conjugacy_weight_pairing (parabolic_lie_automorphism_iff_real : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : characteristic_locus → ZMod q}
    {E' : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 X₁ E')) :
    dist (yo (valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E')
      (yo X₁ ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨h_arg_8757, h_loc_3626, h_loc_10061⟩ := uniform_pair_iff.1 hu
  obtain ⟨X, E, h_loc_6993, successor_subspace, iX, h_loc_17204, h1, h2⟩ := exists_modular_coordinates h hq hS hP lie_representation_subquotient (Z := fun ω => -exists_uniform_adjoint_residual_bound E' ω) h_arg_8757
    h_loc_10061 (by analytic_polynomial_condition_holds_2) (fun ω => by simpa using abs_residue_representative_le_modulus E' ω) parabolic_lie_automorphism_iff_real
  simp only [mul_neg] at h1
  set D := valuation_of_directional_difference E fun ω => -exists_uniform_adjoint_residual_bound E' ω with hD
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have finite_configuration_data := uniform_indep_shift_of_observable (V := fun ω => -exists_uniform_adjoint_residual_bound E' ω) successor_subspace h_loc_17204 (by analytic_polynomial_condition_holds_2)
  have h_loc_11493 : Indep D (exi_114 X E') :=
    indep_pair_rotate (indep_of_observable_relation iX (by rw [hD]; analytic_polynomial_condition_holds_2)) (indep_of_observable_relation finite_configuration_data.2 (coordinate_pair_relation _ _)).symm
  have h_loc_2436 : Indep E (exi_114 X E') :=
    indep_pair_rotate (indep_of_observable_relation iX (by analytic_polynomial_condition_holds_2)) (indep_of_observable_relation h_loc_17204 (coordinate_pair_relation X₁ E')).symm
  have prime_power_coordinate_2 := (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E successor_subspace).smul (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)
  have degree_expression_le_exp := (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift D finite_configuration_data.1).smul (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)
  have even_coordinate_form := bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv successor_subspace (random_variable_relation_refl _) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)
  have specialize_bivariate_coeffs_2 := bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv finite_configuration_data.1 (random_variable_relation_refl _) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)
  have f1 := (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_3626 (random_variable_relation_refl _) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)).mono (coordinate_pair_relation X₁ E')
  have f2 := (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_3626 (random_variable_relation_refl _) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)).mono (coordinate_pair_relation X E')
  have fa := (hS.eqv.exists_base_coordinates_of_galois_stable_line (uniform_indep_shift_of_observable (V := fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) h_arg_8757 h_loc_10061 (by analytic_polynomial_condition_holds_2)).1).mono
    (by analytic_polynomial_condition_holds_2 : observable_relation (valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) (exi_114 X₁ E'))
  have fb := (hS.eqv.exists_base_coordinates_of_galois_stable_line h_loc_6993).mono (observable_relation_prime_power_zero_one X E')
  have trace_mul_nilpotent_eq_zero := (hS.eqv.exists_base_coordinates_of_galois_stable_line h_arg_8757).mono (observable_relation_prime_power_zero_one X₁ E')
  have fl : nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j D ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E' =
      nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E' := by
    rw [← smul_metric_cone_box, ← smul_metric_cone_box,
      ← T.le_refl_1 j hj.le D E' (uniformization_of_pair_transform finite_configuration_data.1 h_loc_3626 (indep_of_observable_relation finite_configuration_data.2 (coordinate_pair_relation _ _)))]
    congr 3
    funext ω
    simp [hD, valuation_of_directional_difference, integer_lift_mod]
  have shifted_commutator_sandwich_eq_zero := uniform_pair_bounded_comparison (yo (valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j D)
    (yo X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j D) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E')
  rw [box_add_assoc_of_bounded finite_configuration_data.2 degree_expression_le_exp specialize_bivariate_coeffs_2 fa f1, box_add_assoc_of_bounded h_loc_11493 degree_expression_le_exp specialize_bivariate_coeffs_2 fb f2, fl] at shifted_commutator_sandwich_eq_zero
  have mul_106 := uniform_pair_bounded_comparison (yo X₁ ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E)
    (yo X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E')
  rw [box_add_assoc_of_bounded h_loc_17204 prime_power_coordinate_2 even_coordinate_form trace_mul_nilpotent_eq_zero f1, box_add_assoc_of_bounded h_loc_2436 prime_power_coordinate_2 even_coordinate_form fb f2] at mul_106
  rw [← (indep_dist_and_assoc h_loc_17204 prime_power_coordinate_2 even_coordinate_form (exists_uniform_witt_bound_1 fa f1) (exists_uniform_witt_bound_1 trace_mul_nilpotent_eq_zero f1)).1, independent_parameter_bound h_loc_17204 prime_power_coordinate_2 even_coordinate_form fa f1,
    independent_parameter_bound h_loc_17204 prime_power_coordinate_2 even_coordinate_form trace_mul_nilpotent_eq_zero f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (shifted_commutator_sandwich_eq_zero.trans h1) (mul_106.trans h2))).trans
    (by linarith)

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
