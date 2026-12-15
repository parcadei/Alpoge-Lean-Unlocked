module

public import P.SubmoduleLeOfPrimeScale_M54925
public import P.InterpolantZero_M87166
public import P.KroneckerMulVecApply_M75790

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMatrices
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev matrix_entries_linear (a b : ℕ) : Sig_100 Ω := X.sq_box_card_le_pow (kronecker_mul_vec_apply_1 a b)
abbrev projective_residue_value (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (normalized_coordinate_ratio 0 a b s)
abbrev wf_dvd_monoid_comap (a b : ℕ) (s : OnePoint (padic_matrix_set_transform p)) : Ω.F := level_point_action (X.padic_value_prime_zpow a) (projective_residue_value X a b 1) s
abbrev weighted_product_bound (a b : ℕ) (s : OnePoint (padic_matrix_set_transform p)) : Ω.F := exists_closed_set_dimension_bound (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a))) (projective_residue_value X a b 1) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations b))) s

omit [Fact p.Prime] in
theorem linearized_chart_bound_1 (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) := .inl (Submodule.fg_span_singleton v)
theorem singleton_measure_eq_zero (a : ℕ) (c : ℝ) : (X.padic_value_prime_zpow a).up.exists_computable_theta_level {c} = 0 := by
  rw [X.padic_value_prime_zpow_up, X.chart_theta_level_eq (a := a) Finsupp.single_eq_same, X.measure_singleton_zero]

include h
theorem linear_span_pair_image : (matrix_entries_linear X a b).up = X.ζ (.span _ {lie_preservation_equations a, lie_preservation_equations b}) := by rw [(X.box_endpoints_eq _ (pair_indicator_apply h)).1, pair_indicator_span h]
theorem projective_residue_weighted_matrix (s : ZMod (p ^ (m + 1))) : (matrix_entries_linear X a b).weighted_witt_matrix_condition (projective_residue_value X a b s) :=
  X.weighted_matrix_condition_of_integer_weight (.inl (normalized_coordinate_ratio_fg 0 s)) (integer_weight_of_coefficient_bounds ((coordinate_ratio_le_span 0 s).trans (pair_indicator_span h).ge))
theorem divisor_comap_weighted_matrix (s : OnePoint (padic_matrix_set_transform p)) : (matrix_entries_linear X a b).weighted_witt_matrix_condition (wf_dvd_monoid_comap X a b s) :=
  weighted_matrix_interpolation (X.weighted_matrix_conditions _ _).1 (projective_residue_weighted_matrix X h 1) (X.weighted_matrix_conditions _ _).2 s

theorem linear_matrix_up_eq : (X.padic_value_prime_zpow a).exi_145 ⊞₂ (matrix_entries_linear X a b).up = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations b)) := by
  rw [X.prime_power_component_eq_zeta, linear_span_pair_image X h, X.exists_bihomogeneous_coordinates.mod _ _ (.inr (hyp_satisfies_condition 1 a)) (.inl (span_pair_fg _ _)), span_pair_eq_top, singleton_span_eq_chart h,
    X.exists_bihomogeneous_coordinates.top, binary_sum_comm, box_zero_eq_top]

theorem product_bound_eq_shifted_sum (s : OnePoint (padic_matrix_set_transform p)) : weighted_product_bound X a b s = wf_dvd_monoid_comap X a b s ⊞₂ (matrix_entries_linear X a b).up := by
  rw [weighted_product_bound, ← linear_matrix_up_eq X h, ← X.padic_value_prime_zpow_up]
  exact interpolation_add_up (X.weighted_matrix_conditions _ _).1 (projective_residue_weighted_matrix X h 1) (X.weighted_matrix_conditions _ _).2 s

theorem projective_residue_add_up : weighted_product_bound X a b (1 : padic_matrix_set_transform p) = projective_residue_value X a b 1 ⊞₂ (matrix_entries_linear X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_map_basis_pair (p := p) (m := m) h
  have fib := X.exists_bihomogeneous_coordinates.residue_condition_1 g 1
  rw [fiber_residue_eq_coordinate_ratio h₀ h₁, fiber_residue_eq_coordinate_ratio h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, binary_sum_comm, ← linear_span_pair_image X h] at fib
  have one : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : padic_matrix_set_transform p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (padic_matrix_set_transform p)))
  rwa [one] at fib

theorem comap_one_eq_residue : wf_dvd_monoid_comap X a b (1 : padic_matrix_set_transform p) = projective_residue_value X a b 1 :=
  (matrix_entries_linear X a b).adj_100.presentation_support_restriction (divisor_comap_weighted_matrix X h _) (projective_residue_weighted_matrix X h 1) ((product_bound_eq_shifted_sum X h _).symm.trans (projective_residue_add_up X h))

theorem weighted_product_reflection (s : padic_matrix_set_transform p) : X.a (modular_fiber_index p m a b) • weighted_product_bound X a b s = weighted_product_bound X a b (1 - s : padic_matrix_set_transform p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_map_basis_pair (p := p) (m := m) h
  have base := congrArg (weighted_atlas_transform.TranscendentalParameter.exi_113 · ((1 - s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (X.exists_bihomogeneous_coordinates.base g)
  simp only [finite_fiber_map_eq_modification, fiber_residue_eq_coordinate_ratio h₀ h₁, h₀, h₁] at base
  rw [weighted_product_bound, interpolation_equivariant, X.smul_zeta_eq _ (linearized_chart_bound_1 _), X.smul_zeta_eq _ (linearized_chart_bound_1 _), X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg 0 1)), linearized_chart_equivariant, linearized_chart_equivariant,
    coordinate_ratio_one_to_zero h, fiber_map_first_basis h, fiber_map_second_basis h, linearized_chart_neg_1, ← interpolation_reflection]
  exact base.symm

theorem fiber_action_one_sub (s : padic_matrix_set_transform p) : X.a (modular_fiber_index p m a b) • wf_dvd_monoid_comap X a b s = wf_dvd_monoid_comap X a b (1 - s : padic_matrix_set_transform p) := by
  have fix := X.translate_level_set_eq (fiber_exponent_relation_of_ne (p := p) (m := m) h)
  have up : X.a (modular_fiber_index p m a b) • (matrix_entries_linear X a b).up = (matrix_entries_linear X a b).up := congrArg Sig_100.up fix
  have exi_145 : X.a (modular_fiber_index p m a b) • (matrix_entries_linear X a b).exi_145 = (matrix_entries_linear X a b).exi_145 := congrArg Sig_100.exi_145 fix
  have the_104 := lattice_automorphism_subgroup.the_104 (X.a (modular_fiber_index p m a b)) (divisor_comap_weighted_matrix X h s)
  rw [up, exi_145] at the_104
  refine (matrix_entries_linear X a b).adj_100.presentation_support_restriction the_104 (divisor_comap_weighted_matrix X h _) ?_
  rw [← product_bound_eq_shifted_sum X h, ← weighted_product_reflection X h, product_bound_eq_shifted_sum X h, lattice_automorphism_subgroup.smul_metric_cone_box, up]

theorem torsion_action_residue_neg_one (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : X.a (modular_fiber_index p m a b) • unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ • projective_residue_value X a b 1 =
    X.a (update_index_pair a (lie_preservation_equations b)) • unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ • projective_residue_value X a b (-1) := by
  have fix : X.translate_level_set (successor_field_condition b (-1)) (X.padic_value_prime_zpow a) = X.padic_value_prime_zpow a := X.translate_level_set_eq (fiber_exponent_relation_refl _ b _)
  rw [modular_fiber_index, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (successor_field_condition b (-1))), X.torsion_action_translate, fix, mul_smul,
    X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg 0 1)), coordinate_ratio_congr h, one_mul, Units.val_neg, Units.val_one]

theorem square_corner_bounds_of_complement (D : ℕ) {σ τ : (padic_matrix_set_transform p)ˣ} (e : (σ : padic_matrix_set_transform p) + τ = 1) :
    SquareCornerBounds (X.a (update_index_pair a (lie_preservation_equations b)) • unit_action_hom ((X.padic_value_prime_zpow a).tor p D σ)⁻¹ • projective_residue_value X a b (-1))
      (unit_action_hom ((X.padic_value_prime_zpow a).tor p D τ)⁻¹ • projective_residue_value X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : padic_matrix_set_transform p) ^ p ^ D = (τ : padic_matrix_set_transform p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (torus_translate_measure_bound (singleton_measure_eq_zero X a) (comap_one_eq_residue X h) D σ).smul (X.a (modular_fiber_index p m a b))
  rw [fiber_action_one_sub X h, torsion_action_residue_neg_one X h, pow] at left
  have both := left.symm.trans (torus_translate_measure_bound (singleton_measure_eq_zero X a) (comap_one_eq_residue X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem local_approximation_projective_residue (D : ℕ) : (X.padic_value_prime_zpow a).local_approximation_bound p D 1 (projective_residue_value X a b 1) :=
  local_approximation_of_scale_bounds p (submodule_le_of_prime_scale (singleton_measure_eq_zero X a) (comap_one_eq_residue X h)) D

end Ari_102.Pri_101.PrimeResidueMatrices
