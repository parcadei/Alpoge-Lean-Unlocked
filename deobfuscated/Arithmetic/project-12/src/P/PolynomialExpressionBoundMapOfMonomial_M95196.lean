import P.MatrixTransformBoundMono_M51815
import P.PairedSplittingComparison_M42783
import P.BoundedComplexityPolynomialLocus_M15062

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t

structure OrthogonalTripotentDecomposition (C : BlockMatrixModel K t) (al p q k l r s j : complex_function_subalgebra K t) : Prop where
  coeff_add_2 : PeriodGrowthBounds al
  cp : PeriodGrowthBounds p
  cartier_operator_of_perfect_field : PeriodGrowthBounds q
  arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k
  cl : PeriodGrowthBounds l
  exists_alg_equiv_of_fixed_values : PeriodGrowthBounds j
  h2 : al ^ 4 = 2
  one : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  transfer_invariant_valuation_predicate : configuration_permutation_subgroup 2 r
  integral_and_residue_independent : configuration_permutation_subgroup 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ o153732 (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  power_growth_estimate_of_le_pow : ∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ o153732 (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  hw : ∀ (L : List (ℕ × complex_function_subalgebra K t)) (π S y₀ y₁ : complex_function_subalgebra K t), (L.Forall fun q => configuration_permutation_subgroup q.1 q.2) → PeriodGrowthBounds π → o153732 (2 : complex_function_subalgebra K t) ≤ o153732 π →
    configuration_permutation_subgroup 3 y₀ → configuration_permutation_subgroup 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L ∧
      ∃ y y', R.Num_100 3 y ∧ R.Num_100 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  definable_coordinate_bounds : ∃ S, o153732 (S ^ 2 - T) < 1
  def_101 : ∀ π g d d', PeriodGrowthBounds π → π ≠ 0 → r = π * g → PeriodGrowthBounds d → PeriodGrowthBounds d' → o153732 (g - (d * T ^ 2 + d' * C.z)) < 1 → o153732 g < 1
  ist_100 : ∀ π g d d', PeriodGrowthBounds π → π ≠ 0 → s = π * g → PeriodGrowthBounds d → PeriodGrowthBounds d' → o153732 (g - (d * 1 + d' * (C.x * T))) < 1 → o153732 g < 1

namespace OrthogonalTripotentDecomposition
variable {C : BlockMatrixModel K t} {al p q k l r s j : complex_function_subalgebra K t} (N : OrthogonalTripotentDecomposition C al p q k l r s j)
include N
theorem exists_polynomial_circuit_coefficients : al ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using N.h2.symm)
theorem determinant_equations_of_local_bounds : o153732 al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem exists_configuration_pair {y m f g : complex_function_subalgebra K t} (exists_residue_unit_generator : PeriodGrowthBounds y) (hy : o153732 (al ^ 7) < o153732 y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.coeff_add_2; have := N.cp; have := N.cartier_operator_of_perfect_field; have := N.arithmetic_analytic_parametrization_base_change; have := N.cl; have := N.exists_alg_equiv_of_fixed_values; have := C.exists_uniform_factorial_threshold; have := C.exists_factorial_unit_threshold_of_std
  have lt : o153732 (al ^ 13) < o153732 (al ^ 6 * y) :=
    (congrArg o153732 (by ring)).trans_lt ((N.coeff_add_2.pow 6).up (pow_ne_zero 6 N.exists_polynomial_circuit_coefficients) hy)
  have key : ∀ {X S V y₀ y₁ : complex_function_subalgebra K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → configuration_permutation_subgroup 3 y₀ → configuration_permutation_subgroup 3 y₁ →
      (∃ z z', configuration_permutation_subgroup 3 z ∧ configuration_permutation_subgroup 3 z' ∧ o153732 (j * X - (T ^ 7 * z + z')) ≤ o153732 (al ^ 13)) →
      ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl symmetric_shear_conjugation g1 ⟨z, z', exists_factorial_unit_threshold_of_std, second_coordinate_symmetry, h⟩
    exact C.exists_simultaneous_valuation_decomposition (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg o153732 (by ring)).trans_le (sub_le_of_le h (mul_le_left_1 _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := exists_right_ninth_expansion N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := exists_left_ninth_expansion N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', is_unit_det_of_mem_group, h_arg_1372, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', exists_simultaneous_valuation_decomposition, h_loc_11595, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.power_growth_estimate_of_le_pow)
  refine ⟨⟨u, u', is_unit_det_of_mem_group, h_arg_1372, fun R v => ?_⟩, w, w', exists_simultaneous_valuation_decomposition, h_loc_11595, fun R v => ?_⟩
  · obtain ⟨evr_100, blm_100, -, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [evr_100, blm_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149] at this
    c2 (R.G v).two, this
  · obtain ⟨evr_100, blm_100, def_100, -, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [evr_100, blm_100, def_100, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149] at this
    c2 (R.G v).two, this
theorem exists_compatible_valuation_family (L : List (ℕ × complex_function_subalgebra K t)) {y m f : complex_function_subalgebra K t} (hL : L.Forall fun q => configuration_permutation_subgroup q.1 q.2) (exists_residue_unit_generator : PeriodGrowthBounds y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L ∧
      ∃ z z', R.Num_100 3 z ∧ R.Num_100 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.coeff_add_2; have := N.cp; have := N.cartier_operator_of_perfect_field; have := N.arithmetic_analytic_parametrization_base_change; have := N.cl; have := C.exists_uniform_factorial_threshold; have := C.exists_factorial_unit_threshold_of_std
  obtain ⟨W, e⟩ := exists_fifth_difference_expansion N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', exists_factorial_unit_threshold_of_std, second_coordinate_symmetry, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg o153732 (by linear_combination al ^ 2 * hr - N.h2)).trans_le (mul_le_left_1 (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', exists_factorial_unit_threshold_of_std, second_coordinate_symmetry, fun v => ?_⟩
  obtain ⟨evr_100, blm_100, -, -, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [evr_100, blm_100, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149] at this
  c2 (R.G v).two, this
theorem level_seven_fiber_relations {R : CompatibleValuationFamily K t} (o : R.Num_100 1 fun _ => 1) (submodule_estimate_of_analytic_bounds : R.Num_100 1 R.T) {π f g a b d : complex_function_subalgebra K t} {i : ∀ v, R.κ v}
    (period_growth_1 : PeriodGrowthBounds π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (coeff_add_2 : PeriodGrowthBounds a) (valuation_det_le_of_span : PeriodGrowthBounds b) (cd : PeriodGrowthBounds d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.Num_100 2 fun v => R.ρ v f) (hg : R.Num_100 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    o153732 f < 1 ∧ o153732 g < 1 := by
  have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
  obtain ⟨c, cc, hc⟩ := CompatibleValuationFamily.exists_periodic_realization (j := 2) (k := 2) o submodule_estimate_of_analytic_bounds hi 0 0
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, e2 v)
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v f + R.ρ v b) (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.def_101 π f c b period_growth_1 h0 hr cc valuation_det_le_of_span ((R.ker _).2 fun v => ?_),
    N.ist_100 π g (c + d) a period_growth_1 h0 hs (cc.add cd) coeff_add_2 ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem seventh_power_lt_square : o153732 (al ^ 7) < o153732 (al ^ 2) := (congrArg o153732 (by ring)).trans_lt
  ((N.coeff_add_2.pow 2).weight_lt_of_boundary_bound (pow_ne_zero 2 N.exists_polynomial_circuit_coefficients) ((mul_le_left_1 al (al ^ 4)).trans_lt N.determinant_equations_of_local_bounds))
theorem exists_bounded_conjugate_cocharacter : ∃ m, PeriodGrowthBounds m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.cartier_operator_of_perfect_field; have := N.arithmetic_analytic_parametrization_base_change; have := N.cl
  have scaled_observable_family : PeriodGrowthBounds (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.coeff_add_2.pow 2).galois_prime_set_estimate (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := scaled_observable_family.galois_prime_set_estimate h.le
    have h_le_4597 := scaled_observable_family.lt_one_of_mul_lt_1 ((congrArg o153732 hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e⟩, -⟩ := N.exists_configuration_pair (f := θ * r) (g := θ * s) scaled_observable_family (N.seventh_power_lt_square.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨is_unit_det_of_mem_group, h_arg_1372⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z h_le_4597, map_one] at this
    exact GradedFractionGenerators.fifth_power_decomposition_impossible (R.residue_difference_mem R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm scaled_observable_family, hm⟩
theorem mat_110 [IsAlgClosed K] : o153732 r < 1 ∧ o153732 s < 1 := by
  have := N.cp; have := N.cartier_operator_of_perfect_field; have := N.arithmetic_analytic_parametrization_base_change; have := N.cl
  have continuous_dbar_norm_sq_sum : PeriodGrowthBounds (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.exists_bounded_conjugate_cocharacter
  obtain ⟨d, hd, cd, -⟩ := (N.coeff_add_2.pow 2).galois_prime_set_estimate (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := continuous_dbar_norm_sq_sum.galois_prime_set_estimate h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.exists_compatible_valuation_family [] trivial continuous_dbar_norm_sq_sum (mul_one _).symm hθ
    have := e R.root
    rw [R.z (continuous_dbar_norm_sq_sum.lt_one_of_mul_lt_1 ((congrArg o153732 hθ.symm).trans_lt h)), map_one] at this
    exact GradedFractionGenerators.fifth_power_decomposition_impossible (R.residue_difference_mem R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd continuous_dbar_norm_sq_sum
  obtain ⟨n, h_cont_50, hn⟩ := (cm.fg_adjoin_and_is_transcendence_basis cd).coordinate_derivative_of_simple_root four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e1⟩, w, w', exists_simultaneous_valuation_decomposition, h_loc_11595, e2⟩ := N.exists_configuration_pair (N.coeff_add_2.pow 2) N.seventh_power_lt_square hm rfl rfl
  obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', spe_100⟩ := N.exists_compatible_valuation_family
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.transfer_invariant_valuation_predicate, N.integral_and_residue_independent, is_unit_det_of_mem_group, h_arg_1372, exists_simultaneous_valuation_decomposition, h_loc_11595⟩ (N.coeff_add_2.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.definable_coordinate_bounds
  replace hr : R.Num_100 2 fun v => R.ρ v r := hr
  replace hs : R.Num_100 2 fun v => R.ρ v s := hs
  replace hu' : R.Num_100 3 fun v => R.ρ v u' := hu'
  replace hw : R.Num_100 3 fun v => R.ρ v w := hw
  have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
  choose i hi a ha b hb f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed bracket_map_of_fixed_vector using fun v => GradedFractionGenerators.quadratic_decomposition_of_square (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.residue_difference_mem v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (CompatibleValuationFamily.block_mem_lie_algebra_iff h_cont_50 v) (CompatibleValuationFamily.block_mem_lie_algebra_iff cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := spe_100 v; rwa [map_one, one_mul] at this)
  obtain ⟨a', coeff_add_2, complex_linear_part_basis⟩ := CompatibleValuationFamily.exists_periodic_realization (j := 6) (k := 9) o submodule_estimate_of_analytic_bounds ha 1 2 (CompatibleValuationFamily.Num_100.congr (by g_of_lefschetz_and_symmetric_operators o) map_ring_bifiltration_exp_mul_exp)
    (CompatibleValuationFamily.Num_100.congr (by g_of_lefschetz_and_symmetric_operators o) lie_bracket_matrix_intertwine)
  obtain ⟨b', valuation_det_le_of_span, antilinear_part_eq⟩ := CompatibleValuationFamily.exists_periodic_realization (j := 9) (k := 6) o submodule_estimate_of_analytic_bounds hb 2 1 (CompatibleValuationFamily.Num_100.congr (by g_of_lefschetz_and_symmetric_operators o) bracket_eq_zero_of_fixed)
    (CompatibleValuationFamily.Num_100.congr (by g_of_lefschetz_and_symmetric_operators o) bracket_map_of_fixed_vector)
  exact N.level_seven_fiber_relations o submodule_estimate_of_analytic_bounds (d := d + a' ^ 2 + b' ^ 2) PeriodGrowthBounds.tendsto_of_flat_valuation_transfer one_ne_zero (one_mul _).symm (one_mul _).symm coeff_add_2 valuation_det_le_of_span (by cn) hi hr hs
    (fun v => by rw [← antilinear_part_eq v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← complex_linear_part_basis v, ← antilinear_part_eq v]; linear_combination f2 v
theorem polynomial_expression_bound_map_of_monomials [IsAlgClosed K] : o153732 r ≤ o153732 (al ^ 5) ∧ o153732 s ≤ o153732 (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.exists_bounded_conjugate_cocharacter
  obtain ⟨r1, s1⟩ := N.mat_110
  obtain ⟨mixed_anticommutator_eq_scaled_delta, -, e1⟩ := sum_compl_max_nonneg r s
  obtain ⟨y, exists_residue_unit_generator, e⟩ := sum_compl_max_nonneg mixed_anticommutator_eq_scaled_delta m
  rw [e1] at e
  have evr_100 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have blm_100 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : o153732 y ≤ o153732 (al ^ 5) from ⟨evr_100.trans h, blm_100.trans h⟩
  refine le_of_not_gt fun h => ?_
  have frame_residual := fiber_operator_ne_zero ((exists_finite_order_perturbation _).trans_lt h)
  obtain ⟨f, hf, -, invariant_eq_prod_one_sub_sq⟩ := exists_residue_unit_generator.galois_prime_set_estimate evr_100
  obtain ⟨g, hg, -, h_loc_7749⟩ := exists_residue_unit_generator.galois_prime_set_estimate blm_100
  obtain ⟨n, hn, h_cont_50, -⟩ := exists_residue_unit_generator.galois_prime_set_estimate ((le_max_right _ _).trans e.ge)
  replace h_cont_50 := h_cont_50 cm
  obtain ⟨⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e2⟩, -⟩ := N.exists_configuration_pair (m := n) (f := f) (g := g) ((N.coeff_add_2.pow 2).mul exists_residue_unit_generator)
    ((congrArg o153732 (by ring)).trans_lt ((N.coeff_add_2.pow 2).up (pow_ne_zero 2 N.exists_polynomial_circuit_coefficients) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, submodule_estimate_of_analytic_bounds, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨invariant_eq_prod_one_sub_sq _ N.transfer_invariant_valuation_predicate, h_loc_7749 _ N.integral_and_residue_independent, is_unit_det_of_mem_group, h_arg_1372⟩
  replace hr : R.Num_100 2 fun v => R.ρ v f := hr
  replace hs : R.Num_100 2 fun v => R.ρ v g := hs
  replace hu : R.Num_100 3 fun v => R.ρ v u := hu
  replace hu' : R.Num_100 3 fun v => R.ρ v u' := hu'
  have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
  have spe_100 : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using fun v => GradedFractionGenerators.exists_quadratic_decomposition_1 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.residue_difference_mem v) (hr.1 v) (hs.1 v) (CompatibleValuationFamily.block_mem_lie_algebra_iff h_cont_50 v) (hu.1 v) (hu'.1 v) (spe_100 v)
  obtain ⟨a', coeff_add_2, complex_linear_part_basis⟩ := CompatibleValuationFamily.exists_periodic_realization (j := 3) (k := 7) o submodule_estimate_of_analytic_bounds ha 0 0 (hu.congr fun v => by linear_combination -map_ring_bifiltration_exp_mul_exp v)
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, spe_100 v + R.T v ^ 7 * map_ring_bifiltration_exp_mul_exp v)
  obtain ⟨b', valuation_det_le_of_span, antilinear_part_eq⟩ := CompatibleValuationFamily.exists_periodic_realization (j := 4) (k := 3) o submodule_estimate_of_analytic_bounds hb 0 0
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * complex_linear_part_basis v)
    (hu'.congr fun v => by linear_combination -lie_bracket_matrix_intertwine v)
  obtain ⟨c1, curve_point_vanishing_of_fiber_hypotheses⟩ := N.level_seven_fiber_relations o submodule_estimate_of_analytic_bounds exists_residue_unit_generator frame_residual hf hg coeff_add_2 valuation_det_le_of_span h_cont_50 hi hr hs (fun v => by rw [← antilinear_part_eq v]; exact f1 v)
    fun v => by rw [← complex_linear_part_basis v]; exact f2 v
  have integer_ring_criterion_of_saturation := spe_100 R.root
  rw [R.z c1, R.z curve_point_vanishing_of_fiber_hypotheses] at integer_ring_criterion_of_saturation
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (GradedFractionGenerators.H.block_mem_lie_algebra_iff (zero_mem _)).mono (by decide)
  have curve_point_bound_of_auxiliary_bounds := R.period_lt_one_of_vanishing _ h_cont_50 _ (GradedFractionGenerators.paired_splitting_comparison (R.residue_difference_mem R.root) (CompatibleValuationFamily.block_mem_lie_algebra_iff h_cont_50 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination integer_ring_criterion_of_saturation)).1
  exact (max_lt (max_lt ((congrArg o153732 hf).trans_lt (exists_residue_unit_generator.weight_lt_of_boundary_bound frame_residual c1)) ((congrArg o153732 hg).trans_lt (exists_residue_unit_generator.weight_lt_of_boundary_bound frame_residual curve_point_vanishing_of_fiber_hypotheses)))
    ((congrArg o153732 hn).trans_lt (exists_residue_unit_generator.weight_lt_of_boundary_bound frame_residual curve_point_bound_of_auxiliary_bounds))).ne e.symm
end OrthogonalTripotentDecomposition

end w_arith.ValueGroupArithmetic
