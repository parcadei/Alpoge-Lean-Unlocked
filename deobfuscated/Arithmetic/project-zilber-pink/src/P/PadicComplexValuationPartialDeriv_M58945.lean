import P.MatrixBoundsOfEntrywiseApprox_M33635
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
import P.MatrixCongruenceDegreeBound_M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.V
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness SubspaceDivisorData analytic_lipschitz_on_inner_domain complex_matrix_condition_8)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2 differential_height_family_condition)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l : transform_compatible D.n ℚ} {x y z : complex_coordinate_condition D.n ℝ} {B T k k₀ Y : ℕ} {f g u : complex_coordinate_condition D.n ℝ → ℂ}
def finite_matrix_condition_5 : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 40)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (complex_coordinate_condition D.n ℝ)), (∀ y ∈ s, WronskianValuationBounds D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k u ∧ (∀ x ∈ D.X, isi_100 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * isi_100 D k u y
theorem finite_matrix_condition_5.padic_complex_valuation_partial_deriv : finite_matrix_condition_5  → absolute_value_height_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance finite_matrix_condition_5.coe : Coe (finite_matrix_condition_5 ) (absolute_value_height_condition ) := ⟨finite_matrix_condition_5.padic_complex_valuation_partial_deriv⟩
theorem finset_bound_of_real_estimate (exists_integral_regular_representation : multivariate_polynomial_coefficient_condition) : finite_matrix_condition_5 := fun n => by
  obtain ⟨c, hc⟩ := exists_integral_regular_representation n
  obtain ⟨a, ha⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => 4 * (W * (W * c) + 1) := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have mul_106 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k u ∧ (∀ x ∈ D.X, isi_100 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ isi_100 D k u y := fun y => by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, filtered_section_one_iff.2 u1, mem_subfield_of_algebraic_sequence, ?_⟩
    have p := triple_sub_one_mul_eq_zero y (subspace_divisor_refl (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.exists_bounded_integer_kernel_generators D y) y ^ k / (√(sum_100 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.exists_bounded_integer_kernel_generators D y) y‖ = sum_100 D y from rfl, Real.div_sqrt] at q
    unfold isi_100
    linarith
  choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using this
  obtain ⟨b, hb⟩ := exists_independent_subfamily_span_eq (fun q p : S => u q p * (√(sum_100 D p ^ k) : ℝ)) fun p => (triple_sub_one_mul_eq_zero p).trans_eq (witt_matrix_residue_comparison _).symm
  have e : ∀ x, isi_100 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(sum_100 D x ^ k) : ℝ))‖ := fun x => by
    rw [← witt_matrix_residue_comparison, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, filtered_section_smul_1 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k) (fun _ _ => filtered_section_add_1)
    filtered_section_zero (s := Finset.univ) fun q _ => filtered_section_smul_1 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [weighted_value_inv_smul C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, witt_matrix_residue_comparison, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (mem_subfield_of_algebraic_sequence q x m) (local_size_nonneg _ _ _ _) (Nat.cast_nonneg _)
  · rw [weighted_value_inv_smul C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def nonvanishing_along_divisor_pairs : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 48)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => ∀ Γ Y k v, Sig_100 D Γ Y → polynomial_family_relation D Γ k v → ∃ y, WronskianValuationBounds D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  SubspaceDivisorData D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → SubspaceDivisorData D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem nonvanishing_along_divisor_pairs.padic_complex_valuation_partial_deriv : nonvanishing_along_divisor_pairs  → uniform_local_nonvanishing_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance nonvanishing_along_divisor_pairs.coe : Coe (nonvanishing_along_divisor_pairs ) (uniform_local_nonvanishing_condition ) := ⟨nonvanishing_along_divisor_pairs.padic_complex_valuation_partial_deriv⟩
theorem finite_matrix_bound_of_real_estimate (cn : smooth_continuity_condition_2) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : bounded_presentation_pair_estimates) (analytic_condition_of_finset : differential_independence_1) (lie_102 : polynomial_system_hypothesis_1) (dec : polynomial_elimination_condition_64) (exists_eval_growth_lipschitz : complex_matrix_condition_8) (exists_integral_regular_representation : multivariate_polynomial_coefficient_condition) : nonvanishing_along_divisor_pairs := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := analytic_condition_of_finset n, finset_bound_of_real_estimate exists_integral_regular_representation n, dec n, exists_eval_growth_lipschitz n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (ordered_family_iso_refl D) rational_matrix_bound_one (mem_theta_level_one_iff_1.2 exists_bounded_polynomial_coefficients)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have com_109 : 0 < k₀ := by rw [e]; positivity
  have adjoint_relation_of_local_coordinates : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := norm_sq_mul_pow_le_sum_of_squares cn exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec s L (ordered_family_iso_refl D) rational_matrix_bound_one v1 com_109 u1 mem_subfield_of_algebraic_sequence
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (mem_theta_level_one_iff_1.2 m)).image (isi_100 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (minimal_relation_of_independent_eval count_le_succ_height_mul_pi D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, mem_theta_level_one_iff_1.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => eventually_map_ne_zero (triple_sub_one_mul_eq_zero _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_normalized_value_gt_half hC C0
  have g := filtered_section_smul_1 (mul_mem_filtered_rational_section L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have exists_rational_intertwiner_of_weight_vanishing := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (ordered_family_iso_refl D) (mul_one 1) rational_matrix_bound_one (by omega) g g1 z map_zeta_ratio_inv_action
    n).trans mat_110).not_gt determinant_product_equations_of_fintype
  refine ⟨z, wronskian_valuation_bounds_mono exists_rational_intertwiner_of_weight_vanishing ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (bounded_relation_complexity_of_section_coordinate (ordered_family_iso_refl D)) (scalar_extension_involution (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (mem_theta_level_one_iff_1.2 (And.left a)) y (mem_theta_level_one_iff_1.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : isi_100 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [isi_100, o]
  linarith [(w x z a map_zeta_ratio_inv_action.1).1, (w x' x b a.1).1]
theorem polynomial_condition_of_trace_bound (sum_vanishes_iff_on_uniqueness_sets : nonvanishing_along_divisor_pairs) (norm_lt_one_of_trace_bounds : multivariate_relation_hypothesis_1) : filtered_section_vanishing_criterion := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := sum_vanishes_iff_on_uniqueness_sets n, norm_lt_one_of_trace_bounds n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + W ^ c₁) ^ c₂ := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨ordered_family_iso_refl D,
    matrix_condition_mono rational_matrix_bound_one (Nat.one_le_pow _ _ (by omega)), (mem_theta_level_one_iff_1.2 t.1).2⟩) t
  exact p x x' (subspace_divisor_refl t.1) definable_formula_exists_arrays (z _ (germ_bound_of_dvd bracket_quadratic_form_le ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def bounded_lie_endomorphism_approximation : Prop := bounded_coordinate_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 48)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → WronskianValuationBounds D T y → ∃ α, LieEndomorphismCompatibility D ((X + T + 2) ^ c) α ∧ SubspaceDivisorData D (1 / T) (aeval_eq_zero_iff_of_prime_relation α y₀) y
theorem bounded_lie_endomorphism_approximation.padic_complex_valuation_partial_deriv : bounded_lie_endomorphism_approximation  → local_fiber_equivalence_mod_three  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance bounded_lie_endomorphism_approximation.coe : Coe (bounded_lie_endomorphism_approximation ) (local_fiber_equivalence_mod_three ) := ⟨bounded_lie_endomorphism_approximation.padic_complex_valuation_partial_deriv⟩
theorem matrix_finset_of_polynomial_condition (gp : prime_power_residue_ring) (nm : bounded_presentation_pair_estimates) (exists_independent_iterated_preimage : quadratic_form_comparison_condition) : bounded_lie_endomorphism_approximation := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := exists_independent_iterated_preimage D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + c₂ * W ^ 2) ^ c₁ := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y adjoint_relation_of_local_coordinates exists_rational_intertwiner_of_weight_vanishing => ?_⟩
  have m := b.2.2.2.1 _ C.exists_limit_polynomial_system.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y exists_rational_intertwiner_of_weight_vanishing.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ wronskian_valuation_bounds_mono exists_rational_intertwiner_of_weight_vanishing (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, matrix_condition_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem matrix_independence_of_valuation (sum_vanishes_iff_on_uniqueness_sets : nonvanishing_along_divisor_pairs) (galois_valuation_estimate : bounded_lie_endomorphism_approximation) : matrix_linear_independence_hypothesis := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := sum_vanishes_iff_on_uniqueness_sets n, galois_valuation_estimate D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + W ^ c₁) ^ c₂ := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, exists_rational_intertwiner_of_weight_vanishing, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exists_rational_intertwiner_of_weight_vanishing
  exact ⟨α, ⟨a.1, a.2.1, matrix_condition_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (subspace_divisor_refl exists_rational_intertwiner_of_weight_vanishing.1) q⟩
theorem polynomial_condition_of_pushout (sum_vanishes_iff_on_uniqueness_sets : nonvanishing_along_divisor_pairs) (galois_valuation_estimate : bounded_lie_endomorphism_approximation) (norm_lt_one_of_trace_bounds : multivariate_relation_hypothesis_1) (pushout_pushout : matrix_submodule_condition_8) : polynomial_dimension_condition_4 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_loc_8047, h5⟩ := sum_vanishes_iff_on_uniqueness_sets n, galois_valuation_estimate D₀ y₀ t₀ C n, norm_lt_one_of_trace_bounds n, pushout_pushout D₀ y₀ t₀ C n, matrix_submodule_principle n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_loc_8047)) ^ c₃ := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, exists_rational_intertwiner_of_weight_vanishing, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨-, com_109, -, shifted_commutator_sandwich_eq_zero⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := shifted_commutator_sandwich_eq_zero 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have log_product_ratio_le_matrix_bound : X + 2 ≤ X + Y + k + 2 := by omega
  have adjoint_relation_of_local_coordinates : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := matrix_condition_mono a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (ordered_iso_mul_inv a.1), mul_one]
  obtain ⟨ist_101, -, ite_101⟩ := mul_106 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_loc_8047
  obtain ⟨x', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_loc_8047) (fun _ => α * t 0 * α⁻¹)
    (aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation ι y₀)) (by omega) (fun _ => ⟨ist_101, matrix_condition_mono ite_101 (by omega), by rw [← rational_action_mul _ α, e, rational_action_mul, shifted_commutator_sandwich_eq_zero]⟩)
    (wronskian_valuation_bounds_mono ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (wronskian_valuation_bounds_mono com_109 (Nat.pow_le_pow_left log_product_ratio_le_matrix_bound _))) (by omega))
  exact p _ x' q (subspace_divisor_of_le definable_formula_exists_arrays adjoint_relation_of_local_coordinates (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, matrix_condition_mono a' (by omega)⟩, e⟩ (eva_104 0)
    (germ_bound_of_dvd bracket_quadratic_form_le ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : smooth_continuity_condition_2) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : bounded_presentation_pair_estimates) (analytic_condition_of_finset : differential_independence_1) (lie_102 : polynomial_system_hypothesis_1) (dec : polynomial_elimination_condition_64) (exists_eval_growth_lipschitz : complex_matrix_condition_8) (exists_integral_regular_representation : multivariate_polynomial_coefficient_condition)
include cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation
theorem matrix_independence_of_iterated_preimage (gp : prime_power_residue_ring) (exists_independent_iterated_preimage : quadratic_form_comparison_condition) : matrix_linear_independence_hypothesis := matrix_independence_of_valuation (finite_matrix_bound_of_real_estimate cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation) (matrix_finset_of_polynomial_condition gp nm exists_independent_iterated_preimage)
theorem polynomial_relation_of_pushout (gp : prime_power_residue_ring) (exists_independent_iterated_preimage : quadratic_form_comparison_condition) (norm_lt_one_of_trace_bounds : multivariate_relation_hypothesis_1) (pushout_pushout : matrix_submodule_condition_8) : polynomial_dimension_condition_4 := polynomial_condition_of_pushout (finite_matrix_bound_of_real_estimate cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation) (matrix_finset_of_polynomial_condition gp nm exists_independent_iterated_preimage) norm_lt_one_of_trace_bounds pushout_pushout
end
end finite_scale_index.is_adjoint_weight_basis.V
