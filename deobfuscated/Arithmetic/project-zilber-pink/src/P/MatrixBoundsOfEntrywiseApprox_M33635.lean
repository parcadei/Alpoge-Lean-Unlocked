import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.MemThetaLevelOneIff_M94991
import P.HypersurfaceQuadraticFormNonneg_M99484
import P.OneMatrixAction_M12715
import P.PolynomialExpressionBoundMapOfMonomial_M36237
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.V
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness SubspaceDivisorData analytic_lipschitz_on_inner_domain)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2 differential_height_family_condition)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l : transform_compatible D.n ℚ} {x y z : complex_coordinate_condition D.n ℝ} {B T k k₀ Y : ℕ} {f g u : complex_coordinate_condition D.n ℝ → ℂ}

theorem filtered_section_one_iff : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y := by
  simp only [FilteredRationalSection, polynomial_differentiation_condition_1.dist_le_of_observable_family_close, mem_theta_level_one_iff_1, mul_one, one_mul, forall_const]; rfl
theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D 3).1 γ).1 h).1
theorem sum_imaginary_smul_eq (h : γ ∈ D.norm_kronecker_eq_mul 3) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le γ) := (canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap h)
theorem induced_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem coordinate_map_mul_vec (γ δ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le (γ * δ) = pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le δ := lift_mul_eq_lift_add γ δ
theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 ∧ pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 := lift_mul_inv_and_inv_mul γ
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : complex_coordinate_condition c ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec y _ _).symm
theorem weighted_value_action_invariant (cn : smooth_continuity_condition_2) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) (e : g (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y) :
    isi_100 D k g (arithmeticAction_1 γ y) = isi_100 D k f y := by
  rw [isi_100, isi_100, e, ← (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem minimal_relation_of_independent_eval (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (D : IsHypersurfacePresentation) : D.root_algebra_compatibility D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_derivation_residue_set_top : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X) ▸
  (count_le_succ_height_mul_pi D ⊤ _ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩).2.2.2.2.2.2.2.1
theorem bounded_relation_complexity_of_section_coordinate (a : D.OrderedFamilyIso D l) : differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (exists_graded_family_model a).e), (exists_graded_family_model a).h⟩, a.2.2.2⟩
theorem scalar_extension_involution (e : l * l = 1) : bifiltration_and_deriv_compatibility_of_over l * bifiltration_and_deriv_compatibility_of_over l = 1 := (matrix_transform_mul_1 l l).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over e).trans over_preserves_structure_one)
theorem quadratic_form_action_invariant_1 (h : γ ∈ D.norm_kronecker_eq_mul 3) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D (arithmeticAction_1 γ y) (arithmeticAction_1 γ v) = quadratic_forms_eq_sum_embeddings D y v := by
  rw [← induced_action_eq_arithmetic_action, ← induced_action_eq_arithmetic_action]; exact (exists_graded_family_model (sum_imaginary_smul_eq h)).quadratic_forms_eq_sum_embeddings (m := D.mem) (m' := D.mem) y v
theorem derivative_quotient_invariant (h : γ ∈ D.norm_kronecker_eq_mul 3) (y x : complex_coordinate_condition D.n ℝ) : deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ y) (arithmeticAction_1 γ x) = deriv_div_sub_of_eigenvectors D y x := by
  rw [deriv_div_sub_of_eigenvectors, deriv_div_sub_of_eigenvectors, ← quadratic_form_action_invariant_1 h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem quadratic_matrix_transformation (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : WronskianValuationBounds D B y) : WronskianValuationBounds D B (arithmeticAction_1 γ y) := by
  simpa only [one_pow, mul_one, induced_action_eq_arithmetic_action] using
    wronskian_valuation_bounds_transform (sum_imaginary_smul_eq h) ((congrArg (rational_matrix_bound_2 1) (inv_eq_right_inv (inverse_factor_mul_eq_one γ).1)).mpr (aeval_mul_pow_mem_int_range γ⁻¹.1)) m
theorem theta_level_mem_of_action {l' : transform_compatible D.n ℚ} (h : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le γ * l = l' * pairing_condition_of_abs_det_le γ) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') :=
  ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) m.1, by
    change aeval_eq_zero_iff_of_prime_relation _ _ = _
    rw [← induced_action_eq_arithmetic_action, ← rational_action_mul, ← e, rational_action_mul, show aeval_eq_zero_iff_of_prime_relation l y = y from m.2]⟩
theorem inverse_intertwines_2 {l' : transform_compatible D.n ℚ} (e : l' * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * l) : pairing_condition_of_abs_det_le γ⁻¹ * l' = l * pairing_condition_of_abs_det_le γ⁻¹ := by
  rw [← mul_one l', ← (inverse_factor_mul_eq_one γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (inverse_factor_mul_eq_one γ).2, one_mul]
theorem field_tower_polynomial_criterion (D : IsHypersurfacePresentation) : Sig_100 D (D.norm_kronecker_eq_mul 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem subspace_divisor_refl {r : ℝ} (m : y ∈ D.X) : SubspaceDivisorData D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem subspace_divisor_of_le (h : SubspaceDivisorData D (1 / B) x y) (adjoint_relation_of_local_coordinates : 0 < T) (le : T ≤ B) : SubspaceDivisorData D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem one_add_sqrt_le_two (h : SubspaceDivisorData D (1 / B) x y) : 1 + √(deriv_div_sub_of_eigenvectors D y x) ≤ 2 := by
  have : √(deriv_div_sub_of_eigenvectors D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem filtered_section_smul_1 (h : FilteredRationalSection D Γ l k f) (c : ℂ) : FilteredRationalSection D Γ l k (c • f) := ⟨analytic_matrix_bounds_smul_2 h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem mul_mem_filtered_rational_section (L : Γ ≤ D.norm_kronecker_eq_mul 3) (hu : FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k₀ u) (h : FilteredRationalSection D Γ l k f) : FilteredRationalSection D Γ l (k₀ + k) (u * f) :=
  ⟨analytic_matrix_bounds_mul_1 (analytic_matrix_bounds_of_polynomial hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, arithmetic_action_automorphy hu (L m) p.1]; ring⟩
theorem weighted_value_inv_smul {C : ℝ} (C0 : 0 < C) (y : complex_coordinate_condition D.n ℝ) : isi_100 D k (((C⁻¹ : ℝ) : ℂ) • f) y = isi_100 D k f y / C := by
  rw [local_norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem mat_110 : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (exp_neg_le_half_pow 1).trans (by norm_num)
theorem exists_normalized_value_gt_half {C : ℝ} {S : Set (complex_coordinate_condition D.n ℝ)} (h : IsLUB (isi_100 D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, isi_100 D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < isi_100 D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [weighted_value_inv_smul C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : finite_fiber_closure) (m : z ∈ D.X) (M : transform_compatible D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + quadratic_forms_eq_sum_embeddings D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, quadratic_forms_eq_sum_embeddings D z ((M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (quadratic_form_nonneg_of_mem m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) i) w).2
  have e : (M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) i ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) *ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (killing_det_ne_zero (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => quadratic_forms_eq_sum_embeddings D z ((M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) i)) (fun i _ => quadratic_form_nonneg_of_mem m _) (Finset.mem_univ i)).trans hA
  have a := quadratic_form_nonneg_of_mem m ((M * (scaled_mul_mem_filtration D.L ℝ)⁻¹) i)
  have b := quadratic_form_nonneg_of_mem m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (quadratic_forms_eq_sum_embeddings D z w), mul_nonneg (a.trans q) b]
theorem exists_uniform_section_bound (cn : smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : finite_fiber_closure) (analytic_condition_of_finset : wronskian_bounded_approximation) (lie_102 : intermediate_field_valuation_extension_property) (s : valuative_differential_condition D) (L : Sig_100 D Γ Y) (i : D.OrderedFamilyIso D l) (d : rational_matrix_bound_2 B l)
    (h : FilteredRationalSection D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D Z y → isi_100 D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := analytic_condition_of_finset D.n, lie_102 D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * l → ∃ δ ∈ Γ, pairing_condition_of_abs_det_le δ * l = l * pairing_condition_of_abs_det_le δ ∧
      ∀ y, ‖arithmeticAction_1 δ y‖ ≤ A + quadratic_forms_eq_sum_embeddings D p.2 (arithmeticAction_1 γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * l
    · obtain ⟨m, γ₀, symmetric_shear_conjugation, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem symmetric_shear_conjugation) g, by
        rw [coordinate_map_mul_vec, mul_assoc, ← e, ← mul_assoc, inverse_intertwines_2 e0, mul_assoc], fun y => by rw [analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : Int_100 fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, projection_eq_of_bracket_eq_zero⟩ := hS l y₁ i (matrix_condition_mono d (by omega)) mixed_anticommutator_eq_scaled_delta.2 (wronskian_valuation_bounds_mono y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p projection_eq_of_bracket_eq_zero.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := theta_level_mem_of_action (L.1 g') e m
  have n1 := (h3 D le_rfl _ projection_eq_of_bracket_eq_zero.1 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L.1 g)) mixed_anticommutator_eq_scaled_delta.1)).2.2.2.1 (arithmeticAction_1 γ y)
  obtain ⟨-, -, -, power_growth_estimate_of_le_pow, -, -, polynomial_bound_by_sixth_power, -⟩ := h3 D le_rfl _ mixed_anticommutator_eq_scaled_delta.1 _ m.1
  have eight_mul_sq_le_add_three_cube : √(deriv_div_sub_of_eigenvectors D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((exists_bounded_integer_kernel_generators D y m.1).2.2.1 y₁ mixed_anticommutator_eq_scaled_delta.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (h_le_4472 Z t).trans (by nlinarith)⟩
  have mixed_sum_le_cube : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [quadratic_form_action_invariant_1 (L.1 g)] at n1
  rw [← weighted_value_action_invariant cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add mixed_sum_le_cube (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (one_add_sqrt_le_two projection_eq_of_bracket_eq_zero) _) ((power_growth_estimate_of_le_pow y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl eight_mul_sq_le_add_three_cube) _)
      polynomial_bound_by_sixth_power (quadratic_form_nonneg_of_mem m.1 y) (by positivity))) (quadratic_form_nonneg_of_mem mixed_anticommutator_eq_scaled_delta.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem norm_sq_mul_pow_le_sum_of_squares (cn : smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : finite_fiber_closure) (analytic_condition_of_finset : wronskian_bounded_approximation) (lie_102 : intermediate_field_valuation_extension_property) (dec : polynomial_method_hypothesis) (s : valuative_differential_condition D) (L : Sig_100 D Γ Y) (i : D.OrderedFamilyIso D l)
    (d : rational_matrix_bound_2 B l) (h : FilteredRationalSection D Γ l k f) (com_109 : 0 < k₀) (hu : FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k₀ u) (b : ∀ y ∈ D.X, isi_100 D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := exists_uniform_section_bound cn exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : Int_100 fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (field_tower_polynomial_criterion D) (ordered_family_iso_refl D) (mul_one 1) rational_matrix_bound_one com_109 hu (fun y m => b y m.1) y
    (mem_theta_level_one_iff_1.2 m.1)
  have q : ∀ κ : ℕ, WronskianValuationBounds D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → isi_100 D k₀ u y ≤ Real.exp (1 - κ) →
      isi_100 D k₀ u y * isi_100 D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (local_size_nonneg _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [weighted_value_mul]
  by_cases e : ∃ κ : ℕ, WronskianValuationBounds D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : isi_100 D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (local_size_nonneg _ _ _ _)).trans (by positivity)

theorem exists_independent_subfamily_span_eq {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem witt_matrix_residue_comparison (y : complex_coordinate_condition D.n ℝ) : ‖f y * (√(sum_100 D y ^ k) : ℝ)‖ = isi_100 D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), isi_100]
def absolute_value_height_condition : Prop := valuation_derivation_principle fun c D X => ∀ (Z k : ℕ) (s : Finset (complex_coordinate_condition D.n ℝ)), (∀ y ∈ s, WronskianValuationBounds D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  FilteredRationalSection D (D.norm_kronecker_eq_mul 3) 1 k u ∧ (∀ x ∈ D.X, isi_100 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * isi_100 D k u y
theorem operator_family_lipschitz_bound (exists_integral_regular_representation : ArithmeticAnalyticParametrization) : absolute_value_height_condition := fun n => by
  obtain ⟨c, hc⟩ := exists_integral_regular_representation n
  obtain ⟨a, ha⟩ : Int_100 fun W => 4 * (W * (W * c) + 1) := by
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
theorem eventually_map_ne_zero {c : ℝ} (h : 1 ≤ c * isi_100 D k f y) : f y ≠ 0 := fun e => by
  rw [isi_100, e, norm_zero, zero_mul, mul_zero] at h; linarith
def uniform_local_nonvanishing_condition : Prop := valuation_derivation_principle fun c D X => ∀ Γ Y k v, Sig_100 D Γ Y → polynomial_family_relation D Γ k v → ∃ y, WronskianValuationBounds D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  SubspaceDivisorData D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → SubspaceDivisorData D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem matrix_condition_of_parametrization (cn : smooth_continuity_condition_2) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : finite_fiber_closure) (analytic_condition_of_finset : wronskian_bounded_approximation) (lie_102 : intermediate_field_valuation_extension_property) (dec : polynomial_method_hypothesis) (exists_eval_growth_lipschitz : analytic_lipschitz_on_inner_domain) (exists_integral_regular_representation : ArithmeticAnalyticParametrization) : uniform_local_nonvanishing_condition := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := analytic_condition_of_finset n, operator_family_lipschitz_bound exists_integral_regular_representation n, dec n, exists_eval_growth_lipschitz n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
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
theorem valuation_condition_of_finite_bound (sum_vanishes_iff_on_uniqueness_sets : uniform_local_nonvanishing_condition) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) : differential_valuation_condition_4 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := sum_vanishes_iff_on_uniqueness_sets n, norm_lt_one_of_trace_bounds n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨ordered_family_iso_refl D,
    matrix_condition_mono rational_matrix_bound_one (Nat.one_le_pow _ _ (by omega)), (mem_theta_level_one_iff_1.2 t.1).2⟩) t
  exact p x x' (subspace_divisor_refl t.1) definable_formula_exists_arrays (z _ (germ_bound_of_dvd bracket_quadratic_form_le ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def local_fiber_equivalence_mod_three : Prop := local_section_map_property fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → WronskianValuationBounds D T y → ∃ α, LieEndomorphismCompatibility D ((X + T + 2) ^ c) α ∧ SubspaceDivisorData D (1 / T) (aeval_eq_zero_iff_of_prime_relation α y₀) y
theorem mab_100 (gp : prime_power_residue_ring) (nm : finite_fiber_closure) (exists_independent_iterated_preimage : coordinate_field_generation) : local_fiber_equivalence_mod_three := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := exists_independent_iterated_preimage D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + c₂ * W ^ 2) ^ c₁ := by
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
theorem ideal_prime_bound_of_galois_estimate (sum_vanishes_iff_on_uniqueness_sets : uniform_local_nonvanishing_condition) (galois_valuation_estimate : local_fiber_equivalence_mod_three) : analytic_differentiability_hypothesis_2 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := sum_vanishes_iff_on_uniqueness_sets n, galois_valuation_estimate D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, exists_rational_intertwiner_of_weight_vanishing, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exists_rational_intertwiner_of_weight_vanishing
  exact ⟨α, ⟨a.1, a.2.1, matrix_condition_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (subspace_divisor_refl exists_rational_intertwiner_of_weight_vanishing.1) q⟩
theorem torsion_vanishing_of_degree_bound (sum_vanishes_iff_on_uniqueness_sets : uniform_local_nonvanishing_condition) (galois_valuation_estimate : local_fiber_equivalence_mod_three) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) (pushout_pushout : integral_differentiability_condition) : analytic_differential_criterion := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_loc_8047, h5⟩ := sum_vanishes_iff_on_uniqueness_sets n, galois_valuation_estimate D₀ y₀ t₀ C n, norm_lt_one_of_trace_bounds n, pushout_pushout D₀ y₀ t₀ C n, galois_compatibility_of_surjective_hom n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_loc_8047)) ^ c₃ := by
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
variable (cn : smooth_continuity_condition_2) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : finite_fiber_closure) (analytic_condition_of_finset : wronskian_bounded_approximation) (lie_102 : intermediate_field_valuation_extension_property) (dec : polynomial_method_hypothesis) (exists_eval_growth_lipschitz : analytic_lipschitz_on_inner_domain) (exists_integral_regular_representation : ArithmeticAnalyticParametrization)
include cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation
theorem valuation_differential_of_trace_bound (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) : differential_valuation_condition_4 := valuation_condition_of_finite_bound (matrix_condition_of_parametrization cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation) norm_lt_one_of_trace_bounds
theorem prime_ideal_of_coordinate_generation (gp : prime_power_residue_ring) (exists_independent_iterated_preimage : coordinate_field_generation) : analytic_differentiability_hypothesis_2 := ideal_prime_bound_of_galois_estimate (matrix_condition_of_parametrization cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation) (mab_100 gp nm exists_independent_iterated_preimage)
theorem analytic_map_of_pushout (gp : prime_power_residue_ring) (exists_independent_iterated_preimage : coordinate_field_generation) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) (pushout_pushout : integral_differentiability_condition) : analytic_differential_criterion := torsion_vanishing_of_degree_bound (matrix_condition_of_parametrization cn count_le_succ_height_mul_pi exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec exists_eval_growth_lipschitz exists_integral_regular_representation) (mab_100 gp nm exists_independent_iterated_preimage) norm_lt_one_of_trace_bounds pushout_pushout
end
end finite_scale_index.is_adjoint_weight_basis.V
