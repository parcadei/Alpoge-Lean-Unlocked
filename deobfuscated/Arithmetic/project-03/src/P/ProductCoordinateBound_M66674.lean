module
public import P.PeriodEstimateOfLevelBounds_M80009
public import P.DedekindArithmeticBound_M90543
public import P.RealCoordinateDedekindCriterion_M81798
public import P.RealPolynomialCoordinateBound_M13027
public import P.DedekindNumberFieldEstimate_M75338
public import P.DedekindConditionOfLangSilverman_M54035
public import P.AuxiliaryPropertyHolds_M73841
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open NumberField Module

def real_growth_condition (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ dedekind_height_threshold g M (b g M) ∧ theta_degree_condition_2 g M hM (δ g M) ∧
      positive_level_condition_1 g M hM

theorem combine_polynomial_bounds {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : uniform_polynomial_bounds_1 M₁ C₁) (h₂ : dedekind_uniform_estimate L C₂) :
    uniform_polynomial_bound_condition (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ h_loc_20176 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ h_loc_20176 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem product_coordinate_bound {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : scale_growth_condition_1 L₁ N) (hT : real_growth_condition L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_degree_condition_1 g M hM) :
    dedekind_estimate_1 (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, h_loc_22160⟩ := h₁ M hM d₁
  obtain ⟨hb, h_le_2504, h_loc_12608, h_loc_3615⟩ := h₂ M hM d₂
  exact ⟨hN, hb, h_loc_22160, h_le_2504, hC g M hM d₃, h_loc_12608, h_loc_3615⟩


theorem polynomial_bound_mul_self {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : dedekind_estimate_1 L N δ b) :
    dedekind_uniform_estimate (fun g => L g * L g) (auxiliary_size_bound_1 N δ b) :=
  dedekind_number_field_condition_4 L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    auxiliary_property_holds g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem arithmetic_logarithmic_bound {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : uniform_polynomial_bounds_1 M₁ C₁) (hIn : dedekind_estimate_1 L N δ b) :
    uniform_polynomial_bound_condition (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 N δ b g M d⌉₊) :=
  combine_polynomial_bounds hθ (polynomial_bound_mul_self hIn)

theorem matrix_condition_of_field_generators {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : uniform_polynomial_bounds_1 M₁ C₁)
    (hIn : dedekind_estimate_1 L N δ b) (hD : bounded_extension_unramified_away_from_factorial D) (hb : period_point_number_field_extension_condition)
    (hgen : intermediate_field_condition_98) (h_loc_4235 : period_point_open_set_condition) :
    uniform_log_discriminant_norm_bound (dedekind_degree_bound_of_functions (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 N δ b g M d⌉₊) D arithmetic_degree_constant) := by
  have h₅ : integral_coordinate_mem_base_field_range := integral_integer_condition_holds
  have h_loc_752 := scheme_structure_theorem is_domain_complex_tensor_affine_sections
    (scheme_morphism_of_scheme_conditions is_domain_complex_tensor_affine_sections scheme_field_condition_3)
    (geometric_differential_continuity has_strict_fderiv_at_of_holomorphic_on_open
      scheme_matrix_field_criterion)
  have wed_100 := symplectic_block_matrix_identity h_loc_4235 geometric_differential_criterion
    (scheme_differential_property h_loc_4235)
    (scheme_differential_criterion (geometric_linear_independence h_loc_752))
  exact dedekind_arithmetic_bound_1 _ _ _ _ (arithmetic_logarithmic_bound hθ hIn) hD
    (number_field_intermediate_field_property matrix_differential_estimate_1 period_relation_ideal_prime
      dedekind_matrix_field_property wed_100 hb hgen h₅)
    (integrality_of_field_conditions dedekind_number_field_theorem number_field_base_change_1
      number_field_finite_family_1
      (field_condition_of_integral_height_bounds dedekind_local_condition_holds height_one_prime_property_1))
    real_coordinate_dedekind_criterion h₅
    (intermediate_field_scheme_criterion matrix_differential_estimate_1 dedekind_matrix_field_criterion wed_100
      hb h₅)

theorem arithmetic_parameter_bound_transfer {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : uniform_polynomial_bounds_1 M₁ C₁)
    (hP : scale_growth_condition_1 L₁ N) (hT : real_growth_condition L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_degree_condition_1 g M hM)
    (hD : bounded_extension_unramified_away_from_factorial D) (hb : period_point_number_field_extension_condition) (hgen : intermediate_field_condition_98)
    (h_loc_4235 : period_point_open_set_condition) :
    uniform_log_discriminant_norm_bound (dedekind_degree_bound_of_functions
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 N δ b g M d⌉₊) D arithmetic_degree_constant) :=
  matrix_condition_of_field_generators hθ (product_coordinate_bound hP hT hR hC) hD hb hgen h_loc_4235

theorem height_one_bound_of_reduction {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : uniform_polynomial_bounds_1 M₁ C₁) (hA : dedekind_degree_bound_condition D) :
    uniform_height_bound_condition (fun g n => 8 * M₁ (8 * g) n) D
      (valuation_pullback_constant C₁ D fun D _ => ideal_degree_constant D) :=
  height_one_bound_scaled dedekind_number_field_estimate_6 real_polynomial_coordinate_bound hθ hA

def uniform_complexity_condition_1 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  uniform_log_discriminant_norm_bound C ∧ dedekind_extension_condition_9 ∧ dedekind_ring_condition_3

theorem height_transfer_of_arithmetic_bounds {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : uniform_polynomial_bounds_1 M₁ C₁) (hP : scale_growth_condition_1 L₁ N) (hT : real_growth_condition L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_degree_condition_1 g M hM)
    (hD : bounded_extension_unramified_away_from_factorial D) (hb : period_point_number_field_extension_condition) (hgen : intermediate_field_condition_98)
    (h_loc_4235 : period_point_open_set_condition) (h_mem_862 : dedekind_extension_condition_9) (h_arg_8784 : dedekind_ring_condition_3) :
    uniform_complexity_condition_1 (dedekind_degree_bound_of_functions
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 N δ b g M d⌉₊) D arithmetic_degree_constant) :=
  ⟨arithmetic_parameter_bound_transfer hθ hP hT hR hC hD hb hgen h_loc_4235, h_mem_862, h_arg_8784⟩

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
