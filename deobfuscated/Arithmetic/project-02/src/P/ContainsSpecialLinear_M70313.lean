import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def ContainsSpecialLinear_1 : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (exi_113 K t) P → EffectiveForm_1 L Ω P

def ConePolynomialSystem : Prop := bilinear_interpolation_principle fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (exi_113 K t) D = 0 → B D D ≤ 0

def polynomial_base_change_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : is_metric_interpolant K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (SiegelGeneratorStep L Ω G A w M ↔ SiegelGeneratorStep L Ω G' (A.map π) (π w) (M + E))

def continuous_derivative_condition_4 : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : is_metric_interpolant K), SiegelGeneratorStep L Ω G A w M₁ →
  SiegelGeneratorStep L Ω G (A ⊔ K ∙ w) w' M₂ → SiegelGeneratorStep L Ω G A w' N₁ → SiegelGeneratorStep L Ω G (A ⊔ K ∙ w') w N₂ →
    SamePowerClasses L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def subspace_divisor_data_of_spanning : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : is_metric_interpolant K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, SubspaceDivisorData L Ω B G D c ch

def metric_interpolation_principle_1 (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) → Finset W → is_metric_interpolant K → (Submodule K W → is_metric_interpolant K) →
    (Submodule K W → ℝ) → Prop) : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, SubspaceDivisorData L Ω B G D c ch → p L Ω K W t x B G D c ch

def absolute_value_valuation_compatibility : Prop := metric_interpolation_principle_1 fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : is_metric_interpolant K) (j : Submodule K (Fin r → K) → Submodule K W),
    SubspaceDivisorData L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def parameter_and_sum_identities_of_ordered_chain : Prop := metric_interpolation_principle_1 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : valuation_index_type (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, index_precedes o i j ↔ i < j) → ProjectiveKobayashiChain L Ω o G e M →
    ParameterIdentities L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def complex_period_condition : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def coefficient_field_condition : Prop := bilinear_interpolation_principle fun _ Ω K _ _ _ _ _ t x B => ∀ (D : is_metric_interpolant K) (l : AbsoluteValueExtensionPoint Ω x → ℝ≥0),
  (∀ (p : AbsoluteValueExtensionPoint Ω x) u, p.1.valuationSubring.valuation u = hom_100 D p.1.valuationSubring → p.1 u = l p) →
    B (exi_113 K t) D = -mul_volume_ball_le_lintegral_of_circle_average fun p => eta_100 (l p)

def DifferentialCoordinateSystem : Prop := metric_interpolation_principle_1 fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (exi_113 K t) (c A) + finrank K A * B (exi_113 K t) D = weighted_subspace_height (fun p : AbsoluteValueExtensionPoint Ω x => affine_relation_bifiltration_transfer p.1 (G : Set W)) A

def projective_point_field_condition : Prop := metric_interpolation_principle_1 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (exi_113 K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (exi_113 K t) (c ⊤ - c A) ≤ exi_111 A ⊤ * (B (exi_113 K t) (c (A ⊔ K ∙ w) - c A) + ε)

def basis_interpolation_valuation_condition : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => basis_interpolation_principle L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : is_metric_interpolant K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (exi_113 K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → mem_valuation_relation_of_basis_power G e m ((m : ℚ) • (δ • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t - μ)) V φ

def finrank_mul_ch_le_self_pairing : Prop := metric_interpolation_principle_1 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (exi_113 K t) (c A) ≤ finrank K A * B (exi_113 K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def Count_1 : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def signed_midpoint_valuation_interpolation : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : valuation_index_type (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, index_precedes o 0 1 → ProjectiveKobayashiChain L Ω o G e M → ∀ X,
  0 < B (exi_113 K t) X → B (exi_113 K t) (M 1 - M 0) < 2 * B (exi_113 K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → mem_valuation_relation_of_basis_power G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def rank_two_effective_line_sum : Prop := metric_interpolation_principle_1 fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (exi_113 K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (EffectiveForm_1 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      EffectiveForm_1 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def line_pairing_nonpos_of_effective_difference : Prop := metric_interpolation_principle_1 fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => complex_realization_condition L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → EffectiveForm_1 L Ω (c l - P) → 0 < B (exi_113 K t) P → B P P ≤ 0

def subspace_pairing_le_top : Prop := metric_interpolation_principle_1 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  UniformSectionFrameBounds L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, EffectiveForm_1 L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def polynomial_descent_condition_4 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : valuation_index_type (Fin ρ)) M, (∀ i j, index_precedes o i j ↔ i < j) →
    (ArithmeticHypotheses L Ω G e M ↔ ProjectiveKobayashiChain L Ω o G e M) ∧ (ProjectiveKobayashiChain L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def differential_integral_compatibility_1 : Prop := ideal_growth_bound → affine_chart_data → ContainsSpecialLinear_1
def intermediate_polynomial_condition_11 : Prop := CommonFormallyEtaleHypersurfaceChart → ContainsSpecialLinear_1 → ConePolynomialSystem
def intermediate_polynomial_extension : Prop := Sub → polynomial_base_change_condition
def continuous_derivative_of_germ_embedding : Prop := ideal_growth_bound → polynomial_base_change_condition → WeightlessPointMass → monomial_parameter_condition → continuous_derivative_condition_4
def intermediate_polynomial_restriction : Prop := valuative_field_condition → continuous_derivative_condition_4 → subspace_divisor_data_of_spanning
def absolute_value_valuation_agreement : Prop := polynomial_base_change_condition → absolute_value_valuation_compatibility
def intermediate_field_polynomial_property_8 : Prop := parameter_and_sum_identities_of_ordered_chain
def complex_period_predicate : Prop := complex_period_condition
def intermediate_polynomial_evaluation : Prop := Base → field_extension_parameter_condition → MatrixSplittingConditions → coefficient_field_condition
def submodule_condition : Prop := Base → WeightedRingFiltration → valuative_field_condition → coefficient_field_condition → DifferentialCoordinateSystem
def valuation_representation_condition : Prop := Base → WeightedRingFiltration → DifferentialCoordinateSystem → projective_point_field_condition
def intermediate_polynomial_relation : Prop := CommonFormallyEtaleHypersurfaceChart → valuation_extension_law → affine_chart_data → basis_interpolation_valuation_condition
def intermediate_polynomial_generation : Prop := CommonFormallyEtaleHypersurfaceChart → ideal_growth_bound → valuative_field_condition → complex_period_condition → parameter_and_sum_identities_of_ordered_chain → projective_point_field_condition → effective_form_of_valuation_polynomial → basis_interpolation_valuation_condition → finrank_mul_ch_le_self_pairing
def intermediate_field_integrality_27 : Prop := Count_1
def intermediate_field_polynomial_condition_94 : Prop := Count_1 → affine_chart_data → signed_midpoint_valuation_interpolation
def polynomial_adjoin_condition_2 : Prop := ideal_growth_bound → valuative_field_condition → complex_period_condition → parameter_and_sum_identities_of_ordered_chain → projective_point_field_condition → subfield_valuation_condition_1 → signed_midpoint_valuation_interpolation → rank_two_effective_line_sum
def polynomial_extension_property_2 : Prop := valuative_field_condition → ContainsSpecialLinear_1 → line_pairing_nonpos_of_effective_difference
def intermediate_polynomial_independence : Prop := valuative_field_condition → subspace_pairing_le_top
def intermediate_polynomial_elimination : Prop := polynomial_descent_condition_4
def function_field_relation_condition : Prop := ideal_growth_bound → valuative_field_condition → polynomial_descent_condition_4 → valuation_lifting_condition
def intermediate_polynomial_bound_5 : Prop := radial_contraction_quadratic_inequality → CommonFormallyEtaleHypersurfaceChart → ConePolynomialSystem → ideal_growth_bound → valuative_field_condition → polynomial_descent_condition_4 → subspace_divisor_data_of_spanning → absolute_value_valuation_compatibility → parameter_and_sum_identities_of_ordered_chain → projective_point_field_condition →
  finrank_mul_ch_le_self_pairing → rank_two_effective_line_sum → line_pairing_nonpos_of_effective_difference → subspace_pairing_le_top → valuation_restriction_condition_13

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
