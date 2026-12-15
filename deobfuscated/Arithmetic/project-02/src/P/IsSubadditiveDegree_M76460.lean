import P.NumberFieldCoordinateConditions_M94060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def weighted_extension_principle (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0), is_bounded_subspace ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def ramification_index_bound_1 : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (ValuedLinearData Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : AbsoluteValueExtensionPoint L t → (Fin ρ → Ω) → ℝ≥0,
    is_bounded_subspace ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ exists_ball_differentiable_scaled_chart b.1 d

def is_admissible_prime_weight : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → finite_shift_set_for_dot_product_bound ν κ

def degree_valuation_restriction_condition : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  is_bounded_subspace (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  Isn_100 (local_log_height ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      local_log_height ν Ξ b ≤ eta_100 (b.1 m'.det) - eta_100 (b.1 m.det)

def IsSubadditiveDegree : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) Ξ.mulVecLin ⊤) U ≤ mul_volume_ball_le_lintegral_of_circle_average (local_log_height ν Ξ)

def independent_family_height_approximation : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), is_bounded_subspace ν W → (∀ U ≤ W, weighted_subspace_height ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (con_101 (Ω := Ω) ν e i) ≤ k + ε

def diagonal_valuation_formula : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, IndicatorDecomposition ν ε m) ∧ ∑ i, con_101 (Ω := Ω) ν ε i = weighted_subspace_height ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, IndicatorDecomposition ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ Isn_100 (fun b => -eta_100 (b.1 (m b i i))) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b => -eta_100 (b.1 (m b i i))) = con_101 (Ω := Ω) ν ε i

def is_valuation_independent : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), finite_shift_set_for_dot_product_bound ν κ → 0 < ε →
  ∃ ν' : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0, is_bounded_subspace ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ finite_shift_set_for_dot_product_bound ν' κ ∧
    (∀ i, 0 ≤ con_101 (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    weighted_subspace_height ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (con_101 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def valued_subfield_condition_3 : Prop := weighted_extension_principle fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → finite_shift_set_for_dot_product_bound ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : AbsoluteValueExtensionPoint L t → (Fin (n + 1) → Ω) → ℝ≥0), is_bounded_subspace ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ finite_shift_set_for_dot_product_bound ν' κ' ∧
      (∀ i, 0 ≤ con_101 (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      weighted_subspace_height ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ mul_volume_ball_le_lintegral_of_circle_average (local_log_height ν Ξ) + ε

def exists_nonsingular_matrix : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : AbsoluteValueExtensionPoint L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), is_bounded_subspace ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ projective_valuation_matrix_condition ν P a ε

def finite_fiber_dedekind_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, GeneralPosition_1 D V u) ∧
  (∀ D u, GeneralPosition_1 D V u → u ≠ 0 ∧ GeneralPosition_1 (-D) V u⁻¹ ∧ (∀ u', GeneralPosition_1 D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', GeneralPosition_1 D' V u' → GeneralPosition_1 (D + D') V (u * u') ∧ GeneralPosition_1 (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (GeneralPosition_1 D V u → GeneralPosition_1 ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → GeneralPosition_1 ((n : ℚ) • D) V (u ^ n) → GeneralPosition_1 D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (GeneralPosition_1 (exists_multiple_of_eigenvalue_mem s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def intermediate_field_valuation_extension_condition_1 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (H N : is_metric_interpolant K)
  (c : AbsoluteValueExtensionPoint L t → Ω), bilinear_form_condition L Ω B H → (∀ b, c b ≠ 0) → Isn_100 (fun b => -eta_100 (b.1 (c b))) →
  (∀ b V, PolynomialTraceRealization b.1 V → ∀ u, GeneralPosition_1 N V u → algebraMap Ω K (c b) / u ∈ V) →
    mul_volume_ball_le_lintegral_of_circle_average (fun b => -eta_100 (b.1 (c b))) * B H (exi_113 K t) ≤ B H N

def bilinear_form_condition_last_and_sum : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, SymmetricIntersectionLaws L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → is_metric_interpolant K), ArithmeticHypotheses L Ω G e M →
    bilinear_form_condition L Ω B (M (.last _)) ∧ bilinear_form_condition L Ω B (M (.last _) + M (Fin.last r).castSucc)

def archimedean_log_sum_bound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def polynomial_value_valuation_bound : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def valuation_bound_with_constant : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ A A', NormalizedDerivationPair L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (det_linear_evaluations_eq_det_mul_det A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def interpolation_operator (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (AbsoluteValueExtensionPoint L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (GermExpressionBound K (r + 1)) → is_metric_interpolant K → is_metric_interpolant K → is_metric_interpolant K →
      Prop) : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ A A', NormalizedDerivationPair L t x A A' → ∀ r κ ν P G D CompatibleTorsionAction DefinableFormula,
  HomogeneousMonomialCircuit A A' κ ν P G D CompatibleTorsionAction DefinableFormula → p L Ω K t x r ν P G D CompatibleTorsionAction DefinableFormula

def weighted_integral_identity : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ A A', NormalizedDerivationPair L t x A A' → ∀ (r n : ℕ) κ
  (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) CompatibleTorsionAction DefinableFormula, s ≠ 0 →
  HomogeneousMonomialCircuit A A' κ ν P G (exists_multiple_of_eigenvalue_mem s) CompatibleTorsionAction DefinableFormula → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : AbsoluteValueExtensionPoint L t → (Fin n → Ω) → ℝ≥0),
  is_bounded_subspace ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → finite_shift_set_for_dot_product_bound ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), HomogeneousMonomialCircuit A A' κ' ν' P' G' (exists_multiple_of_eigenvalue_mem s + (k : ℚ) • exi_113 K t) CompatibleTorsionAction DefinableFormula

def complex_realization_from_interpolation : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => complex_realization_condition L t x G D

def restricted_valuation_condition_1 : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula =>
  Submodule.span K (G : Set (GermExpressionBound K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (GermExpressionBound K (r + 1)), germ_basis_matrix_condition ε e

def general_position_of_diagonal_entries : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => ∀ ε e m M, germ_basis_matrix_condition ε e → IndicatorDecomposition ν ε m →
  ArithmeticHypotheses L Ω G e M → ∀ b V, PolynomialTraceRealization b.1 V → (∀ u, GeneralPosition_1 (M (.last _) - D) V u ↔ GeneralPosition_1 (CompatibleTorsionAction - DefinableFormula) V u) ∧
    (∀ (i : Fin (r + 1)) u, (GeneralPosition_1 (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (GeneralPosition_1 (DefinableFormula - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, projective_valuation_matrix_condition ν P a ε → (b.1 a = 1 → GeneralPosition_1 DefinableFormula V 1) → ∀ i : Fin r,
      GeneralPosition_1 (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def intermediate_field_valuation_extension_condition : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => ∀ B z, SymmetricIntersectionLaws L t x B → ScaleSeparationBounds_1 L t B D CompatibleTorsionAction DefinableFormula z →
  ∀ ε e M, ε.det ≠ 0 → germ_basis_matrix_condition ε e → ArithmeticHypotheses L Ω G e M →
    B CompatibleTorsionAction (M (.last _) - D) = B CompatibleTorsionAction CompatibleTorsionAction ∧ B (exi_113 K t) (M (.last _) - D) = B (exi_113 K t) CompatibleTorsionAction ∧
    (∀ i : Fin (r + 1), B CompatibleTorsionAction (M i.castSucc - D) = con_101 (Ω := Ω) ν ε i * B (exi_113 K t) CompatibleTorsionAction ∧
      B (exi_113 K t) (M i.castSucc - D) = 0) ∧
    ∀ a, projective_valuation_matrix_condition ν P a ε → (∀ b : AbsoluteValueExtensionPoint L t, b.1 a = 1 → ∀ V, PolynomialTraceRealization b.1 V → GeneralPosition_1 DefinableFormula V 1) →
      B CompatibleTorsionAction CompatibleTorsionAction - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def is_polynomial_degree_bound : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => ∀ B z, SymmetricIntersectionLaws L t x B → ScaleSeparationBounds_1 L t B D CompatibleTorsionAction DefinableFormula z →
  (∀ i, 0 ≤ con_101 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B CompatibleTorsionAction CompatibleTorsionAction ≤ weighted_subspace_height ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (exi_113 K t) CompatibleTorsionAction + 3 * z

def valuation_extension_condition_199 : Prop := NormalLevelSubgroup → ramification_index_bound_1
def valuation_dimension_condition : Prop := NormalLevelSubgroup → is_admissible_prime_weight
def valuation_restriction_of_witt_homogeneity : Prop := NormalLevelSubgroup → degree_valuation_restriction_condition
def valuation_extension_condition_157 : Prop := NormalLevelSubgroup → degree_valuation_restriction_condition → IsSubadditiveDegree
def valuation_extension_condition_179 : Prop := NormalLevelSubgroup → independent_family_height_approximation
def valued_extension_bound_2 : Prop := NormalLevelSubgroup → diagonal_valuation_formula
def valuation_independence_of_coordinate_frame : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → diagonal_valuation_formula → is_valuation_independent
def valued_extension_criterion_1 : Prop := NormalLevelSubgroup → IsSubadditiveDegree → independent_family_height_approximation → is_valuation_independent → valued_subfield_condition_3
def valuation_extension_bound_10 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → exists_nonsingular_matrix
def valued_subfield_condition_20 : Prop := finite_fiber_dedekind_condition
def valuation_extension_condition_182 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → intermediate_field_valuation_extension_condition_1
def valuation_intersection_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → bilinear_form_condition_last_and_sum
def archimedean_log_sum_of_slope_comparison : Prop := archimedean_log_sum_bound
def valued_polynomial_property : Prop := polynomial_value_valuation_bound
def place_restriction_condition_3 : Prop := respects_degree_bound.padic_complex_valuation_condition → archimedean_log_sum_bound → polynomial_value_valuation_bound → valuation_bound_with_constant
def place_extension_condition_5 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → weighted_integral_identity
def valuation_extension_criterion_9 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → valuation_bound_with_constant → complex_realization_from_interpolation
def valuation_field_comparison_11 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → restricted_valuation_condition_1
def valuation_field_approximation : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → general_position_of_diagonal_entries
def intermediate_field_valuation_condition_35 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → diagonal_valuation_formula → intermediate_field_valuation_extension_condition_1 → bilinear_form_condition_last_and_sum → general_position_of_diagonal_entries → intermediate_field_valuation_extension_condition
def shifted_hom_congruence_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → valuation_lifting_condition → valuation_restriction_condition_13 → diagonal_valuation_formula → exists_nonsingular_matrix → complex_realization_from_interpolation → restricted_valuation_condition_1 →
  intermediate_field_valuation_extension_condition → is_polynomial_degree_bound

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
