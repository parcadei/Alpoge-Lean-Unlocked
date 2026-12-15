import P.NumberFieldCoordinateConditions_M94060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def frame_base_change_condition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω), TrivialPolynomialReduction L t →
    2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def analytic_section_principle (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S → Finset S.monodromy_comparison_condition → Prop) : Prop :=
  local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, IntegralModelGeneration X b M P → p L Ω F X b S M P

def local_section_indices (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S →
      Finset S.monodromy_comparison_condition → (S.monodromy_comparison_condition → Fin ρ) → Prop) : Prop :=
  frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) P w io,
    IntegralModelGeneration E.X b.1 M P → InvariantSpanningFamily E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def LocalDivisorSpaces : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, ContainsSpecialLinear_1 X M n G) ∧ (S.filtration_data_of_injective_cast = ∅ → ∀ n ≥ 3, ∃ G, ContainsSpecialLinear_1 X M n G)

def rational_exponent_condition : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.adj_100 β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.finrank_le_sum_local_contributions 0 ((f - f') / M.gen X β)) → ∀ β : S.monodromy_comparison_condition, M.v β.1 (f / M.gen X β) ≤ 1

def has_valuation_lift : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  TrivialPolynomialReduction L t → 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ (X : Frame Ω F) l k, frame_valuation_condition_1 L t X l k → ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S)
    P, IntegralModelGeneration X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.Pol_101 β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def PlaceAveragingData : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c : Ω,
  M.par β * M.par (S.adj_100 β) = algebraMap Ω F c → ∃ y y' : Place_1 Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.valuation_pow_degree_le_of_total_degree_le (M.par β - M.par (S.adj_100 β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.Pol_101 β, (∃ a' ∈ M.Pol_101 β, ∃ a'' ∈ M.Pol_101 β, a = M.par β * a' + M.par (S.adj_100 β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.finrank_le_sum_local_contributions 0 a →
      2 * c * X.exists_residue_specialization y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.adj_100 β)))) = y''.val a

def invariant_spanning_basis_change : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ InvariantSpanningFamily X b M P (fun i => ∑ j, m i j • η j) w io

def FieldPointFunctor : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (Place_1 Ω F),
  (∀ y ∈ D, M.sp y ∉ S.filtration_data_of_injective_cast) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ frame_valuation X 2 b q.1) →
    ∃ c : Place_1 Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def valuation_subring_local_section_condition : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, Fra_100 E M P io f lam

def indexed_configuration : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), CompatibleReductionLift d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.adj_100 β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.finrank_le_sum_local_contributions 0 ((a y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.Pol_101 β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.Pol_101 β ∧ M.gen X β * X.D o ∈ M.Pol_101 β

def exists_frame_translation : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Fra_100 E M P io f lam →
  ∃ c : L, ScaledIntegralLift E b M (t - algebraMap L Ω c) lam

def Span : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalFactors M G → (∀ i, S.d i + 2 < valuation_exponent M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ valuation_admissible_set M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.Pol_101 β ∧ (β ∉ S.filtration_data_of_injective_cast → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.Pol_101 β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.Pol_101 β)

def valuation_extension_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.filtration_data_of_injective_cast, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.monodromy_comparison_condition → F,
  (∀ β, q β = if β ∈ P ∨ S.adj_100 β ∈ P then M.par β + ω * M.par (S.adj_100 β) else 1) →
    CompatibleLocalFactors M q ∧ ∀ i, -(S.val i : ℤ) ≤ valuation_exponent M q i

def frame_at_infinity_condition : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Fra_100 E M P io f lam →
  ∀ n G, ContainsSpecialLinear_1 E.X M n G → ∀ (σ : F) (a a' : S.monodromy_comparison_condition → F), (∀ β, a β ∈ M.Pol_101 β ∧ a' β ∈ M.Pol_101 β ∧
    σ = G β * (a β * (indexed_univariate_polynomial M P β / M.gen E.X β) + a' β * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen E.X (S.adj_100 β)))) →
      ∃ w, ∀ β, PlaneCurveAtInfinity E.X M P lam G β (w, σ) (a β) (a' β)

def exists_admissible_degree : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Fra_100 E M P io f lam →
  ∀ n G, ContainsSpecialLinear_1 E.X M n G → ∀ τ, ∃ d, NormalizedValuedFrame E.X M P τ lam G d

def analytic_section_family_condition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S →
      Finset S.monodromy_comparison_condition → ℕ → Finset (ValuedLinearData Ω F ρ) → Prop) : Prop :=
  local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, Fra_100 E M P io f lam → ContainsSpecialLinear_1 E.X M n G →
    ScaledIntegralLift E b M (t - algebraMap L Ω c) lam → NormalizedValuedFrame E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def small_range_analytic_section_condition : Prop := analytic_section_family_condition fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => SmallRangeSequence E n d

def is_valuation_restriction : Prop := analytic_section_family_condition fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, PolynomialTraceRealization b V → InvariantPairApproximation t E b d V

def valuation_subring_of_trace_realization : Prop := analytic_section_family_condition fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, PolynomialTraceRealization b V → adjoint_mem_span_coordinate_derivatives E d V

def valuation_compatibility_2 : Prop := analytic_section_family_condition fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, submodule_dimension_bound_of_span E.X b M P ξ ≤ y → valuation_comparison_relation E b d (∑ β ∈ P, M.sum_nat_abs_coeff_le β) y

def is_unramified_extension_1 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.filtration_data_of_injective_cast, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.monodromy_comparison_condition → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.adj_100 β ∈ P → G β ≠ 0 ∧ G (S.adj_100 β) / G β ∈ M.Pol_101 β ∧
    (∀ y, M.Over y β → y.valuation_pow_degree_le_of_total_degree_le (G β) = -(n * X.K y)) ∧
    (comparison_valuation_ring M β).valuation q = (comparison_valuation_ring M β).valuation (G β * M.par β ^ k)) →
      sum_eq_zero_of_moments_eq_zero X (fun y => ∑ β ∈ P with M.Over y β, M.sum_nat_abs_coeff_le β / 2) n q ≤ k * ∑ β ∈ P, M.sum_nat_abs_coeff_le β

def valuation_subring_condition : Prop := analytic_section_family_condition fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, Count_1 t E n b d μ 𝒱 (∑ β ∈ P, M.sum_nat_abs_coeff_le β)

def invertible_frame_change : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.exi_103 m).Is L t (fun i => ∑ j, m i j • η j) ξ

def IntegralSymplecticAffineMap : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : AbsoluteValueExtensionPoint L t) d y, Num_100 L t (E.exi_103 m) n b.1 d y → Num_100 L t E n b.1 (d.image (ValuedLinearData.exi_103 m)) y

def finite_variable_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) P n G
  y, IntegralModelGeneration E.X b.1 M P → ContainsSpecialLinear_1 E.X M n G → submodule_dimension_bound_of_span E.X b.1 M P ξ ≤ y → ∃ d, Num_100 L t E n b.1 d y

def valuative_reduction_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → LocalDivisorSpaces
def ring_structure_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → LocalDivisorSpaces → rational_exponent_condition
def intermediate_valuation_extension_2 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → has_valuation_lift
def place_averaging_of_discriminant_error : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → PlaceAveragingData
def intermediate_valuation_restriction_2 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → PlaceAveragingData → invariant_spanning_basis_change
def hypersurface_chart_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → FieldPointFunctor
def intermediate_valuation_independence : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → PlaceAveragingData → FieldPointFunctor → valuation_subring_local_section_condition
def indexed_configuration_of_discriminant_error : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → indexed_configuration
def intermediate_valuation_locality : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → rational_exponent_condition → indexed_configuration → exists_frame_translation
def multivariate_polynomial_condition_11 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → indexed_configuration → Span
def valuation_extension_of_discriminant_error : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → valuation_extension_condition
def intermediate_valuation_finiteness : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → frame_at_infinity_condition
def intermediate_valuation_separation_1 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → LocalDivisorSpaces → Span → valuation_extension_condition → frame_at_infinity_condition → exists_admissible_degree
def intermediate_valuation_generation : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → has_valuation_lift → small_range_analytic_section_condition
def intermediate_valuation_descent : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → has_valuation_lift → is_valuation_restriction
def intermediate_valuation_lifting_1 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → valuation_subring_of_trace_realization
def valuation_compatibility_of_normal_level : Prop := NormalLevelSubgroup → valuation_compatibility_2
def integral_pair_condition : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → is_unramified_extension_1
def intermediate_valuation_specialization : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → has_valuation_lift → is_unramified_extension_1 → valuation_subring_condition
def intermediate_valuation_approximation_1 : Prop := NormalLevelSubgroup → invertible_frame_change
def integral_symplectic_affine_map_of_normal_level : Prop := NormalLevelSubgroup → IntegralSymplecticAffineMap

theorem number_field_polynomial_of_local_data (h1 : invariant_spanning_basis_change) (h2 : valuation_subring_local_section_condition) (h3 : exists_frame_translation) (h4 : exists_admissible_degree) (h5 : small_range_analytic_section_condition)
    (abv_100 : is_valuation_restriction) (h7 : valuation_subring_of_trace_realization) (h_loc_9582 : valuation_compatibility_2) (h_loc_102 : valuation_subring_condition) (hlo_156 : invertible_frame_change) (h_loc_5274 : IntegralSymplecticAffineMap) :
    finite_variable_condition := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hle_121 := hlo_156 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, analytic_section_family_condition p → p L Ω F t ρ r (E.exi_103 m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k h_loc_102
  exact ⟨_, h_loc_5274 L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k abv_100, k h7, (k h_loc_9582).1⟩, _, μ, 𝒱, (k h_loc_9582).2 y hy, hμ⟩⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
