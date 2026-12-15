import P.NaturalScalarFamilyCondition_M50520
import P.MollifySupportAndFderiv_M13943

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure IteratedIdealBounds (A : ConjugateIntegralOrder) {ι κ : Type} [Fintype κ] (p : Ideal (PadicComplexValuation ι)) (d : ℕ) (S : ℕ → κ → PadicComplexValuation ι) (η : (ι → ℂ) → ℝ) (g : PadicComplexValuation ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (map_aeval_eq_zero_of_ker_le p (S 0) ^ d ^ l) (map_aeval_eq_zero_of_ker_le p (S l)) ∧ map_aeval_eq_zero_of_ker_le p (S l) ≤ map_aeval_eq_zero_of_ker_le p (S 0) ^ d ^ l
  ht : ∀ x ∈ period_solution_locus p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def prime_arithmetic_condition : Prop := ∀ (A : ConjugateIntegralOrder) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → PeriodGrowthBounds d) (s : ∀ i, (C i).κ → PadicComplexValuation ι),
  (∀ (τ : ProductFieldAutomorphism) l z k, ev (exists_ring_maps_with_nilpotent_images τ (exists_ring_model_of_product_independence C s l)) z k = ∏ i, (ev (exists_ring_maps_with_nilpotent_images τ (C i).F))^[l] (ev (exists_ring_maps_with_nilpotent_images τ (s i)) z) (k i)) ∧ ∀ p : Ideal (PadicComplexValuation ι), p.IsPrime → power_series_evaluation_condition p C s →
    let η := fun x => ∑ i, transfer_derivation_bounds A (C i) (ev (s i) x); ∃ g c, IteratedIdealBounds A p d (exists_ring_model_of_product_independence C s) η g c ∧ ∀ p' : Ideal (PadicComplexValuation ι), p ≤ p' → g ∉ p' → cont_diff_at_smul_fderiv_apply A p' C s = gen p' ⊓ comap η (𝓝 0)
def number_field_polynomial_estimate_34 : Prop := intermediate_field_continuity → automorphism_height_estimates → period_comparison_family → intermediate_field_continuity_condition_4 → eventual_linear_change_height_criterion → prime_arithmetic_condition → modular_matrix_condition_4 → complex_family_condition
def continuous_measure_bound_1 : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → PadicComplexValuation κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (transfer_invariant_valuation_predicate F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * transfer_invariant_valuation_predicate F d x| ≤ c ∧ transfer_invariant_valuation_predicate F d (ev F x) = d * transfer_invariant_valuation_predicate F d x ∧ ∀ a : ℂ, a ≠ 0 → transfer_invariant_valuation_predicate F d (a • x) = transfer_invariant_valuation_predicate F d x + Real.log ‖a‖
abbrev PolarizedPeriodData (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def indexed_derivation_family_condition (P : ∀ (_ : ConjugateIntegralOrder) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (PadicComplexValuation ι) → ℕ → ℕ → (ℕ → κ → PadicComplexValuation ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : ConjugateIntegralOrder) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (PadicComplexValuation ι)) r d (S : ℕ → κ → PadicComplexValuation ι) η g c, RelationTerm p r → IteratedIdealBounds A p d S η g c → ContainsSpecialLinear_1 p (S 0) → P A p r d S η
def continuous_measure_condition_4 : Prop := indexed_derivation_family_condition fun _ _ _ _ _ p r d S _ => (∀ j, ContainsSpecialLinear_1 p (S j) ∧ ∀ δ, has_hilbert_growth (map_aeval_eq_zero_of_ker_le p (S 0)) r δ → has_hilbert_growth (map_aeval_eq_zero_of_ker_le p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : RootCorootAxioms p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (map_aeval_eq_zero_of_ker_le p (S j) ^ u)
def admissible_level_sets_and_limit_zero : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → PadicComplexValuation ι) (c : ProductFieldAutomorphism → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, bounded_correction_condition.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = weight_lt_of_boundary_bound u b t) ∧ (∀ S T, is_admissible_height_set S → is_admissible_height_set T → is_admissible_height_set (S ∪ T)) ∧ (∀ S T, S ⊆ T → is_admissible_height_set T → is_admissible_height_set S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, is_admissible_height_set {n | δ < a n}) → Tendsto (mul_volume_ball_le_lintegral_of_circle_average · a) atTop (𝓝 0)
def continuous_family_condition_2 : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) (q : κ' → PadicComplexValuation ι) n (τ : ProductFieldAutomorphism), map_aeval_eq_zero_of_ker_le p s ^ (n + 1) ≤ map_aeval_eq_zero_of_ker_le p q * map_aeval_eq_zero_of_ker_le p s ^ n →
    ∃ c : ℝ, ∀ z ∈ period_solution_locus (transport_ideal τ p), ‖ev (exists_ring_maps_with_nilpotent_images τ s) z‖ ≤ c * ‖ev (exists_ring_maps_with_nilpotent_images τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def measure_bound_condition_5 : Prop := indexed_derivation_family_condition fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → has_hilbert_growth (map_aeval_eq_zero_of_ker_le p (S 0)) r δ → ReductionCompatible ν c → ∃ b : ℝ, ∀ l (a : PolarizedPeriodData r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : NatBoundIndex ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ ContainsSpecialLinear_1 p q ∧ (∃ n, map_aeval_eq_zero_of_ker_le p (S l) ^ (n + 1) ≤ map_aeval_eq_zero_of_ker_le p q * map_aeval_eq_zero_of_ker_le p (S l) ^ n) ∧ (∀ τ, measure_valuation_compatibility (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ transport_ideal τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, valued_derivation_condition_1 A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def FourierJacobiConditions {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def measure_continuity_condition_4 : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → FourierJacobiConditions m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def measurable_family_condition_1 : Prop := indexed_derivation_family_condition fun A ι _ _ _ p _ d S _ => (∀ ψ : bounded_correction_condition ι, ∃ c : ℝ, ∀ j η m m', valued_derivation_condition_1 A p (S j) η m → valued_derivation_condition_1 A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : PadicComplexValuation ι, ∃ c : ℝ, ∀ η m (b : ℕ), valued_derivation_condition_1 A p (S 0) η m → (∫ τ, ∫ z, bounded_correction_condition.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def uniform_measure_condition_1 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, weight_lt_of_boundary_bound u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ FourierJacobiConditions (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ FourierJacobiConditions (fun l => m l (a l) ω) μ
def continuous_integral_condition_10 : Prop := uniform_analytic_principle fun ι _ p _ => ∀ (A : ConjugateIntegralOrder) (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) η (m : ℕ → NatBoundIndex ι) (μ : NatBoundIndex ι), ContainsSpecialLinear_1 p s → (∀ l, valued_derivation_condition_1 A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ FourierJacobiConditions (m · τ) (μ τ) ∧ ∀ g ∉ transport_ideal τ p, m 0 τ {z | eval z g = 0} = 0) →
    valued_derivation_condition_1 A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ transport_ideal τ p, μ τ {z | eval z g = 0} = 0
def continuous_measure_condition_16 : Prop := indexed_derivation_family_condition fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, valued_derivation_condition_1 A p (S j) c μ) → ∀ (ψ : bounded_correction_condition ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → PadicComplexValuation ι) (g : PadicComplexValuation ι), g ∉ p ∧ compatible_level_coordinates β (period_solution_locus p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, compatible_level_coordinates β T → (∀ x ∈ T, x ∈ period_solution_locus p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, field_tower_derivation_property_of_uniformity A μ χ ψ x ≤ δ
def measure_comparison_condition_2 : Prop := absolute_value_height_condition → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (PolarizedPeriodData r κ l), (∀ᶠ l in atTop, Fintype.card (PolarizedPeriodData r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, PolarizedPeriodData r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def continuous_measure_family_condition : Prop := intermediate_field_continuity → intermediate_field_continuity_condition_4 → continuous_measure_condition_4 → admissible_level_sets_and_limit_zero → continuous_family_condition_2 → ideal_transport_properties → absolute_value_height_condition → prime_arithmetic_condition → continuous_measure_bound_1 → measure_bound_condition_5 → measurable_family_condition_1 → uniform_measure_condition_1 → continuous_integral_condition_10 → continuous_measure_condition_16 → measure_comparison_condition_2 → SiegelDomainConditions
def measure_comparison_hypothesis : Prop := intermediate_field_continuity → admissible_level_sets_and_limit_zero → padic_complex_absolute_value_hypothesis → intermediate_field_continuity_condition_3
def measure_convergence_condition : Prop := intermediate_field_continuity → automorphism_height_estimates → parametric_polynomial_field_continuity
def minpoly_bound_condition : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → is_admissible_height_set Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, weight_lt_of_boundary_bound u b t z ∂m n ω - ∫ z, weight_lt_of_boundary_bound u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, is_admissible_height_set {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, mul_volume_ball_le_lintegral_of_circle_average (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => mul_volume_ball_le_lintegral_of_circle_average (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def continuous_measure_condition_2 : Prop := intermediate_field_continuity → admissible_level_sets_and_limit_zero → automorphism_height_estimates → weighted_degree_sequence_condition → intermediate_field_continuity_condition_4 → prime_arithmetic_condition → intermediate_field_continuity_condition_3 → continuous_measure_condition_16 → parametric_polynomial_field_continuity → minpoly_bound_condition → theta_locus_cardinality_criterion

def tagged_matrix_family_condition (P : ∀ (_ : ConjugateIntegralOrder) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → PeriodGrowthBounds d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : ConjugateIntegralOrder) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → PeriodGrowthBounds d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y i)) → P A C y
def valuation_extension_condition_9 : Prop := tagged_matrix_family_condition fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → PadicComplexValuation ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  power_series_evaluation_condition (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ x) C s ∧ ((cont_diff_at_smul_fderiv_apply A (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ x) C s).NeBot ↔ projective_point_field_condition A C y)
def bounded_integer_quantification_condition : Prop := uniform_analytic_principle fun ι _ p _ => ∀ A : ConjugateIntegralOrder, ∃ c, ∃ᶠ x in gen p, A.h (ev (vanishing_of_homogeneous_saturation ι) x) ≤ c
def continuous_measure_condition : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (Set.range x ∪ Set.range y) = ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (Set.range x) + ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ x), a ∈ S) → (∃ᶠ b in gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y), b ∈ T) →
    ∃ᶠ z in gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def uniform_measure_bound_2 : Prop := intermediate_field_continuity → automorphism_height_estimates → weighted_degree_sequence_condition → period_comparison_family → local_conjugate_weight_compatibility → eventual_linear_change_height_criterion → continuous_field_condition_1 → intermediate_field_continuity_condition_4 → complex_family_condition → valuation_extension_condition_9 → bounded_integer_quantification_condition → continuous_measure_condition → continuous_extension_condition_2
end Ana_100.A
