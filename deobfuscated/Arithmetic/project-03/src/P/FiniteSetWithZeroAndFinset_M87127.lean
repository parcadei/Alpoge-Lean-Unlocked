module
public import P.SeparatingFormFamily_M49046
public import P.DegreeHeightCondition_M54094

@[expose] public section

noncomputable section
namespace Corollaries_1.ArithmeticBasis_1
open Finset NumberField IsDedekindDomain Height Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

def directional_valuation_estimate (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → Bounded_1 g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (Exceptional_1 (G g) fun o : Option (Fin k) => o.elim s t) ∨
        height_approximation_condition_1 s a t (number_field_tuple_height s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def FiniteSetWithZeroAndFinset (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional_1 e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional_1 e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, Bounded_1 (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def arithmetic_growth_condition_11 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, Bounded_1 e f → f ∈ T

def UniformBoxBounds : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, log_residue_norm p ≤ 2 * logHeight₁ x) ∧
  ∀ (disjoint_average_norm_dist_bounds : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).Γ,
    logHeight₁ u ≤ (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).size u

def dedekind_arithmetic_condition_30 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def nat_function_growth_condition (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def arithmetic_finiteness_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (disjoint_average_norm_dist_bounds : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).Γ) → height_approximation_condition_1 s (σ * disjoint_average_norm_dist_bounds σ) (fun j => u j / σ) E →
    ∑ j, (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).operator_family_lipschitz_bound S σ (u j) ≤
      E + ∑ p ∈ S, (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).w p + 2 * (logHeight₁ σ + logHeight₁ (disjoint_average_norm_dist_bounds σ) + logHeight₁ s)

def arithmetic_uniformity_condition : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (disjoint_average_norm_dist_bounds : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * disjoint_average_norm_dist_bounds (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (disjoint_average_norm_dist_bounds σ) ≤ 4 * q * V ∧ logHeight₁ (σ * disjoint_average_norm_dist_bounds σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * disjoint_average_norm_dist_bounds σ - 1) ≤ 8 * q * V

def arithmetic_size_bound_3 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (disjoint_average_norm_dist_bounds : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (weighted_valuations_of_primes disjoint_average_norm_dist_bounds Q).subgroup_growth_condition q (G q)

def integer_pair_condition (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def integral_point_condition : Prop := ∀ S, frequency_independence S → integer_pair_condition S

def intermediate_field_embeds_complex : Prop := ∀ S, integer_pair_condition S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (disjoint_average_norm_dist_bounds : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * disjoint_average_norm_dist_bounds (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def HeightTransfer_1 : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → derivation_scalar_integrality (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → lattice_weight_sum l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def dedekind_estimate_condition : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), plane_curve_coordinates 2 (finite_fourier_sum S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, plane_curve_coordinates (2 * l) (finite_fourier_sum S a) ≤ lattice_weight_sum l S fun ξ => ‖a ξ‖

def rational_point_condition_1 : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, theta_product_generator_1 f ξ = 0) →
    f = finite_fourier_sum S (theta_product_generator_1 f)

def arithmetic_height_condition_16 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def arithmetic_effectivity_condition : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, frequency_independence S ∧ ∀ ξ ∉ S, theta_product_generator_1 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def directional_estimate_of_valuation_lifting : Prop := bombieri_lang_height_conjecture_1 → ∀ G, degree_height_bound_condition G G → directional_valuation_estimate G
def dedekind_arithmetic_condition_10 : Prop := iterate_and_jump_growth_laws → ∀ G, Num_100 G → arithmetic_growth_condition_11 G^[5]
def global_height_condition_1 : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → ∀ G, Num_100 G → arithmetic_growth_condition_11 G^[5] → FiniteSetWithZeroAndFinset G^[9]
def dedekind_local_condition_14 : Prop := iterate_and_jump_growth_laws → ∀ G, Num_100 G → nat_function_growth_condition G^[9]
def dedekind_global_condition_5 : Prop := UniformBoxBounds → arithmetic_finiteness_condition
def dedekind_height_condition_4 : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → UniformBoxBounds → dedekind_arithmetic_condition_30 → arithmetic_finiteness_condition → arithmetic_uniformity_condition →
  ∀ G, Num_100 G → directional_valuation_estimate G → FiniteSetWithZeroAndFinset G^[9] → nat_function_growth_condition G^[9] → arithmetic_size_bound_3 G^[50]
def dedekind_approximation_condition_1 : Prop := iterate_and_jump_growth_laws → UniformBoxBounds → integral_point_condition → intermediate_field_embeds_complex → HeightTransfer_1 → PadicPointProximity →
  ∀ G, Num_100 G → arithmetic_size_bound_3 G^[50] → uniform_independence_bound_1 G^[90]
def dedekind_prime_condition_35 : Prop := dedekind_estimate_condition → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → uniform_independence_bound_1 K → finite_independence_bound_1 K'
def dedekind_valuation_condition_8 : Prop := arithmetic_height_condition_16 → arithmetic_effectivity_condition
def dedekind_lifting_condition_1 : Prop := dedekind_estimate_condition → rational_point_condition_1 → arithmetic_effectivity_condition → ∀ K, finite_independence_bound_1 K → linear_independence_bound_1 K

structure ModelLiftingPrinciples : Prop where
  structural_condition_14 : DifferentialExactnessHypotheses
  finite_group_subset_condition : finite_distribution_condition
  square : FrameFields
  finite_set_cardinality_condition : finite_family_condition_42
  box_approximation_bound : finite_counting_condition_1
  finite_set_bound : finite_support_condition_2
  cover : SeparatingFormFamily
  nonneg_of_nonneg_on_cuts : analytic_sequence_condition
  exists_equal_valuation_of_sum_eq_zero : invariant_family_cardinality_condition
  finite_set_condition_9 : finite_partition_condition_1
  finite_model_bound : finite_information_condition
  finite_index_bound_4 : finite_product_condition_1
  prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15
  finite_family_estimate_5 : finite_sum_condition_4
  finite_set_comparison : finite_cardinality_condition_6
  finite_level_bound : finite_selection_condition
  finite_support_bound_1 : finite_cover_condition
  finite_rank_estimate : finite_uniform_bound
  deg_101 : RankLevelSizeBounds
  intermediate_field_lift : vojta_condition
  valued_field_condition_holds_1 : padic_proximity_of_siegel_hypotheses
  valuation_restriction_holds : directional_estimate_of_valuation_lifting
  prime_power_window_iterate_1 : dedekind_arithmetic_condition_10
  finite_ball_of_height : global_height_condition_1
  uniform_box_bounds_1 : UniformBoxBounds
  quadratic_discriminant_bound : dedekind_arithmetic_condition_30
  iterated_window_estimate : dedekind_local_condition_14
  height_one_of_box_bounds : dedekind_global_condition_5
  quadratic_family_bound : arithmetic_uniformity_condition
  height_transfer_of_box_bounds : dedekind_height_condition_4
  finite_set_of_independence : integral_point_condition
  embed : intermediate_field_embeds_complex
  transfer : HeightTransfer_1
  window_bound_of_proximity : dedekind_approximation_condition_1
  finset_condition : dedekind_estimate_condition
  bound_of_strict_majorant : dedekind_prime_condition_35
  finite_fourier_reconstruction : rational_point_condition_1
  period_integral_identity : arithmetic_height_condition_16
  lattice_estimate_of_period_integral : dedekind_valuation_condition_8
  lattice_bound_of_fourier : dedekind_lifting_condition_1

theorem ModelLiftingPrinciples.differential_family_estimate (s : ModelLiftingPrinciples) : PadicPointProximity :=
  have d := s.finite_set_cardinality_condition s.square
  s.valued_field_condition_holds_1 s.finite_group_subset_condition (s.intermediate_field_lift s.structural_condition_14 d (s.finite_set_bound s.box_approximation_bound) s.cover s.nonneg_of_nonneg_on_cuts s.deg_101
    (s.finite_rank_estimate (s.finite_support_bound_1 s.structural_condition_14 d (s.finite_level_bound (s.prime_absolute_value_condition_holds_1 s.finite_model_bound (s.finite_index_bound_4 s.exists_equal_valuation_of_sum_eq_zero))
      (s.finite_family_estimate_5 s.structural_condition_14) (s.finite_set_comparison s.structural_condition_14 d (s.finite_set_condition_9 s.exists_equal_valuation_of_sum_eq_zero))))))

theorem ModelLiftingPrinciples.independence_bounds_of_model_lifting_jump (s : ModelLiftingPrinciples) (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (sizes : bombieri_lang_height_conjecture_1) {G : ℕ → ℕ} (h : Num_100 G)
    (frames : degree_height_bound_condition G G) :
    uniform_independence_bound_1 (jump_1 G) ∧ finite_independence_bound_1 (jump_1 G) ∧ linear_independence_bound_1 (jump_1 G) := by
  have lattice_weight_sum := s.window_bound_of_proximity exists_bihomogeneous_coordinates s.uniform_box_bounds_1 s.finite_set_of_independence s.embed s.transfer s.differential_family_estimate G h
    (s.height_transfer_of_box_bounds exists_bihomogeneous_coordinates sizes s.uniform_box_bounds_1 s.quadratic_discriminant_bound (s.height_one_of_box_bounds s.uniform_box_bounds_1) s.quadratic_family_bound G h
      (s.valuation_restriction_holds sizes G frames) (s.finite_ball_of_height exists_bihomogeneous_coordinates sizes G h (s.prime_power_window_iterate_1 exists_bihomogeneous_coordinates G h))
      (s.iterated_window_estimate exists_bihomogeneous_coordinates G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := exists_bihomogeneous_coordinates G h
  have hlt : ∀ l, G^[90] l < jump_1 G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ jump_1 G l := le 1 (by norm_num) l
  have moment := s.bound_of_strict_majorant s.finset_condition _ _ hlt lattice_weight_sum
  refine ⟨fun l S hS b hb => (lattice_weight_sum l S hS b hb).trans ?_, moment,
    s.lattice_bound_of_fourier s.finset_condition s.finite_fourier_reconstruction (s.lattice_estimate_of_period_integral s.period_integral_identity) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end Corollaries_1.ArithmeticBasis_1
