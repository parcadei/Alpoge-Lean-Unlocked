import P.HomCongruenceOfTraceNondegenerate_M54382
import P.PlaceSelectionHeightInequality_M18404
import P.HomCongruenceOfTraceNondegenerate_M55066

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound StableLiftFamily)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def number_field_polynomial_threshold_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * number_field_bound (G y) F ≤ J →
    arithmetic_polynomial_bound_condition_1 F ι κ n s k ((k + 2) ^ G y) J

def exists_weighted_witt_specialization : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), number_field_bound (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) → M ≠ 0 → log_residue_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ M) ∧ k < p ∧
      witt_polynomial_weight_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def number_field_coefficient_condition : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded_1 g den →
  (∀ l, Bounded_1 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def number_field_vanishing_condition_1 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded_1 g den →
  (∀ l, Bounded_1 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def number_field_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.IsIntegralPlanePresentation I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, graded_configuration_bound I c → witt_family_condition 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveForm_1.FiniteIndexData.invariant_family_polynomial_bounds g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ExplicitInequalities_1.invariant_family_estimate_1 𝒜 I e (G g) δ C r ρ

def number_field_polynomial_size_condition_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ProjectiveImageCriterion γ s Φ Unit) I (𝒞 : LaurentExponentData Φ η ψ ζ) (n g Q : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 𝒞.Pol_100 g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, graded_configuration_bound I c → witt_evaluation_witness_condition 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * number_field_bound (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → graded_configuration_bound I c →
    local_taylor_congruence.DifferentialGenericPoint 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.eval2_pderiv_sum_smul_map v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.eval2_pderiv_sum_smul_map v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁ → bounded_field_coordinates (G g) (J / (Q + 1)) t

def uniform_lie_factor_polynomial_bounds : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  LieFactorIsomorphism.uniform_number_field_estimate (fun F _ _ ι κ _ _ => arithmetic_polynomial_bound_condition_1 F ι κ) (LieFactorIsomorphism.polynomial_height_bound_2 n) n b (LieFactorIsomorphism.polynomial_degree_bound_sequence n b)

def bihomogeneous_arithmetic_polynomial_condition : Prop := uniform_lie_factor_polynomial_bounds → IntegralMatrixWitness number_field_polynomial_threshold_bound
def growth_bound_lift_1 : Prop := IntegralMatrixWitness ExplicitInequalities_1.coefficient_condition ∧ IntegralMatrixWitness ExplicitInequalities_1.arithmetic_polynomial_condition_6 ∧ IntegralMatrixWitness ExplicitInequalities_1.place_selection_height_inequality
def bihomogeneous_number_field_polynomial_condition : Prop := number_field_extension_condition_5 → ∀ a G G', SiegelGeneratorStep a G G' → number_field_polynomial_threshold_bound G → exists_weighted_witt_specialization G'
def number_field_polynomial_complexity_condition : Prop := number_field_extension_condition_5 → model_lifting_polynomial_condition → ∀ a G G', SiegelGeneratorStep a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  exists_weighted_witt_specialization G → ExplicitInequalities_1.arithmetic_polynomial_condition_6 G → ExplicitInequalities_1.coefficient_condition G → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G → number_field_coefficient_condition a G'
def prime_bound_of_siegel_step_1 : Prop := number_field_extension_condition_5 → ∀ a G G', SiegelGeneratorStep a G G' → EffectiveForm_1.FiniteIndexData.weighted_witt_fraction_bound_transfer G →
  EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G → number_field_coefficient_condition a G → number_field_vanishing_condition_1 a G'
def bihomogeneous_height_condition : Prop := number_field_extension_condition_5 → logarithmic_height_finite_place_condition → ∀ a G G', SiegelGeneratorStep a G G' → number_field_vanishing_condition_1 a G →
  ExplicitInequalities_1.place_selection_height_inequality G → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_88 G → integral_matrix_number_field_condition G → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G → quot_of_size_height_bound G →
  number_field_predicate_condition a G' (· = 1)
def bihomogeneous_arithmetic_polynomial_condition_1 : Prop := number_field_extension_condition_5 → ExplicitInequalities_1.number_field_polynomial_condition_4 → ∀ a G G', SiegelGeneratorStep a G G' → EffectiveForm_1.FiniteIndexData.exists_bounded_small_polynomial G →
  EffectiveForm_1.FiniteIndexData.bounded_invariant_family_reduction G → number_field_condition_2 a G → number_field_predicate_condition a G (· = 1) → number_field_predicate_condition a G' fun _ => True
def arithmetic_polynomial_condition_2 : Prop := number_field_extension_condition_5 → ArithmeticReduction.etale_chart_absolute_value_condition → ∀ a G G', SiegelGeneratorStep a G G' → number_field_polynomial_condition_60 a G →
  computability_condition_1 G → (number_field_predicate_condition a G fun _ => True) → number_field_polynomial_size_condition_2 a G'

structure BihomogeneousComplexityBounds : Prop where
  curve_equation_bounds : bihomogeneous_arithmetic_polynomial_condition
  field : growth_bound_lift_1
  wide : bihomogeneous_number_field_polynomial_condition
  model_lifting_principles_1 : number_field_polynomial_complexity_condition
  bounded_representation_of_valuation_tests : prime_bound_of_siegel_step_1
  exists_bounded_rational_representation : bihomogeneous_height_condition
  cover : bihomogeneous_arithmetic_polynomial_condition_1
  formula : arithmetic_polynomial_condition_2

variable {a} in
theorem effective_coset_estimate (s : BihomogeneousComplexityBounds) (curve_equation_bounds : uniform_lie_factor_polynomial_bounds) (local_log_height : number_field_extension_condition_5) (cancel : model_lifting_polynomial_condition)
    (denominator : logarithmic_height_finite_place_condition) (lifts : ExplicitInequalities_1.number_field_polynomial_condition_4) (sizes : ArithmeticReduction.etale_chart_absolute_value_condition) (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds)
    (finrank_span_aeval_le : number_field_polynomial_condition_68) (height : IntegralMatrixWitness quot_of_size_height_bound) (exi_118 : IntegralMatrixWitness EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26)
    (witt_bound_of_growth_duality : IntegralMatrixWitness EffectiveForm_1.FiniteIndexData.weighted_witt_fraction_bound_transfer) (presentation_relation : IntegralMatrixWitness EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_88) (input : IntegralMatrixWitness integral_matrix_number_field_condition)
    (weights : IntegralMatrixWitness EffectiveForm_1.FiniteIndexData.exists_bounded_small_polynomial) (base : IntegralMatrixWitness EffectiveForm_1.FiniteIndexData.bounded_invariant_family_reduction) (cover : IntegralMatrixWitness computability_condition_1)
    (submodule_descent : number_field_condition_2 a (hom_congruence_of_trace_nondegenerate a 5)) (family : number_field_polynomial_condition_60 a (hom_congruence_of_trace_nondegenerate a 6)) :
    StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a) := by
  have up : ∀ i, SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) (hom_congruence_of_trace_nondegenerate a (i + 1)) := fun _ => siegel_generator_step_of_iterate_gap exists_bihomogeneous_coordinates (Nat.lt_succ_self _)
  have leaf : ∀ {P}, IntegralMatrixWitness P → ∀ j, P (hom_congruence_of_trace_nondegenerate a (j + 1)) := fun h j => h a _ _ (siegel_generator_step_of_iterate_gap exists_bihomogeneous_coordinates j.succ_pos)
  have scaled_span_pow_mul_mem : ∀ b Q, hom_congruence_of_trace_nondegenerate a 2 (b + Q) ≤ (Q + 2) ^ hom_congruence_of_trace_nondegenerate a 2 b := fun b Q => by
    have := finrank_span_aeval_le a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.model_lifting_principles_1 local_log_height cancel a _ _ (up 2) scaled_span_pow_mul_mem
    (s.wide local_log_height a _ _ (up 1) (leaf (s.curve_equation_bounds curve_equation_bounds) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf exi_118 1)
  have bounded_relation_complexity_of_section_coordinate := s.exists_bounded_rational_representation local_log_height denominator a _ _ (up 4) (s.bounded_representation_of_valuation_tests local_log_height a _ _ (up 3) (leaf witt_bound_of_growth_duality 2) (leaf exi_118 2) st)
    (leaf s.field.2.2 3) (leaf presentation_relation 3) (leaf input 3) (leaf exi_118 3) (leaf height 3)
  exact fun _ h => s.formula local_log_height sizes a _ _ (siegel_generator_step_of_le exists_bihomogeneous_coordinates h) family (leaf cover 5)
    (s.cover local_log_height lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) submodule_descent bounded_relation_complexity_of_section_coordinate)

end w_arith.RelativeForm_1
