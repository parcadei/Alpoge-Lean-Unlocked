import P.NumberFieldPolynomialCondition_M04412
import P.ModelLiftingPrinciples_M26770

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.ArithmeticReduction (AdmissiblePolynomialFamily framed_exponent_bounds_1)
open w_arith.V.EffectiveForm_1 (Bounded_1 projective_coset_condition quot_of_size_height_bound)
open Fintype (card)

def invariant_family_estimate_1 {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    number_field_bound B F ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (b w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (a v) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b →
    bounded_field_coordinates e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def arithmetic_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralPlanePresentation I →
    𝒜.lift_compatibility I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → EffectiveForm_1.FiniteIndexData.invariant_family_polynomial_bounds g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ invariant_family_estimate_1 𝒜 I e (G g) δ C r ρ

def number_field_polynomial_height_condition_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), number_field_bound (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) → M ≠ 0 → log_residue_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ M) ∧ k < p ∧
      witt_polynomial_weight_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def twisted_representation_of_specialization : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded_1 g den → (∀ l, Bounded_1 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def integral_lift_comparison_condition : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded_1 g den → (∀ l, Bounded_1 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def coefficient_condition : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, lie_hom_of_commutator (y i) ≤ Y) →
    L + Y + C * logarithmic_field_height F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * logarithmic_field_height F ∧
      lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

def arithmetic_polynomial_condition_6 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → weighted_witt_fraction_bound p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : parameter_index_type α β μ → witt_vector_ring p,
      witt_polynomial_weight_condition p n 3 k' x (auxiliary_relation_polynomial den num e E mon) (distinguished_sum_index u) (capped_power a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def place_selection_height_inequality : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logarithmic_field_height F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ N * logarithmic_field_height F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + place_selection_height β a b / finrank ℚ F ≤ log_residue_norm U + N * logarithmic_field_height F

def arithmetic_polynomial_condition_11 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → projective_coset_condition g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (AdmissiblePolynomialFamily Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, EffectiveForm_1.FiniteIndexData.admissible_family_condition g' κ) → framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
      number_field_bound (G g') F ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b → bounded_field_coordinates e (r * J) t

def field_coordinate_bound_for_projective_data : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → projective_coset_condition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), number_field_bound (G g') F ≤ ρ * J →
      graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        bounded_field_coordinates e (r * J) t

def number_field_polynomial_condition_4 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.IsIntegralPlanePresentation I → SeparatingFormFamily.integer_mv_polynomial_size_bound E τ → SeparatingFormFamily.TrivialPolynomialReduction 𝒜 M τ ℬ →
    invariant_family_estimate_1 ℬ I e B δ C r ρ → invariant_family_estimate_1 𝒜 I e B δ C r ρ

def number_field_polynomial_degree_condition : Prop := number_field_extension_condition_5 → ∀ G G', EffectiveForm_1.Lift G G' → polynomial_height_bound_5 G → number_field_polynomial_height_condition_2 G'
def polynomial_bound_lift : Prop := bounded_trace_dual_denominator → integral_basis_independence_condition → ∀ G G', EffectiveForm_1.Lift G G' → coefficient_condition G'
def arithmetic_polynomial_condition_of_lift : Prop := GrowthDualityHypotheses → ∀ G G', EffectiveForm_1.Lift G G' → arithmetic_polynomial_condition_6 G'
def polynomial_criterion_of_finite_index_lift : Prop := number_field_extension_condition_5 → model_lifting_polynomial_condition → ∀ G G', EffectiveForm_1.Lift G G' → number_field_polynomial_height_condition_2 G → arithmetic_polynomial_condition_6 G →
  coefficient_condition G → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G → twisted_representation_of_specialization G'
def height_bound_composition : Prop := number_field_extension_condition_5 → ∀ G G', EffectiveForm_1.Lift G G' → EffectiveForm_1.FiniteIndexData.weighted_witt_fraction_bound_transfer G →
  EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G → twisted_representation_of_specialization G → integral_lift_comparison_condition G'
def polynomial_condition_of_effective_lift : Prop := height_inequality_condition → dominating_integral_linear_combination → finite_place_common_denominator → ∀ G G', EffectiveForm_1.Lift G G' → place_selection_height_inequality G'
def polynomial_specialization_condition_4 : Prop := number_field_extension_condition_5 → logarithmic_height_finite_place_condition → ∀ G G', EffectiveForm_1.Lift G G' → integral_lift_comparison_condition G → place_selection_height_inequality G →
  EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_88 G → EffectiveForm_1.FiniteIndexData.specialized_witt_homogeneous_certificate G → quot_of_size_height_bound G → arithmetic_predicate_condition G' (· = 1)
def number_field_polynomial_condition_21 : Prop := number_field_extension_condition_5 → number_field_polynomial_condition_4 → ∀ G G', EffectiveForm_1.Lift G G' → EffectiveForm_1.FiniteIndexData.exists_bounded_small_polynomial G →
  EffectiveForm_1.FiniteIndexData.bounded_invariant_family_reduction G → EffectiveForm_1.FiniteIndexData.bounded_weight_etale_chart G → arithmetic_predicate_condition G (· = 1) →
  arithmetic_predicate_condition G' fun _ => True
def lift_polynomial_constraints : Prop := number_field_extension_condition_5 → ∀ G G', EffectiveForm_1.Lift G G' → EffectiveForm_1.FiniteIndexData.bounded_weight_chart_transfer G →
  EffectiveForm_1.FiniteIndexData.nested_polynomial_quotient_condition G → EffectiveForm_1.FiniteIndexData.number_field_polynomial_bound_1 G → (arithmetic_predicate_condition G fun _ => True) → arithmetic_polynomial_condition_11 G'
def number_field_polynomial_coefficient_condition : Prop := number_field_extension_condition_5 → archimedean_bound_4 → ∀ G G', EffectiveForm_1.Lift G G' → EffectiveForm_1.FiniteIndexData.arithmetic_vanishing_condition_2 G →
  arithmetic_polynomial_condition_11 G → field_coordinate_bound_for_projective_data G'

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
