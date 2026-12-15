module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800
public import P.FiniteSetWithZeroAndFinset_M87127

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain Module w_arith.V.EffectiveForm_1 Height
open scoped Pointwise Classical

def number_field_arithmetic_condition_2 : Prop := ∀ {Ω α β γ : Type} (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.adic_lifting_property →
  0 ≤ μ.joint_information X Y ∧ μ.joint_information X Y ≤ μ.exists_uniform_residue_bound X ∧ μ.exists_uniform_residue_bound X ≤ Real.log #(μ.supp.image X) ∧
  (μ.observable_dependence Z Y → μ.joint_information X Z ≤ μ.joint_information X Y) ∧ (μ.observable_dependence Y X → μ.joint_information X Y = 0) ∧
  μ.joint_information (fun ω => (X ω, Z ω)) Y = μ.joint_information Z Y + μ.joint_information X (fun ω => (Y ω, Z ω))

def real_parameter_pair_condition (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.adic_lifting_property → μ₂.adic_lifting_property →
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) W ≤ ε * (μ₁.joint_information x al + μ₂.joint_information y be)

def dedekind_ideal_condition_20 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ real_parameter_pair_condition ε κ

def joint_information_small_input_bound : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : AdicLiftingConditions Ω₁)
  (μ₂ : AdicLiftingConditions Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.adic_lifting_property → μ₂.adic_lifting_property →
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.joint_information x al + μ₂.joint_information y be < Real.exp (-21 / ε) →
  (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) W ≤ ε * (μ₁.joint_information x al + μ₂.joint_information y be)

def joint_information_sqrt_error_bound : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : AdicLiftingConditions Ω₁)
  (μ₂ : AdicLiftingConditions Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.adic_lifting_property → μ₂.adic_lifting_property →
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.joint_information x al + μ₂.joint_information y be)

def dedekind_iteration_condition_1 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.adic_lifting_property → μ₂.adic_lifting_property →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.analytic_component_size (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.analytic_component_size fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.analytic_component_size (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.analytic_component_size fun ω => mu ω = l) →
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.adic_integral (fun ω => |(X ω : ℝ)|) + μ₂.adic_integral (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def prediction_mass_lower_bound : Prop := ∀ {Ω α β : Type} (μ : AdicLiftingConditions Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.adic_lifting_property →
  0 < γ → μ.joint_information T V ≤ K → γ ≤ μ.analytic_component_size E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.analytic_component_size fun ω => E ω ∧ T ω = τ (V ω)

def dedekind_norm_condition_15 : Prop := number_field_arithmetic_condition_2 → joint_information_small_input_bound
def dedekind_prime_condition_10 : Prop := number_field_arithmetic_condition_2 → joint_information_sqrt_error_bound
def prime_support_condition_3 : Prop := joint_information_small_input_bound → joint_information_sqrt_error_bound → dedekind_ideal_condition_20
def ideal_norm_condition_14 : Prop := number_field_arithmetic_condition_2 → dedekind_iteration_condition_1
def dedekind_factorization_condition_3 : Prop := number_field_arithmetic_condition_2 → prediction_mass_lower_bound

def phase_index_set (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def dyadic_scale_and_exception_count_bounds : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((phase_index_set X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((phase_index_set X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (phase_index_set X₂ ν₂ θ (a * c)) (phase_index_set X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def zmod_finset_condition : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => Quotient.mk (embedding_norm_bound_of_galois_bounds K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def residue_set_of_interpolation_and_comparison : Prop := number_field_arithmetic_condition_2 → dyadic_scale_and_exception_count_bounds → zmod_finset_condition

namespace RationalShadowApproximation
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def exists_nonzero_generators_with_one (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_arg_12807 : Setoid K) : RationalShadowApproximation K := ⟨A, n₀, ⊤, h_arg_12807, Setoid.comap Prod.snd h_arg_12807⟩

def rational_shadow_condition_1 (σ : RationalShadowApproximation K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', exists_surjective_residue_map_1 P σ.n a = exists_surjective_residue_map_1 P σ.n a' → a = a'

def shadow_radius_condition (σ : RationalShadowApproximation K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.reindex_sum_matrix C ω.1 ω.2.2 < R₀)

end RationalShadowApproximation

def dedekind_uniformity_condition : Prop := number_field_arithmetic_condition_2 → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : RationalShadowApproximation K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.theta_value_entry_nonvanishing P A C →
  ∃ L : Finset (RationalShadowApproximation K), (∀ τ ∈ L, τ.theta_value_entry_nonvanishing P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.approximation_threshold P A B C ε κ R₀ ∨ τ.rational_shadow_condition_1 P ∨ τ.shadow_radius_condition B C R₀)) ∧
    (L : Set (RationalShadowApproximation K)).PairwiseDisjoint RationalShadowApproximation.A' ∧ L.biUnion RationalShadowApproximation.A' = σ₀.A' ∧
    σ₀.local_log_height P B C - ε * σ₀.wedge_derivative_formula P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.local_log_height P B C

def Count_1 : Prop := number_field_arithmetic_condition_2 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (h_arg_12807 : Setoid K) (L : Finset (RationalShadowApproximation K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => Quotient.mk h_arg_12807 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, exists_surjective_residue_map_1 P n₀ a = exists_surjective_residue_map_1 P n₀ a') →
  (∀ τ ∈ L, τ.theta_value_entry_nonvanishing P A C ∧ τ.mu ≤ h_arg_12807 ∧ (τ.rational_shadow_condition_1 P ∨ τ.shadow_radius_condition B C R₀)) →
  (L : Set (RationalShadowApproximation K)).PairwiseDisjoint RationalShadowApproximation.A' → L.biUnion RationalShadowApproximation.A' = A →
  (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).local_log_height P B C - η / 70 * (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).wedge_derivative_formula P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.local_log_height P B C → False

def exists_rational_shadow_of_small_sum_product : Prop := number_field_arithmetic_condition_2 → dedekind_uniformity_condition → Count_1 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (h_arg_12807 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_pow_degree_le_of_total_degree_le q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => Quotient.mk h_arg_12807 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : RationalShadowApproximation K, σ.mu ≤ h_arg_12807 ∧ σ.approximation_threshold P A B C (η / 70) κ R₀

namespace RationalShadowApproximation
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : RationalShadowApproximation K)

def exceptional_prime_set : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → valuation_pow_degree_le_of_total_degree_le q a = valuation_pow_degree_le_of_total_degree_le q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → valuation_pow_degree_le_of_total_degree_le q c = valuation_pow_degree_le_of_total_degree_le q c')

def differential_lie_comparison_sigma (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def prime_approximation_condition_1 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.exists_computable_theta_level B C).adic_integral (fun ω => |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex σ.differential_lie_comparison_sigma).analytic_component_size fun p => (Δ : ℤ) ≤ |valuation_pow_degree_le_of_total_degree_le q p.1.2.2 - valuation_pow_degree_le_of_total_degree_le q p.2.2.2|

def prime_weight_error (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex σ.differential_lie_comparison_sigma).analytic_component_size fun p => R₀ ≤ σ.reindex_sum_matrix C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2.2.2 / p.1.2.2 - 1))

end RationalShadowApproximation

def dedekind_residue_condition_7 : Prop := number_field_arithmetic_condition_2 → dedekind_iteration_condition_1 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_pow_degree_le_of_total_degree_le q x = 0) → σ.approximation_threshold P A B C ε κ R₀ →
    ∀ q ∈ σ.exceptional_prime_set P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁

def uniform_positive_lower_bound : Prop := number_field_arithmetic_condition_2 → prediction_mass_lower_bound → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → real_parameter_pair_condition ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_pow_degree_le_of_total_degree_le q x = 0) → σ.approximation_threshold P A B C ε κ R₀ →
    ∀ q ∈ σ.exceptional_prime_set P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁ → κ₃ ≤ σ.prime_weight_error B C q Δ R₀

def uniform_ideal_estimate_of_prime_approximation : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_pow_degree_le_of_total_degree_le q x = 0) → σ.mu ≤ embedding_norm_bound_of_galois_bounds K →
  σ.approximation_threshold P A B C ε κ R₀ →
  (∀ q ∈ σ.exceptional_prime_set P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.prime_weight_error B C q Δ R₀) →
  uniform_ideal_estimate K κ₃ K₁ R₀

def dedekind_height_bound_4 : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  real_parameter_pair_condition ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_pow_degree_le_of_total_degree_le q x = 0) → σ.mu ≤ embedding_norm_bound_of_galois_bounds K →
    σ.approximation_threshold P A B C ε κ R₀ → uniform_ideal_estimate K κ₃ K₁ R₀

def valuation_exclusion_condition : Prop := number_field_arithmetic_condition_2 → dedekind_iteration_condition_1 → prediction_mass_lower_bound → dedekind_residue_condition_7 → uniform_positive_lower_bound → uniform_ideal_estimate_of_prime_approximation → dedekind_height_bound_4

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → uniform_ideal_estimate K κ K₁ R₀

def valuation_extension_condition_5 : Prop := number_field_arithmetic_condition_2 → dedekind_ideal_condition_20 → dedekind_iteration_condition_1 → prediction_mass_lower_bound → zmod_finset_condition → exists_rational_shadow_of_small_sum_product → dedekind_uniformity_condition → Count_1 → dedekind_height_bound_4 →
  Core

def root_difference_ratio_height_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q c = valuation_pow_degree_le_of_total_degree_le q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    affineHeight_1 (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(valuation_pow_degree_le_of_total_degree_le q c' : ℝ) - valuation_pow_degree_le_of_total_degree_le q c| * log_residue_norm q) / finrank ℚ K

def dedekind_field_condition : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight_1 x ≤ H) → #U ≤ M

def exceptional_grid_density : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => Exceptional_1 e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def dedekind_growth_condition (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ Exceptional_1 (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, valuation_pow_degree_le_of_total_degree_le p s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) : ℝ) * log_residue_norm p ≤ ∑ p ∈ Q, log_residue_norm p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def prime_valuation_condition_7 : Prop := bombieri_lang_height_conjecture_1 → ∀ G, Corollaries_1.ArithmeticBasis_1.directional_valuation_estimate G → dedekind_growth_condition G

def analytic_pointwise_lower_bound : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight_1 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def homogeneous_test_restricted_valuation_condition : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', affineHeight_1 (φ x) = affineHeight_1 x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, log_residue_norm p) / finrank ℚ K' ≤ ∑ q ∈ S, log_residue_norm q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (valuation_pow_degree_le_of_total_degree_le q (φ x)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (valuation_pow_degree_le_of_total_degree_le p x) : ℝ) * log_residue_norm p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q (φ x) = 0) → ∀ p ∉ Q, valuation_pow_degree_le_of_total_degree_le p x = 0

def exists_number_field_generated_by_tuple : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def dedekind_uniform_estimate_1 : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le q (u j) = 0) → affineHeight_1 s ≤ T → (∀ j, affineHeight_1 (u j) ≤ T) →
    ¬ Exceptional_1 e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤
        ∑ q ∈ S, log_residue_norm q + a * T + ε * ∑ j, affineHeight_1 (u j) + C₁

def prime_window_condition_1 : Prop := bombieri_lang_height_conjecture_1 → analytic_pointwise_lower_bound → homogeneous_test_restricted_valuation_condition → exists_number_field_generated_by_tuple → ∀ G : ℕ → ℕ, dedekind_growth_condition G → dedekind_uniform_estimate_1

def uniform_sum_product_exclusion : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ uniform_ideal_estimate K κ K₁ R₀

def shifted_hom_congruence_condition : Prop := root_difference_ratio_height_bound → dedekind_field_condition → exceptional_grid_density → dedekind_uniform_estimate_1 → uniform_sum_product_exclusion

def sum_product_condition : Prop := SumProduct_1 → erdos_szemeredi_condition_3

structure ModelLiftingPrinciples : Prop where
  dedekind_field_condition_holds_3 : number_field_arithmetic_condition_2
  finite_log_sum_bound_1 : dedekind_norm_condition_15
  dedekind_prime_condition_holds_1 : dedekind_prime_condition_10
  dedekind_domain_condition_10 : prime_support_condition_3
  dedekind_approximation_condition_3 : ideal_norm_condition_14
  dedekind_estimate_2 : dedekind_factorization_condition_3
  complex_log_sum_property : dyadic_scale_and_exception_count_bounds
  integer_submodule_bound : residue_set_of_interpolation_and_comparison
  number_field_height_one_property : dedekind_uniformity_condition
  count : Count_1
  height_one_ideal_criterion : exists_rational_shadow_of_small_sum_product
  height_one_prime_condition_6 : dedekind_residue_condition_7
  dedekind_domain_data_2 : uniform_positive_lower_bound
  height_one_prime_relation : uniform_ideal_estimate_of_prime_approximation
  dedekind_ideal_condition_76 : valuation_exclusion_condition
  core_of_filtered_valuation_hypotheses : valuation_extension_condition_5
  number_field_abs_condition_holds_1 : root_difference_ratio_height_bound
  finite_normalized_quadruples_of_height_le : dedekind_field_condition
  mv_polynomial_identity_1 : exceptional_grid_density
  prime_valuation_condition_holds_3 : prime_valuation_condition_7
  integer_polynomial_height_1 : analytic_pointwise_lower_bound
  descend : homogeneous_test_restricted_valuation_condition
  number_field_intermediate_field_property_1 : exists_number_field_generated_by_tuple
  dedekind_prime_condition_6 : prime_window_condition_1
  polynomial_substitution_condition_holds_4 : shifted_hom_congruence_condition
  dedekind_norm_condition_6 : sum_product_condition

theorem ModelLiftingPrinciples.exists_quartic_duplication_matrix (s : ModelLiftingPrinciples) : Core :=
  s.core_of_filtered_valuation_hypotheses s.dedekind_field_condition_holds_3 (s.dedekind_domain_condition_10 (s.finite_log_sum_bound_1 s.dedekind_field_condition_holds_3) (s.dedekind_prime_condition_holds_1 s.dedekind_field_condition_holds_3))
    (s.dedekind_approximation_condition_3 s.dedekind_field_condition_holds_3) (s.dedekind_estimate_2 s.dedekind_field_condition_holds_3) (s.integer_submodule_bound s.dedekind_field_condition_holds_3 s.complex_log_sum_property) s.height_one_ideal_criterion
    s.number_field_height_one_property s.count
    (s.dedekind_ideal_condition_76 s.dedekind_field_condition_holds_3 (s.dedekind_approximation_condition_3 s.dedekind_field_condition_holds_3) (s.dedekind_estimate_2 s.dedekind_field_condition_holds_3) s.height_one_prime_condition_6 s.dedekind_domain_data_2 s.height_one_prime_relation)

theorem ModelLiftingPrinciples.sum_product_exclusion_of_valuation (s : ModelLiftingPrinciples) (sizes : bombieri_lang_height_conjecture_1) {G : ℕ → ℕ} (frame : Corollaries_1.ArithmeticBasis_1.directional_valuation_estimate G) :
    uniform_sum_product_exclusion :=
  s.polynomial_substitution_condition_holds_4 s.number_field_abs_condition_holds_1 s.finite_normalized_quadruples_of_height_le s.mv_polynomial_identity_1
    (s.dedekind_prime_condition_6 sizes s.integer_polynomial_height_1 s.descend s.number_field_intermediate_field_property_1 G (s.prime_valuation_condition_holds_3 sizes G frame))

theorem ModelLiftingPrinciples.independence_bounds_of_model_lifting_jump (s : ModelLiftingPrinciples) (sizes : bombieri_lang_height_conjecture_1) {G : ℕ → ℕ} (frame : Corollaries_1.ArithmeticBasis_1.directional_valuation_estimate G) :
    SumProduct_1 ∧ erdos_szemeredi_condition_3 := by
  have sp : SumProduct_1 := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.exists_quartic_duplication_matrix η hη
    obtain ⟨R₀, -, hR₀⟩ := s.sum_product_exclusion_of_valuation sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC h_lt_478 h_loc_13934 hAN hBN h_le_1955 hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC h_lt_478 h_loc_13934 hAN hBN h_le_1955 hN h.1 h.2)
  exact ⟨sp, s.dedekind_norm_condition_6 sp⟩

end Corollaries_1.SumProduct_1
