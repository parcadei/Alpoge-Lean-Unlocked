import P.BoundedLatticePairs_M92253
import P.FieldRangeLeOfRatiosGenerate_M49056

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra

structure BoundedCentralizerWitness {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  exists_spanning_field_generators : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  mem_of_iterate_smul_relation : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  update_index_pair : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  exi_138 : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def ideal_point_or_period_lattice_recurrence : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, Inv_100 p r x s δ Φ φ → m.cartier_image_condition Alg_100 x → preserves_product_and_polynomial m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → polynomial_ideal_point_set_condition m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.ConjugatePeriodLattice V m.Γ (η N • x) (η 0 • x)
def filtration_degree_additivity : Prop := holds_in_bounded_towers fun _ m _ V p _ _ _ _ r _ => m.theta_family_condition V → ∀ s g Φ φ A y y', InseparableResidueComparison p s g Φ r r φ → reindex_sigma_of_admissible m m g⁻¹ ≤ p + 1 → Ari_100 m A → m.SplitInvariantFrame V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.cartier_image_condition Alg_100 y → m.cartier_image_condition Alg_100 y' → m.ConjugatePeriodLattice V A y y' → m.WittCoordinateLift V (s • g • y) →
    m.WittCoordinateLift V (s • g • y') → m.ConjugatePeriodLattice V A (s • g • y) (s • g • y')
def intermediate_field_polynomial_condition_5 : Prop := holds_in_bounded_towers fun _ m _ V p _ _ _ _ r _ => m.theta_family_condition V → ∀ x s δ Φ φ Δ 𝒦 𝒥, Inv_100 p r x s δ Φ φ → m.cartier_image_condition Alg_100 x → preserves_product_and_polynomial m V Δ →
  BoundedCentralizerWitness m.Γ Δ 𝒦 𝒥 δ → (∀ i, reindex_sigma_of_admissible m m (δ i)⁻¹ ≤ p + 1) → (∀ j, Ari_100 m (m.Γ ⊓ 𝒥 j) ∧ m.SplitInvariantFrame V (m.Γ ⊓ 𝒥 j)) → polynomial_ideal_point_set_condition m V Δ x
def prime_power_residue_ring : Prop := valuation_derivation_principle fun _ 𝔱 ρ M T o m => holds_after_finite_extension fun r _ => EventuallyRingHom fun p v => ∀ (δ : Fin T.n → T.G) Δ, GradedFractionGenerators o (bounded_hypersurface_transform _ r M) Δ →
  (∀ j, integral_matrix_polynomial_bound.Gal_100 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, BoundedCentralizerWitness m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, Ari_100 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end finite_scale_index.valued_number_field_extension_property
