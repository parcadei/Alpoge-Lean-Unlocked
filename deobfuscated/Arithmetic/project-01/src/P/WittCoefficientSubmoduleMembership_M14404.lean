import P.ValuativeRankOneBounds_M26280

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

def multivariate_polynomial_hypothesis_9 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtered_submodule_condition 𝒪 𝓡 𝓕 len

def is_polynomial_relation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → witt_polynomial_coordinate_condition_1 p m ρ θ k Q → witt_polynomial_coordinate_condition_1 p m ρ θ' k' Q

def map_of_equiv_add_smul_one_eq_shift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι), map_of_equiv_add_smul p m x 1 Q = shift p m x Q

def witt_coefficient_submodule_membership : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : Mat_100 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I i < d →
    (map_of_equiv_add_smul p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : Mat_100 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I i < d →
    (map_of_equiv_add_smul p m x (ν * a) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (c * θ : ℕ)

end w_arith.FixedDegree_1
