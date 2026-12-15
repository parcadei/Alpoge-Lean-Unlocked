import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def witt_substitution_family (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (witt_vector_mv_polynomial_eval p K x (ρ i))

def SmoothDiscriminantChart (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, bounded_adjoin_representation p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def witt_polynomial_atlas (x : WittCoordinateLift p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) : Pol_101 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def polynomial_elimination_condition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
    ∃ g, SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g

def polynomial_specialization_condition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
  wit_100 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_degree_condition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_filtration_1 p _ K 1 k → witt_polynomial_coordinate_condition_1 p m ρ t k Q →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g → index p m Γ I ≤ T →
  ∑ i, exists_ring_maps_with_nilpotent_images p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I ∈
      witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_reduction_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (witt_substitution_family p ρ x) g →
  (∀ I' : Mat_100 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I' ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : Mat_100 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (witt_polynomial_atlas p m x g Q).coeff I' ∈
      witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + 3 * p ^ m ≤ t * p ^ m → (map_of_equiv_add_smul p m x v Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span_1 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) *
      witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def multivariate_polynomial_condition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S),
  k < t → witt_polynomial_coordinate_condition_1 p m ρ t k Q → IsUnit (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) → Q = 0

def invariant_family_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_inverse_mod_high_degree → polynomial_elimination_condition_6
def phase_invariance_transfer_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_specialization_condition_10
def phase_action_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_degree_condition_15
def polynomial_chart_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_reduction_property

end w_arith.FixedDegree_1
