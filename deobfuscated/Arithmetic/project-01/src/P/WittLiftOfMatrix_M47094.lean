import P.SmoothDiscriminantChart_M80119

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def witt_lift_of_matrix (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S a

def deform_witt_lift (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (witt_lift_of_matrix p m v) (witt_substitution_family p ρ x l)

def witt_coordinate_matrix_lift_1 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : WittCoordinateLift p (ν × A) S :=
  fun i => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l i.2

def witt_coefficient_span (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (witt_coordinate_matrix_lift_1 p ρ x v A)).toLinearMap
    (weighted_polynomial_submodule_1 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weight_filtration_1 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def matrix_lift_polynomial_specialization_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν))
  (x : WittCoordinateLift p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I' ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_elimination_condition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_filtration_1 p _ K 1 k → SmoothDiscriminantChart p m K w d ((θ + k + 1) * p ^ m) (witt_substitution_family p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (map_of_equiv_add_smul p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v)
        (witt_polynomial_atlas p m x g Q)).coeff I

def polynomial_extension_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : Mat_100 fun _ : σ ⊕ ν => m + 1) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + U ∧ U ≤ ∑ a ∈ A, exists_ring_maps_with_nilpotent_images p I a),
        witt_coefficient_span p m ρ x v A U * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def witt_atlas_coeff_mem_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → matrix_lift_polynomial_specialization_condition
def phase_polynomial_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_elimination_condition_9
def witt_span_bound_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_extension_condition_2
def polynomial_reduction_of_extension : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → matrix_lift_polynomial_specialization_condition → polynomial_elimination_condition_9 → polynomial_extension_condition_2 →
    polynomial_reduction_property

end w_arith.FixedDegree_1
