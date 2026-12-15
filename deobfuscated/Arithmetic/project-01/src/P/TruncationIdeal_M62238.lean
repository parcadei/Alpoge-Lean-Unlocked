import P.SmoothDiscriminantChart_M80119

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def lift_witt_polynomial_coordinates {S σ ν : Type} [CommRing S] (x : WittCoordinateLift p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def truncation_ideal (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (Pol_101 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def witt_evaluation_mem_truncation_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : AnalyticCoordinateData K (m + 1) ν), 2 * m + 2 ≤ Γ →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
    ev K _ (fun i => witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) +
          exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ truncation_ideal p m Γ T (σ ⊕ ν) S

def witt_eval_coeff_mem_coordinate_span : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : AnalyticCoordinateData K (m + 1) ν) (I : Mat_100 fun _ : σ ⊕ ν => m + 1),
  M ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 t ⊓ weight_filtration_1 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, exists_ring_maps_with_nilpotent_images p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ witt_coordinate_span_1 p K (m + 1) k r

def witt_coeff_mem_evaluation_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g → B ∈ weight_filtration_1 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (lift_witt_polynomial_coordinates p m x g) B).coeff I ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def polynomial_solution_criterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
    ∃ V : Pol_101 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (complement_jacobian ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        truncation_ideal p m Γ T (σ ⊕ ν) S

def polynomial_system_of_characteristic_phase : Prop := CharacteristicPhaseAction → witt_evaluation_mem_truncation_ideal
def positive_char_specialization : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coeff_mem_evaluation_submodule
def polynomial_change_of_variables : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_solution_criterion

end w_arith.FixedDegree_1
