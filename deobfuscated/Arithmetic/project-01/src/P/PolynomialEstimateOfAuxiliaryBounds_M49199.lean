import P.SmoothDiscriminantChart_M80119

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

theorem polynomial_estimate_of_auxiliary_bounds : polynomial_elimination_condition_6 → polynomial_specialization_condition_10 → polynomial_degree_condition_15 →
    polynomial_reduction_property → multivariate_polynomial_condition_17 → witt_coeff_mem_submodule_product := by
  intro hC hL hO hR h_loc_5647 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_mem_816 hxv hu h_le_2504 hI hA
  by_cases exists_spanning_coordinates : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_ne_zero_368 := h_loc_5647 p m t k K S σ ν ρ Q x exists_spanning_coordinates h_mem_816 (IsUnit.of_mul_eq_one _ ha')
    subst h_ne_zero_368
    have h0 : map_of_equiv_add_smul p m x v (0 : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) = 0 := by simp [map_of_equiv_add_smul]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have h_le_4480 : t ≤ k := Nat.le_of_not_lt exists_spanning_coordinates
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk h_le_4480 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_le_2504 hI')
      (fun I' hI' hlo_166 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_mem_816
        (fun l => (hxv l).1) hu hg hI' hlo_166) hI hA

end w_arith.FixedDegree_1
