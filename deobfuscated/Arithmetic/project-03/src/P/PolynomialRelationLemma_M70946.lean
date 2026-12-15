module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem matrix_vector_polynomial_condition {g M : ℕ} (hM : 0 < M)
    (hfin : bounded_polynomial_condition_1 g M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : uniform_dimension_condition g M)
    (huniq : genus_polynomial_condition g) (h_loc_3002 : nat_pair_condition_1 g M)
    (R : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel_1 τ →
      eval (level_coordinate_values M τ z) R = 0) ↔ ∀ A v, period_matrix_value_1 R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun TorsionActionCompatibility => period_matrix_value_1 R TorsionActionCompatibility.1 TorsionActionCompatibility.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ eva_108
      have hne' : ∑ m ∈ R.support, R.coeff m * paired_monomial_value m A' v' ≠ 0 := eva_108
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (h_loc_3002 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := parabolic_lie_automorphism_exp_of_nilpotent_ad hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad hM R τ z hτ
    have h0 : HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        period_matrix_value_1 R TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem polynomial_relation_lemma : positive_level_of_polynomial_dimension := by
  intro g M hM hcomp hfin parabolic_lie_automorphism_exp_of_nilpotent_ad huniq h_loc_3002 h_loc_16179 htc φ k hk hφ σ hσ P h_arg_14814
  have key := fun R => matrix_vector_polynomial_condition hM hfin parabolic_lie_automorphism_exp_of_nilpotent_ad huniq h_loc_3002 R
  calc P ∈ rank_relation_ideal g M
      ↔ ∀ d e A v, period_matrix_value_1 (paired_polynomial_transform d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, period_matrix_value_1 (paired_polynomial_transform d e
          (theta_polynomial_hom σ (rank_condition_coefficient M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, h_loc_16179 φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ theta_polynomial_hom σ (rank_condition_coefficient M k) (P.map (φ : ℂ →+* ℂ)) ∈ rank_relation_ideal g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end w_arith.AbelianHeights_1

end
