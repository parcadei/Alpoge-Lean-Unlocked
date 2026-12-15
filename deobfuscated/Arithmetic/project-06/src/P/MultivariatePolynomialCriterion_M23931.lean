module
public import P.PolynomialGrowthCondition_M86215
import all P.DisjointAverageNormDistBounds_M58801

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
open Ari_102.Pri_101.PolynomialElimination_2

theorem multivariate_polynomial_criterion_23 : polynomial_growth_condition_43 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_5759.trans_le hN), MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (recursive_quadratic_bound S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (recursive_quadratic_bound S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_le_5759.trans_le hN)), MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have exc_100 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := exists_atlas_with_reduced_depth exc_100 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_loc_23187, hS'⟩ := MultivariatePolynomialCoefficients.exists_depth_decrement h0 exc_100 hS
    obtain ⟨h, δ, hh, hδ, h_loc_10344, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_loc_23187 hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_loc_10344, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_change_preserves_polynomial_lift hle h_loc_23187 h, h2]
    exact threshold_ideal_le_add hD (depth_change_mem_threshold_ideal hle hb)

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
