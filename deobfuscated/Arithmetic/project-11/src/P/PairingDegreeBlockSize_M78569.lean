import P.ExistsHomogeneousExtension_M82765
import P.NumberFieldLogBoundNonneg_M28071
import P.PowerBasisSumMulPow_M07420
import P.AevalMonomialWeightedHomogeneous_M28220
import P.AevalCoordinatePolynomial_M20639
import P.IntegerHeightMulLe_M13774
import P.WittAssociatedSubmoduleMono_M51803
import P.VanishingOfOppositeLinearForms_M23309

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients


theorem pairing_degree_block_size : w_arith.block_size_condition scaled_sum_of_pairing_degree_bounds := by
  refine ⟨square_le_pairing_degree_bound, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk form_nonneg_of_mem hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ blo_104 hz hρ hu hM h_loc_9014
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_number_field_presentation F d hF
  obtain ⟨Nf, h_le_8308, h_arg_6918, h_loc_23878⟩ := exists_bounded_norm_form hT
  have hQ : (0 : ℝ) < ((Q + 1) * scaled_sum_of_pairing_degree_bounds k : ℕ) := by
    have : 0 < scaled_sum_of_pairing_degree_bounds k := by
      unfold scaled_sum_of_pairing_degree_bounds pairing_degree_bound; positivity
    positivity
  obtain ⟨ρ', h_arg_12196, h_arg_3879, h_arg_7575⟩ :=
    bounded_polynomial_family_estimate_1 hT k ρ (J / ((Q + 1) * scaled_sum_of_pairing_degree_bounds k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_arg_11994, hkp, h_mem_816⟩ := integral_coordinate_estimate_1 F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk form_nonneg_of_mem hnk h_le_8308 h_arg_6918 h_loc_23878 h_arg_12196 h_arg_3879 h_arg_7575 hC hJ₀ blo_104 hz hρ hu
    hM h_loc_9014
  have h_loc_1467 : ¬ (p : ℤ) ∣ Δ := fun h => h_arg_11994 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := exists_witt_embeddings hT p h_loc_1467
  refine ⟨p, hp, σ, fun h => h_arg_11994 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    norm_coordinate_substitution hT h_loc_23878 (fun i => (hρ i).1) h_arg_7575 h_loc_1467 hσ h_mem_816⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (square_le_pairing_degree_bound k) |>.trans_lt hkp

end ExplicitBounds_1.ArithmeticCoefficients
