import P.LevelOperatorEntry_M54061

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial ConstantTuple_1

theorem polynomial_estimate_of_box_dimension (h1 : exists_dvd_of_box_dimension) (h_loc_7839 : term_presentation_condition) (h1f : integer_witt_filtration_le_of_congr) (h2 : card_common_zeros_le_of_not_dvd) (h_arg_3365 : polynomial_reduction_condition_37) (h_arg_8352 : polynomial_specialization_condition_11) (h_arg_12921 : evaluation_bound_of_negligible_height) (h_loc_102 : polynomial_elimination_condition_11)
    (hlo_156 : exists_rational_representation) (h_loc_3669 : polynomial_elimination_uniformity) (h_loc_5274 : encoding_polynomial_degree_hypothesis) (hT : paired_variable_tau_le_one) (hV : admissible_exponents_for_level_operator) (hR : polynomial_degree_condition_131) : packing_polynomial_conjecture := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M blo_104 hτ mat_106 hM h_loc_9014
  have val_151 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := h_arg_3365 ι κ φ n s k hι hκ hφ hn hnk hs
  have h_le_7021 : 1 ≤ constantSizeC_1 k := le_trans val_151 hk.le
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_7021) blo_104
  obtain ⟨x, hA, hG, -⟩ := h_arg_8352 ι φ s k hι hφ val_151 hs g τ γ (fun j f => derivation_finset_prod (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((mat_106 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((mat_106 j hj).1 f).2.2.2]⟩, (mat_106 j hj).2.2.1, (mat_106 j hj).2.2.2⟩)
  have hM' : derivation_finset_prod M ≤ ((paired_variable_data ι κ φ n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  have h_loc_16021 : ((F (paired_variable_data ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ blo_104
    exact_mod_cast (show F (constantSizeC_1 k) ≤ constantC_1 F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_7021))
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF _ (hwf x) (hT ι κ φ n s k x val_151) J h_loc_16021 M hM hM'
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, ?_⟩
  intro y e ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, N, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (hV h_arg_12921 h_loc_5274 ι κ φ n s k hι hκ hφ hn hnk hs (F (constantSizeC_1 k)) J pl w g τ γ M q y e ρ x blo_104 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1⟩) h_loc_19743 h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, h_arg_894, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_arg_894 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, height_ratio_le⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_arg_4358 hz
  exact h_loc_3669 h1 h_loc_7839 h1f h2 h_loc_102 hlo_156 h_loc_5274 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (integer_constraint_entry (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => derivation_finset_prod (level_operator_entry (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => derivation_finset_prod (w i f) / J)
    (fun c => ⟨(hρ c).1.1, height_ratio_le c⟩) (fun j _ f => by rw [totalDegree_X]; exact val_151) hkp h_loc_21313 size_le_theta_pow
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_arg_13839 _ hrep) hA

end w_arith.E.finsupp_integer_weight_compatibility
