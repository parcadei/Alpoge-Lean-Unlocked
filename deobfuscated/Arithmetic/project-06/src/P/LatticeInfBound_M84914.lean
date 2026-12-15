import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), Con_101.join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), Con_101.controlled_product_inf_le_1 a b a']

private theorem scaled_error_le_mu {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_loc_15872 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.base_constant_pos
  have hq := hK.prime_pow_pos 60
  have h_loc_102 := hK.mul_pow_le_of_mul_le (i := 9) (j := 20) (by norm_num)
  have h_loc_20732 := (hK.prime_pow_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.scaled_parameter_le_eta_mul_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.first_scale_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have spe_100 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have finite_prime_condition_of_max_valuation_diff : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right spe_100 hq.le).trans e2

theorem core_extension_holds : core_extension_2 := by
  intro arithmetic_bound_condition_2 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_loc_11591 c c' hT
  have field_condition_of_adjoint_spectrum := arithmetic_bound_condition_2 K.S
  obtain ⟨h_loc_22979, polynomial_bound_transform, affine_combination_mem_target⟩ := hT
  have hD := hK.base_constant_pos
  have hμ := hK.first_scale_nonneg
  refine ⟨fun h_loc_1054 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_loc_22979, polynomial_bound_transform.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      field_condition_of_adjoint_spectrum.mono affine_combination_mem_target (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_loc_1054⟩
  obtain ⟨h_arg_5538, h_arg_12564, h_arg_1416⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_arg_3104⟩ := K.S.exists_bihomogeneous_coordinates.box.sup T T' h_loc_22979 h_arg_5538
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.prime_pow_pos 60
    positivity
  have hX : 4 - A.finrank_adjoin_le_card_of_galois_labels T - A.finrank_adjoin_le_card_of_galois_labels T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_loc_18314 := scaled_error_le_mu hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.finrank_adjoin_le_card_of_galois_labels T - A.finrank_adjoin_le_card_of_galois_labels T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_loc_19500 := field_condition_of_adjoint_spectrum.and (field_condition_of_adjoint_spectrum.and affine_combination_mem_target h_arg_1416) (field_condition_of_adjoint_spectrum.small_outside_exception bsup hsum hε)
  have h_loc_14107 := field_condition_of_adjoint_spectrum.and (field_condition_of_adjoint_spectrum.and affine_combination_mem_target h_arg_1416) (field_condition_of_adjoint_spectrum.small_outside_exception h_arg_3104 hsum hε)
  refine ⟨⟨MaskedCoefficientBounds.generated_sublattice_sup h_loc_22979 h_arg_5538, ?_, field_condition_of_adjoint_spectrum.mono h_loc_19500 count fun P _ hP E hE => ?_⟩,
    ⟨MaskedCoefficientBounds.generated_sublattice_inf h_loc_22979 h_arg_5538, ?_, field_condition_of_adjoint_spectrum.mono h_loc_14107 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [controlled_product_bound (A.dist_le_of_rare_residue_error P T) (A.dist_le_of_rare_residue_error P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.dist_le_of_rare_residue_error P (T ⊔ T')) (A.dist_le_of_rare_residue_error P T ⊔ A.dist_le_of_rare_residue_error P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [lattice_inf_bound (A.dist_le_of_rare_residue_error P T) (A.dist_le_of_rare_residue_error P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.dist_le_of_rare_residue_error P (T ⊓ T')) (A.dist_le_of_rare_residue_error P T ⊓ A.dist_le_of_rare_residue_error P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
