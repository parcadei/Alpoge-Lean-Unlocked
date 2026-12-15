import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.MatrixFamilyPairingComm_M10674
import P.PairingTopEq_M03773
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ArithmeticAction_M35644

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem map_preserves_residual_set {F' : Type} [Field F'] (B : NormalizedMeasureAction F') (g : configuration_permutation_subgroup) {S : B.M.Sub Unit}
    (hS : (B.act.hom g).app Unit S = S) : B.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top S := by
  refine Mri_100.ext (funext fun c => ?_)
  rw [NormalizedMeasureAction.action_step, Mri_100.single_step_apply]
  split_ifs
  · simp
  · exact hS
  · simp

theorem product_error_le_square {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : BlockMatrixModel d n} (hK : K.ScaleSeparationBounds_1) {α : Type}
    (x : BoundedLatticePairs α) (log_height_le_of_size_bound : matrix_list_prod_bound x ≤ K.Q) :
    (matrix_list_prod_bound x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (matrix_list_prod_bound x : ℝ) ≤ K.Q := by exact_mod_cast log_height_le_of_size_bound
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.prime_pow_pos 32) (hK.base_pow_mono (by norm_num))
  have h_loc_949 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 32 := one_div_pos.2 (hK.prime_pow_pos 32)
  have h_loc_14568 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.prime_pow_pos 31)
  have e₂ : (matrix_list_prod_bound x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (matrix_list_prod_bound x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (matrix_list_prod_bound x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.pow_mul_div_pow 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.scaled_div_pow_le zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  rw [e₅]
  linarith

theorem nonnegative_real_condition_holds : core_geometric_condition := by
  intro _ fix nat_bound_1 number_field_card_bound_1 A d n ι _ _ K dep τ a hK hS V x hx log_height_le_of_size_bound
  have hat : x.box_parametrization_principle fun i => a.weighted_residue_bound (V.val i) (V.exists_integral_tuple_of_valuation_bound i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    BoundedLatticePairs.box_parametrization_principle.mono (fun i hi => ((number_field_card_bound_1 a hK hS V).2 i hi).1) hx
  have hc : matrix_list_prod_bound x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.mul_pow_le_geometric_moment (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((matrix_list_prod_bound x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_loc_15247, exists_weighted_homogeneous_monic_relation, B, hB, h_loc_22551⟩ := (nat_bound_1 a hK hS).1 V.val V.exists_integral_tuple_of_valuation_bound _ _ x hat hc
  have hfix : a.place_system_condition fun P E => x.eval fun i => V.exists_integral_tuple_of_valuation_bound i P E :=
    (fix a).2 V.exists_integral_tuple_of_valuation_bound x fun i => (fix a).1 _ _ _ _
  refine ⟨h_loc_15247, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right hc' hK.first_scale_nonneg), fun P hP h_loc_24806 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.base_constant_pos.le
    linarith
  obtain ⟨h_loc_3991, hd⟩ := h_loc_22551 P hP h_loc_24806
  refine ⟨(N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval fun i => V.exists_integral_tuple_of_valuation_bound i P E), fun h hh => ?_, ?_⟩
  · show (A.res P).aeval_preserves_congruence h _ = _
    rw [NormalizedMeasureAction.permutation_smul, map_preserves_residual_set _ h (hfix P hP h_loc_3991 E hE.1 h hh)]
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Ari_102.MetricCone.dist_smul_smul, DenseRationalPlaceSystem.residual_action_commutes, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P (x.eval V.val))) (Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval fun i => V.exists_integral_tuple_of_valuation_bound i P E)) ^ 2 ≤
        (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [Ari_102.Mri_100.IntegrableFunctions_2.dist_sq_eq_controlled_product]
      exact (hd E hE).trans (product_error_le_square hK x log_height_le_of_size_bound)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.prime_pow_pos 15)).le
    have h₁ := dist_nonneg (x := Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P (x.eval V.val))) (y := Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval fun i => V.exists_integral_tuple_of_valuation_bound i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P (x.eval V.val))) (Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval fun i => V.exists_integral_tuple_of_valuation_bound i P E)) = δ at key h₁ ⊢
    nlinarith

end w_arith.E.RationalUltrascale
