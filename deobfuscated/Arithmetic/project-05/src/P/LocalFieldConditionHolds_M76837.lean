module
public import P.RelativeFunctionDegree_M46178

@[expose] public section

namespace Corollaries_1.IntegralPolynomialModules

open NumberField IsDedekindDomain AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

private lemma pos_log_finite_place_eq_degree_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (relative_function_degree v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [relative_function_degree]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, relative_function_degree, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with matrix_comparison_of_local_data | matrix_comparison_of_local_data
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast matrix_comparison_of_local_data) hL.le)]
    have analytic_bound_of_normalizer_reduction : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg matrix_comparison_of_local_data
    rw [analytic_bound_of_normalizer_reduction]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast matrix_comparison_of_local_data.le) hL.le),
      Int.toNat_eq_zero.2 matrix_comparison_of_local_data.le]
    simp

private lemma local_height_le_height (y : F) : local_height y ≤ ht y := by
  unfold local_height ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (relative_function_degree (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← pos_log_finite_place_eq_degree_mul_log_norm]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma valuation_data_eq_local_height_inv (y : F) : valuation_data_of_nat_units y = local_height y⁻¹ := by
  simp [valuation_data_of_nat_units, local_height, prime_exponent_1, relative_function_degree, map_inv₀, WithZero.log_inv]

theorem local_field_condition_holds_2 : local_height_and_valuation_data_le_height := by
  intro F _ _ y
  refine ⟨local_height_le_height y, fun _ ↦ ?_⟩
  rw [valuation_data_eq_local_height_inv, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact local_height_le_height y⁻¹

end Corollaries_1.IntegralPolynomialModules
