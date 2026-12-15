import P.AugmentedCoordinateLevelWeightBounds_M29261

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open NumberField

private theorem integer_height_mul_le (a b : ℤ) : w_arith.derivation_finset_prod (a * b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_residue_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    log_residue_norm (x * y) ≤ log_residue_norm x + log_residue_norm y := by
  unfold log_residue_norm
  rw [map_mul, ← add_div]
  gcongr
  exact integer_height_mul_le _ _

private theorem log_residue_norm_prod_le_1 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : log_residue_norm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, log_residue_norm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [log_residue_norm, w_arith.derivation_finset_prod]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_residue_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem polynomial_complexity_step_cast (k : ℕ) : (polynomial_complexity_step k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [polynomial_complexity_step]

theorem logarithmic_number_field_bound_2 : polynomial_invariance_condition := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk blo_104 hL h_mem_1151 hM h_loc_9014 hm
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_380 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_le_1456⟩ := h_mem_1151 j hj
    obtain ⟨-, h_loc_19390, exh_100, -⟩ := hm ⟨j, hj⟩
    have exists_ad_nilpotent_eigenvector_of_row_pairings : augmented_coordinates_1 z U V (sequence_windows u s j) = U ⟨j, hj⟩ := by simp [sequence_windows, hj, augmented_coordinates_1]
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    refine ⟨?_, h_loc_19390, div_nonneg hγ zero_le_two, ?_⟩
    · unfold polynomial_complexity_step
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (log_residue_norm (U ⟨j, hj⟩) / J) := by
        refine h_le_1456.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (log_residue_norm (U ⟨j, hj⟩) / (2 * J)) = g j * (log_residue_norm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [polynomial_complexity_step_cast, h3]
      linarith
  · have hsum : ∑ j, log_residue_norm (m j) ≤ J := by
      calc ∑ j, log_residue_norm (m j) ≤ ∑ _j : Fin s, Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_lt_325 : 0 ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_lt_325).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc log_residue_norm (M * ∏ j, m j) ≤ log_residue_norm M + ∑ j, log_residue_norm (m j) :=
          (log_residue_norm_mul_le _ _).trans (add_le_add le_rfl (log_residue_norm_prod_le_1 _ _))
      _ ≤ k * J + J := add_le_add h_loc_9014 hsum
      _ ≤ (polynomial_complexity_step k : ℝ) * (2 * J) := by
        rw [polynomial_complexity_step_cast]
        nlinarith [mul_nonneg (sub_nonneg.2 val_151) blo_104.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 val_151) (sub_nonneg.2 val_151)) blo_104.le]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
