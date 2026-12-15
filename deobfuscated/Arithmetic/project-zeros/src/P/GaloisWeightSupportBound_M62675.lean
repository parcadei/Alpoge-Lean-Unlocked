module

public import P.PrimePowerWindowIterateJump_M88766
public import P.AeStronglyMeasurableLogRatio_M74424
public import P.ExpIntegralLeLogIntegral_M44049
public import P.SupportedWeightEstimate_M18200

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.ArithmeticDistributions

open BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_weight_support_bound (E : BlowupSequenceOpenCover L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : BlowupSequenceOpenCover.PolynomialListBounds L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (h_exists_118 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hlo_168 : ∀ σ j, j < E.preserves_product_and_polynomial →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v) →
      ∀ μ ∈ E.real_slice j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * prime_weighted_average E.P E.DifferentialGeneratingSystem Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / E.P *
          ((J + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.PairedCoordinateIndices c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1) with hC
  set h_loc_21324 : ℝ := E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.preserves_product_and_polynomial then E.arithmetic_measure_constant * E.measure_scale_2 j * (c (E.DifferentialGeneratingSystem ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
    linarith
  have h_loc_20 : 0 ≤ E.arithmetic_measure_constant := mul_nonneg (by linarith) E.g.inv_sq_pos.le
  have analytic_geometry : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) h_loc_20) (by positivity)
  have h_le_5123 : 0 ≤ h_loc_21324 := (mul_pos E.g.beta_condition (Real.exp_pos _)).le
  have adj_101 : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg h_loc_20 (mul_pos E.g.beta_condition (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have h_loc_11658 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.five_le_of_matrix_bound
  have rational_function_derivation_identity : a₀ * prime_weighted_average E.P E.DifferentialGeneratingSystem Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.DifferentialGeneratingSystem ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold prime_weighted_average
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact exp_integral_le_log_integral (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.DifferentialGeneratingSystem ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (piecewise_constant_pair_bound (b := k * Real.log E.P) ha E.g.beta_condition (h_exists_118 τ)
        (h_exists_118 (E.DifferentialGeneratingSystem ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have rat_func_derivation_identity : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.DifferentialGeneratingSystem ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j + 4 * (n : ℝ) ^ 2 * h_loc_21324 * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have val_151 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := supported_weight_estimate E ha (c := c) hg0 hgn hsupp hs h_exists_118 hlo_168 val_151 τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j ≤ E.PairedCoordinateIndices c := by
    have hIdx : E.PairedCoordinateIndices c = ∑ k ∈ Finset.Icc 1 E.preserves_product_and_polynomial, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j := by
      unfold PairedCoordinateIndices
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.preserves_product_and_polynomial, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.preserves_product_and_polynomial, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => adj_101 k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.preserves_product_and_polynomial, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have val_151 : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have h_le_8571 : E.preserves_product_and_polynomial < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨val_151, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.one_le_initial_index
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ h_arg_5252 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_loc_21324 * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_loc_21324 / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have h_loc_14692 : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) h_loc_11658
    have h_loc_17783 : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_loc_21324 * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_loc_21324 * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_loc_21324 * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left h_loc_17783 hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_loc_21324 / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * prime_weighted_average E.P E.DifferentialGeneratingSystem Z U g ≤ E.PairedCoordinateIndices c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_loc_21324 / E.P * C := by
    refine rational_function_derivation_identity.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.DifferentialGeneratingSystem ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j + 4 * (n : ℝ) ^ 2 * h_loc_21324 * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => rat_func_derivation_identity k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, T k τ j +
            ∑ k ∈ R, ∑ h_arg_5252 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_loc_21324 * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end ExtendedRiemannHypothesis_1.ArithmeticDistributions
