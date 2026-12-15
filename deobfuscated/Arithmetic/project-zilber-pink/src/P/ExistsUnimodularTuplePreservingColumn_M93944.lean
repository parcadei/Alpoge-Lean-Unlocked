module

public import P.FiniteResidueFamilyBound_M07498
public import P.OnePointFactorNeZero_M10330
public import P.LogCardEquivariantMapsLe_M93668
public import P.SiegelUniformizationUnitShear_M54430
public import P.PrimePowerBoundsEq_M87313
public import P.ExistsRatOfHeightBound_M64312
public import P.ExistsBoxApproximation_M21169
public import P.UniformTripleResidueProjection_M42563

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform
variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

private theorem exists_bounded_integral_approximation_1 {T pair_indexed_matrix lo : ℝ} (hT : 100 ≤ T) (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (hlo : 1 ≤ lo)
    (h_le_5191 : lo ≤ pair_indexed_matrix) {Γ : Type} {Y : characteristic_locus → Γ} (hY : Loc Y) (hH : Ari_102.PrimeLocalAnalysis.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.type_a_weight_parity_condition x' ∧ is_bounded_integral_filtration x' (ceil_sq_mul_sq pair_indexed_matrix T) ∧
      dist x' (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * pair_indexed_matrix * (2 * T + 1) ∧
      isi_100 x' ≤ pair_indexed_matrix * √(2 * T) + 3 ∧ ∀ P, dist (w.A.map_105 P x') (lo.toNNReal • witt_lift_matrix_condition (w.A.res P) Y) ≤ 3 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have det_eq_weight_two_minor : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have h_le_7456 : Ari_102.PrimeLocalAnalysis.H Y ≤ √(2 * T) ^ 2 := by rw [det_eq_weight_two_minor]; exact hH
  have h_lt_624 : 0 < √(2 * T) * lo := by positivity
  have exh_100 : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos h_lt_624
  have hceil : pair_indexed_matrix ^ 2 * T ^ 2 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ pair_indexed_matrix ^ 2 := by nlinarith
    have h4 : 40 * pair_indexed_matrix ^ 2 * T + 3 ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have h_loc_10516 : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have submodule_independence : 3 ≤ pair_indexed_matrix ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h_loc_10516 (sq_nonneg pair_indexed_matrix)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, h_mem_1263, h_loc_14963, h_loc_22316⟩ :=
    exists_box_approximation (A := w.A) (d := w.d) w.exists_bihomogeneous_coordinates hY hσ h_le_7456 hlo hR₀
  have hle_130 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, h_loc_14963, ?_, ?_, h_loc_22316⟩
  · have h_loc_23778 : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ pair_indexed_matrix * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : isi_100 (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) ≤ pair_indexed_matrix * √(2 * T) := by
      rw [MetricCone.gauss_valuation_smul, hle_130]
      have hF : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) ^ 2 = Ari_102.PrimeLocalAnalysis.H Y := local_value_sq_eq hY
      have hF0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) := MetricCone.matrix_norm_nonneg _
      have hFs : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul h_le_5191 hFs hF0 (by linarith)
    have h_loc_16003 := dist_triangle y (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y) 0
    simp only [isi_100] at h_loc_16003 hn ⊢
    linarith

private theorem exists_unimodular_tuple_preserving_column {m : ℕ} (auxiliary_matrix_minor : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, auxiliary_matrix_minor.g v = gal_200 (cs v))
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (auxiliary_matrix_minor.z v)) {T : ℝ} (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A m, E.toData_1 = auxiliary_matrix_minor ∧ (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let exists_factorial_unit_threshold_of_std : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let finite_feature_condition : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨DenseRationalPlaceSystem.IntegralUnimodularTuple.mk auxiliary_matrix_minor exists_factorial_unit_threshold_of_std ?_ ?_ hfin finite_feature_condition ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std, gal_200, cast_int_matrix]
  · intro v
    simp [exists_factorial_unit_threshold_of_std, Matrix.det_fin_two]
  · intro v
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have wed_100 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std] <;> omega
  · simp [finite_feature_condition]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | eva_108
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup _ eva_108 (fun v => (cs v).natAbs)
      rw [wed_100]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact exh_100 v

private theorem uniform_radius_height_estimate {m k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : indexed_polynomial_family_parameter_condition}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (h_loc_16840 : ∀ v, (E.R v : ℝ) ≤ R) (h_loc_17076 : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (h_le_6254 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * unimodular_tuple_degree w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_1340 : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_le_3356 : 100 ≤ X := by linarith
  have h_lt_565 : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have h_loc_312 : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_19406 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ X := by
    calc (E.arithmetic_compatibility_of_three_comparisons : ℝ) = ∑ v, (E.R v : ℝ) := h_loc_19406
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => h_loc_16840 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have h_le_7130 : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) h_loc_1340 2
    have h_loc_7458 : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have abv_100 : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have h_loc_2216 : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => h_loc_17076 v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans h_loc_312) h_le_7130 hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have h_loc_12064 : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right h_le_3356 h_lt_565.le
  have h_loc_16624 : 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hpos
      have h_le_7456 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have exists_square_decomposition_of_quartic := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.arithmetic_compatibility_of_three_comparisons by linarith)
      have polynomial_relation_iff : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ X ^ 6 := by
    have h_loc_1009 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h_loc_21076 h_loc_4634 2
    have h4 : 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have abv_100 : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have h_loc_16384 : unimodular_tuple_degree w.d E ≤ 2 * X ^ 7 := by
    unfold unimodular_tuple_degree
    calc 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))
        ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have h_lt_361 : 0 < X ^ 80 := by positivity
  have h_lt_1291 : 0 < ω.Λ := lt_of_lt_of_le h_lt_361 hΛ
  rw [div_le_iff₀ h_lt_1291]
  have h_le_1325 : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_3515 : 0 ≤ X ^ 7 := by positivity
  have h_lt_382 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left h_le_1325 h_le_3515
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] Ari_102.number_field_zeta_condition.instFactPrimeValNat_p Ari_102.number_field_zeta_condition.instNeZeroNatHPowValPrime_p

theorem modular_sum_weight_estimate (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (hc : Function.Injective c) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀) (hV₁ : ∀ b', observable_relation (V (some (.inr b'))) T₁) (v' : ℤ) (h_arg_7814 : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.hol_101 ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω) ≤ h_arg_6757) :
    ∃ x' : w.A.M.F, w.A.type_a_weight_parity_condition x' ∧ is_bounded_integral_filtration x' (ceil_sq_mul_sq pair_indexed_matrix T) ∧
      dist x' (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      isi_100 x' ^ 2 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ Isr_100 : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ v : Fin k, Isr_100.g v.castSucc = D.g v) →
        (∀ v : Fin k, Isr_100.z v.castSucc = D.z v) → (∀ v : Fin k, Isr_100.R v.castSucc = D.R v) →
        Isr_100.g (Fin.last k) = gal_200 v' → Isr_100.z (Fin.last k) = x' → Isr_100.R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T →
        2 * k * lo * (weight_family_integral n (b none) + sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))) -
            residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          isi_100 (Isr_100.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  classical
  generalize h_loc_3096 : ((k : ℝ) + 2) * (R + B + T + 100) = h_loc_24608 at hΛ
  set Y : characteristic_locus → ZMod N × h_arg_11094 := fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_loc_21456
  obtain ⟨h_arg_9753, h_loc_2757⟩ := PrimeResidueField_2.uniform_triple_residue_projection (by linarith only [hT]) X T₀ T₁ h_loc_732
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN h_mem_2028
  obtain ⟨x', h_arg_6485, h_arg_9103, h_arg_2181, h_arg_5485, h_arg_14675, h_arg_4690⟩ :=
    exists_bounded_integral_approximation_1 w hT hundred_le_matrix_index hlo (hlh.trans hhi) h_arg_9753 h_loc_2757
  have h_le_7234 : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have congruent_one_pow : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul h_le_7234 h (by norm_num) (by linarith only [h_le_7234])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (outside_exceptional_primes ⟨0, by omega⟩) congruent_one_pow
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_loc_6445 : isi_100 x' ^ 2 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h_loc_23778 : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ pair_indexed_matrix * T := by nlinarith only [hT, hundred_le_matrix_index]
    have h1 : isi_100 x' ≤ pair_indexed_matrix * T + 3 := by
      have := mul_le_mul_of_nonneg_left h_loc_23778 (by linarith only [hundred_le_matrix_index] : (0 : ℝ) ≤ pair_indexed_matrix)
      linarith only [h_arg_14675, this]
    have h2 : isi_100 x' ^ 2 ≤ (pair_indexed_matrix * T + 3) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg x') h1 2
    have hf : 0 ≤ exists_uniform_approximation_exponent (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_arg_6757) (3 * T ^ 2) := Real.sqrt_nonneg _
    have h_lt_92 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (pair_indexed_matrix * T) ^ 2 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold residue_error_bound
      have polynomial_relation_iff : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_arg_6757) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le polynomial_relation_iff hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ pair_indexed_matrix ^ 2 * T ^ 2)
      have e : (pair_indexed_matrix * T) ^ 2 = pair_indexed_matrix ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (pair_indexed_matrix * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      have h5 := mul_le_mul h_lt_92 (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have abv_100 := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ pair_indexed_matrix * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T)) := by ring
      rw [e]
      linarith only [abv_100, hA1]
    have h7 : 0 ≤ 10 * pair_indexed_matrix ^ 2 * T := by positivity
    have spe_100 : (pair_indexed_matrix * T + 3) ^ 2 = (pair_indexed_matrix * T) ^ 2 + 6 * (pair_indexed_matrix * T) + 9 := by ring
    unfold residue_count_bound
    linarith only [h2, e1, e2, spe_100, h7]
  refine ⟨x', h_arg_6485, h_arg_9103, h_arg_2181, h_loc_6445, ?_⟩
  intro Isr_100 h_loc_6259 bounded_specialize_integer_variables h_loc_16840 hgl h_le_1280 h_loc_10868
  set norm_dot_product_sq_le : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have h_le_4337 : ∀ v, Isr_100.g v = gal_200 (norm_dot_product_sq_le v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', h_loc_6259, hg]) v
  have h_loc_12530 : ∀ v, w.A.type_a_weight_parity_condition (Isr_100.z v) := fun v =>
    Fin.lastCases (by simpa [h_le_1280] using h_arg_6485) (fun v => by simpa [bounded_specialize_integer_variables] using hfin v) v
  have h_loc_4177 : ∀ v, Real.log (1 + |(norm_dot_product_sq_le v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using h_arg_7814) (fun v => by simpa [hcs'] using exh_100 v) v
  have hB0 : 0 ≤ B := (SubspaceDegree.degree_nonneg_of_rank_zero w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have h_le_5528 : pair_indexed_matrix ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have h_loc_5119 : pair_indexed_matrix ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by positivity
                         linarith
  have h_loc_9787 : ∀ v, (Isr_100.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_loc_10868]
      have := Nat.ceil_lt_add_one (show 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity)
      unfold ceil_sq_mul_sq; linarith
    | cast v => rw [h_loc_16840]; exact hR v
  have h_loc_7527 : ∀ v, w.d.D (Isr_100.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_le_1280]
      have : 2000 * pair_indexed_matrix * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [bounded_specialize_integer_variables]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨IntegralMatrixHypotheses, h_loc_24243, h_arg_12019, h_arg_9043, h_arg_10074⟩ := exists_unimodular_tuple_preserving_column w Isr_100 norm_dot_product_sq_le h_le_4337 h_loc_12530 h_loc_4177
  obtain ⟨inverse_matrix_relations, h_loc_1940, h_arg_11733, -, -⟩ := exists_unimodular_tuple_preserving_column w D c hg hfin exh_100
  have h_loc_16384 := uniform_radius_height_estimate w IntegralMatrixHypotheses le_rfl hT hR1 (fun v => by rw [← h_loc_24243] at h_loc_9787; exact h_loc_9787 v)
    (fun v => by rw [← h_loc_24243] at h_loc_7527; exact h_loc_7527 v) hB0 h_arg_9043 h_arg_10074 (h_loc_3096 ▸ hΛ)
  have hct := vanishing_of_ratio_condition w.exists_bihomogeneous_coordinates ω IntegralMatrixHypotheses
  have h_loc_7567 := (vanishing_of_ratio_condition w.exists_bihomogeneous_coordinates ω inverse_matrix_relations).1
  have M2 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => outside_exceptional_primes v)
  have h_loc_10519 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω residue_injective_outside_exception M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, h_arg_6992⟩, h_loc_14282⟩, h_arg_13130⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω h_loc_10519 (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [h_loc_16384, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_loc_13290 : ∀ u : ℤ, ((u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (PrimeResidues_8.exists_prime_frame_representative P u).symm
  have h_inj_161 : Function.Injective (PrimeResidues_8.projective_residue_tuple P c) := fun a a' h => by
    simp only [PrimeResidues_8.projective_residue_tuple, h_loc_13290] at h
    exact hPc (OnePoint.coe_injective ((Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective h))
  have h_ne_19 : ∀ u, PrimeResidues_8.projective_residue_tuple P c u ≠ ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := fun u h => by
    simp only [PrimeResidues_8.projective_residue_tuple, h_loc_13290] at h
    exact h_loc_14282 u (OnePoint.coe_injective ((Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective h))
  have h_inj_172 : Function.Injective (PrimeResidueField_2.extend_residue_tuple P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [PrimeResidueField_2.extend_residue_tuple, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_19 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [PrimeResidueField_2.extend_residue_tuple, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_19 u)
      | cast u' => simp only [PrimeResidueField_2.extend_residue_tuple, Fin.lastCases_castSucc] at h; rw [h_inj_161 h]
  have h_loc_3693 : ∀ v, PrimeResidueField_2.extend_residue_tuple P c v' v = ((norm_dot_product_sq_le v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [PrimeResidueField_2.extend_residue_tuple, hcs']
    | cast u => simp [PrimeResidueField_2.extend_residue_tuple, hcs', PrimeResidues_8.projective_residue_tuple]
  have h_loc_14873 : ∀ v, homogeneous_polynomial_of_coeffs (IntegralMatrixHypotheses.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (PrimeResidueField_2.extend_residue_tuple P c v' v)) = 0 := by
    intro v
    rw [h_loc_3693, h_arg_12019]
    simp [homogeneous_polynomial_of_coeffs, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_18679 : ∀ v, homogeneous_polynomial_of_coeffs (inverse_matrix_relations.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (PrimeResidues_8.projective_residue_tuple P c v)) = 0 := by
    intro v
    rw [h_arg_11733]
    simp [homogeneous_polynomial_of_coeffs, weighted_atlas_transform.field_range_le_of_ratios_generate, PrimeResidues_8.projective_residue_tuple]
  obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
  refine PrimeResidueField_2.prime_residue_weight_estimate w j b V c D P hP v' hT (hn P hP) hcard hb hundred_le_matrix_index weight_le he₁ hsupp prime_lower_bound hint hk
    weight_difference_bound hlo hlh hhi hV ⟨E, hE⟩ hτ tau_le galois_error_le_half he₀ hPc h_loc_14282 (fun v => h_arg_6992 v (Finset.mem_univ v)) X T₀ T₁ h_loc_732 hN
    h_mem_2028 h_loc_22292 h_le_6203 h_ne_zero_1096 hV₁ h_loc_1740 x' (h_arg_4690 P) Isr_100 bounded_specialize_integer_variables h_le_1280 ?_ ?_
  · intro z hz
    have h := h_arg_13130 (PrimeResidueField_2.extend_residue_tuple P c v') h_inj_172 h_loc_14873 z (fun v => by rw [hz v, ← h_loc_24243]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [weighted_atlas_transform.Data_1.h, h_loc_24243] using h
  · intro z hz
    have h := h_loc_7567 P (PrimeResidues_8.projective_residue_tuple P c) h_inj_161 h_loc_18679 z (fun v => by rw [hz v, ← h_loc_1940]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [weighted_atlas_transform.Data_1.h, h_loc_1940] using h

end com_125
