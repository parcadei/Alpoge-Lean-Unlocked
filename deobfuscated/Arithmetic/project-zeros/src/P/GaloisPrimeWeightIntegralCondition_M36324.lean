module

public import P.SeparatedStartFiberBound_M36830
public import P.ExponentialGrowthEstimate_M36205
public import P.ExistsBoundedSupportCutoff_M29162
public import P.BijectiveAffineEvaluation_M18135

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1
open com_125 com_125.Field.Quantitative_1 Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_prime_weight_integral_condition (hw : com_125.Field.Quantitative_1.galois_number_field_condition_1 L) (hh : com_125.Field.Quantitative_1.galois_field_measure_condition L) (hc : number_field_measure_condition_5 L)
    (hl : galois_block_weight_integral_estimate L) : shift_family_condition (com_125.galois_prime_weight L) := by
  classical
  intro β h_ne_zero_1056 h_le_1699
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with h_arg_3929
  have h_ne_zero_680 : 0 < min β (1 / 100) := lt_min h_ne_zero_1056 (by norm_num)
  have h_lt_1130 : 0 < β₁ := by positivity
  have h_le_1638 : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [h_arg_3929]; linarith
  have h_le_2161 : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [h_arg_3929]; linarith
  obtain ⟨c₁, h_arg_3308, hc₁, hcol⟩ := hc w₀ β₁ h_lt_1130 h_le_1638
  obtain ⟨K₀, h_arg_9827, A, hle_105⟩ := siegel_family_valued_extension_condition.exists_threshold_for_logarithmic_scale L hl w₀ h_ne_zero_1056 h_le_1699
  set has_scaled_derivative_denominators : ℝ := max h_arg_3308 0 with h_arg_12984
  set h_loc_23084 : ℝ := max h_arg_9827 0 with h_arg_13452
  have h_loc_4856 : 0 ≤ has_scaled_derivative_denominators := le_max_right _ _
  have h_le_2944 : 0 ≤ h_loc_23084 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, has_scaled_derivative_denominators + 1, K₀, ?_⟩
  intro ε hε h_lt_1254 δ hδ adjoint_relation_of_local_coordinates
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set galois_integral_label : ℝ := 3 * |a'| + h₀ + 8 with h_arg_3648
  obtain ⟨c₃, hle_105⟩ := hle_105 galois_integral_label
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with h_arg_12545
  obtain ⟨c', h_le_2117⟩ := siegel_family_valued_extension_condition.galois_approximation_of_small_tau L hh c
  obtain ⟨B, exi_115⟩ := siegel_family_valued_extension_condition.eventually_exists_galois_ultrascale L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, hle_105⟩ := hle_105 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with h_arg_3825
  set cartan_type_d_apply : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with h_arg_12135
  have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
  have h_le_4954 : 0 ≤ cartan_type_d_apply := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_loc_24499 : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_le_3805 : 45 ≤ c := by omega
  have h_le_5385 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_le_5097 : max c₂ c₃ ≤ c := by omega
  have e1 := siegel_family_valued_extension_condition.ceil_pow_mul_log_bounds hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := siegel_family_valued_extension_condition.eventual_log_grid_size_bound (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) h_ne_zero_1056 has_matrix_derivative_at_ratio h_loc_4856
    (by linarith [abs_nonneg a']) hh₀
  have spe_100 := siegel_family_valued_extension_condition.exponential_growth_estimate_1 (A := A) (ε := ε) (δ := δ) (has_scaled_derivative_denominators := has_scaled_derivative_denominators)
    (K := (1 + has_scaled_derivative_denominators) * (h_loc_23084 + d ^ 2)) (d := d) (c := (c : ℝ)) hε h_lt_1254 hδ h_loc_24499
  have finite_prime_condition_of_max_valuation_diff := siegel_family_valued_extension_condition.exists_exponent_for_log_exp_bounds (B := B) (c := c) (c' := c') (d := cartan_type_d_apply) (by omega) h_le_4954
  obtain ⟨x, ⟨⟨⟨⟨hsx, exists_square_parameter_configuration⟩, h_loc_18314⟩, h_loc_18716⟩, orbit_height⟩, h_loc_15761⟩ :=
    ((((exi_115.and e1).and e2).and spe_100).and finite_prime_condition_of_max_valuation_diff).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp adjoint_relation_of_local_coordinates))) |>.exists
  obtain ⟨w, sc, h, h_loc_1657, h_loc_8028, hex, h_le_367, h_le_3732, h_loc_16671, h_loc_4613, h_lt_654⟩ := hsx
  obtain ⟨hx1, h_arg_2307, h_arg_6089, h_arg_8044, hK1, hKx⟩ := exists_square_parameter_configuration
  obtain ⟨hlo_101, h_le_8329, h_loc_23701, h_arg_5665, hceil, h_loc_12726⟩ := h_loc_18716
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, h_loc_17165, h_lt_450⟩ := orbit_height
  have hx0 : 0 < x := by linarith
  have h_le_5621 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_15761
  have h_le_4121 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_loc_15761
  have h_le_1823 : Real.exp adjoint_relation_of_local_coordinates ≤ x := le_trans (le_max_right _ _) h_loc_15761
  have h_lt_1079 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with h_loc_10744
  set η : ℝ := siegel_family_valued_extension_condition.iterate_weight_profile_1 h₀ x with h_arg_14563
  have h_loc_4700 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have h_loc_12435 : (K : ℝ) * η = Real.log x := by
    rw [h_arg_14563, siegel_family_valued_extension_condition.iterate_weight_profile_1, ← h_loc_10744]
    field_simp
  have hlt_103 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [h_arg_14563, siegel_family_valued_extension_condition.iterate_weight_profile_1, ← h_loc_10744]
    positivity
  have h_le_6290 : η ≤ β₁ / 2 := h_arg_8044.trans (min_le_left _ _)
  have h_le_900 : η ≤ 1 / 50 := h_arg_8044.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, par_101⟩ := siegel_family_valued_extension_condition.exists_dyadic_cover ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have h_loc_8037 : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with h_arg_11479
  have h_le_6044 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [h_arg_11479]; exact_mod_cast hm1)
  have h_le_6365 : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [h_arg_11479]
      exact_mod_cast par_101
    linarith
  obtain ⟨h_le_69, coordinate_polynomial_5, h_loc_20465, h_loc_6340, hsq⟩ := h_loc_18314 NF h_le_6044 h_le_6365
  have log_height_linear_family : 0 < h := by linarith
  let g : FiniteSetWithZeroAndFinset := ⟨h, η, K, log_height_linear_family, hlt_103, h_le_900⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with h_arg_1052
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let h_loc_8718 : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if h_loc_8718 n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, h_loc_8718 (nR n) := by
    intro n
    by_cases hn : h_loc_8718 n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x h_le_5621 η h_arg_2307 h_arg_6089 (nR n) (hnR n).1 (hnR n).2
  choose is_admissible_complex_vector Int_101 bounded_analytic_chart_of_prime h_loc_5355 hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / is_admissible_complex_vector n with h_loc_22225
  have hy : ∀ n, Nonempty (Fin (is_admissible_complex_vector n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h_loc_8037]
    exact Nat.mul_div_le (2 ^ m) (is_admissible_complex_vector n)
  let coordinate_bounds_double_dim : ∀ n, Fin (is_admissible_complex_vector n) → ℤ → ℕ := fun n t k => if h_loc_8718 n then bounded_analytic_chart_of_prime n t k else 0
  let h_loc_2239 : ∀ n, Fin (Int_101 n) → Bool → ℤ → ℕ := fun n t b k => if h_loc_8718 n then h_loc_5355 n t b k else 0
  let D : siegel_family_valued_extension_condition.IndexedGrowthParameters (GaloisField 2 m) :=
    ⟨is_admissible_complex_vector, Int_101, Q, coordinate_bounds_double_dim, h_loc_2239, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set h_loc_4083 : ℕ := siegel_family_valued_extension_condition.separation_threshold β₁ η with h_arg_7562
  have h_loc_4883 : ∀ n, h_loc_8718 n → nR n = n := fun n hn => if_pos hn
  have product_index_transfer : (h_loc_4083 : ℝ) * η < β₁ + η :=
    (siegel_family_valued_extension_condition.exists_bounded_support_cutoff h_lt_1130 hlt_103 ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have h_le_6544 : (h_loc_4083 : ℝ) * η + η ≤ β := by linarith
  have h_le_472 : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if h_loc_8718 n then bounded_analytic_chart_of_prime n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [h_loc_4883 n hn] at this
    · exact Nat.zero_le _
  have h_le_7328 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if h_loc_8718 n then h_loc_5355 n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [h_loc_4883 n hn] at this
    · exact Nat.zero_le _
  have h_le_3339 : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083 := by
    intro n t k hk
    have hk' : bounded_analytic_chart_of_prime n t k ≠ 0 ∧ h_loc_8718 n := by
      by_cases hn : h_loc_8718 n
      · exact ⟨by simpa [D, coordinate_bounds_double_dim, hn] using hk, hn⟩
      · exact absurd (by simp [D, coordinate_bounds_double_dim, hn]) hk
    exact (siegel_family_valued_extension_condition.exists_bounded_support_cutoff h_lt_1130 hlt_103 ((hP n).2.2.2.1 t)).1 k hk'.1
  have h_le_3839 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083 := by
    intro n t b k hk
    have hk' : h_loc_5355 n t b k ≠ 0 ∧ h_loc_8718 n := by
      by_cases hn : h_loc_8718 n
      · exact ⟨by simpa [D, h_loc_2239, hn] using hk, hn⟩
      · exact absurd (by simp [D, h_loc_2239, hn]) hk
    exact (siegel_family_valued_extension_condition.exists_bounded_support_cutoff h_lt_1130 hlt_103 ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have h_le_1451 : ∀ n, 2 * is_admissible_complex_vector n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (is_admissible_complex_vector n : ℝ) ≤ x ^ a' := by
      have : ((is_admissible_complex_vector n + Int_101 n : ℕ) : ℝ) = is_admissible_complex_vector n + Int_101 n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ Int_101 n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * is_admissible_complex_vector n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := h_le_6044
      rw [h_arg_11479] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have h_loc_5194 : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_loc_2816 : siegel_family_valued_extension_condition.GaloisSupportBounds D h_loc_4083 K₀ η β :=
    ⟨hlt_103, h_le_472, h_le_7328, h_le_3339, h_le_3839, by linarith, h_loc_5194, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if h_loc_8718 n then siegel_family_valued_extension_condition.polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (siegel_family_valued_extension_condition.galois_coordinate_value D h_loc_4083) D.ρ τ b n j
    else 0
  have adj_101 : adjoint_relation_of_local_coordinates ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos adjoint_relation_of_local_coordinates) h_le_1823; rwa [Real.log_exp] at this
  refine ⟨Real.log x, adj_101, η, hlt_103, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if h_loc_8718 n then _ else 0) ∧ (if h_loc_8718 n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact siegel_family_valued_extension_condition.weighted_count_nonneg D h_loc_4083 h_le_472 τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if h_loc_8718 n then _ else 0) = 0
    split_ifs with hn
    · refine siegel_family_valued_extension_condition.weighted_count_tail_bound D h_loc_4083 (fun n t k h => (h_le_3339 n t k h).1) τ b n k ?_
      have h1 : ((h_loc_4083 : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (h_loc_4083 : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 hlt_103.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : h_loc_8718 n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          siegel_family_valued_extension_condition.polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (siegel_family_valued_extension_condition.galois_coordinate_value D h_loc_4083) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have blo_104 : h_loc_4083 ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (h_loc_4083 : ℝ) ≤ β / η := by
        rw [le_div_iff₀ hlt_103]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, siegel_family_valued_extension_condition.weighted_count_sum_le D hlt_103 n (fun t k h => h_le_3339 n t k h) (hP n).1 _ blo_104 τ b]
    have h_loc_18941 : c₁ * n ≤ weighted_multiplicity_sum_1 β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = bounded_analytic_chart_of_prime n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [h_loc_4883 n hn] at h1
    have h_ne_zero_467 : 2 ^ m ≤ 2 * (Q n * is_admissible_complex_vector n) := by
      have h1 : 2 ^ m < 2 ^ m / is_admissible_complex_vector n * is_admissible_complex_vector n + is_admissible_complex_vector n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / is_admissible_complex_vector n * is_admissible_complex_vector n)
      have h2 := h_le_1451 n
      generalize 2 ^ m / is_admissible_complex_vector n * is_admissible_complex_vector n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [h_loc_8037]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h_loc_4504 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.is_admissible_complex_vector n : ℕ) : ℝ) := by exact_mod_cast h_ne_zero_467
    rw [hF]
    have h_loc_2946 : (1 : ℝ) / 2 ≤ ((D.Q n * D.is_admissible_complex_vector n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.is_admissible_complex_vector n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * weighted_multiplicity_sum_1 β₁ η (D.g n) :=
        mul_le_mul h_loc_2946 h_loc_18941 (by positivity) (by positivity)
  · intro ι _ scaled_pair_sum num start hnum h_mem_156 hdisj
    have h_loc_4039 : ∀ i, h_loc_8718 (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : scaled_interval_sum η φ scaled_pair_sum num start = scaled_interval_sum η
        (siegel_family_valued_extension_condition.polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (siegel_family_valued_extension_condition.galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start := by
      funext τ u
      unfold scaled_interval_sum
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (h_loc_4039 i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right log_height_linear_family.le hx1.le
    have hs0 := h_loc_4613 h le_rfl hhx
    have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have hme_102 : sc.T = x ^ (c : ℝ) := by rw [h_loc_8028, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have h_le_6259 : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = cartan_type_d_apply := by
      rw [h_arg_12135]
      exact congrArg (fun H : com_125.Field.MaskedCoefficientBounds L => ((Fintype.card H.D : ℕ) : ℝ)) h_loc_1657
    have h_loc_10005 : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [h_le_367, hex, this]
    have h_le_2088 : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq h_loc_10005
    have h_loc_24421 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, nonnegative_function_family_bound sc.n (a τ)) →
        (∀ τ, g.is_ball_bound (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.scaled_measure_family sc q a) := by
      intro a ha hon hle
      have h_le_363 : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [hme_102]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le h_le_5385)
      have h_le_4813 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [h_loc_12435, Real.exp_log hx0, h_loc_8028]
        exact hxc
      obtain ⟨hW, hG, h_mem_1684⟩ := h_lt_654 g le_rfl hhx h_le_363 h_le_4813
      have hq := (h_lt_450 sc.Y h hs0.log_scale_le_3 log_height_linear_family h_loc_16671)
      refine h_le_2117 w sc g (le_of_eq hex.symm) hW hG h_le_2088 h_mem_1684 a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, h_loc_8028]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, h_loc_10005, h_loc_8028]
        exact_mod_cast hq.2
      · rw [hD, h_loc_8028]
        exact_mod_cast h_loc_17165
    have h_loc_5709 : ((h_loc_4083 : ℕ) : ℤ) = integer_scale_cutoff β₁ η := by
      rw [h_arg_7562, siegel_family_valued_extension_condition.separation_threshold]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg h_lt_1130.le hlt_103.le))
    have h_loc_1800 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        GaloisScaleEstimate w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.is_admissible_complex_vector n) ⊕ Fin (D.Int_101 n),
          w.scaled_measure_family sc ((fun _ => q) ν)
            fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g n) (D.g' n) τ ν τ')) h' η,
        scaled_measure_bound w J (x ^ a')
          (h' * (∑ ν : Fin (D.is_admissible_complex_vector n) ⊕ Fin (D.Int_101 n), ∑ τ' : L ≃ₐ[ℚ] L,
              RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g n) (D.g' n) τ ν τ')) η n 0 h_loc_4083) *
              Real.log q +
            D.is_admissible_complex_vector n * h' * n ^ 2 * (has_scaled_derivative_denominators * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : h_loc_8718 n := ⟨hn1, hn2⟩
      have hgn : D.g n = bounded_analytic_chart_of_prime n := by funext t k; exact if_pos hn
      have h_loc_9990 : D.g' n = h_loc_5355 n := by funext t b k; exact if_pos hn
      rw [hgn, h_loc_9990]
      intro J
      have h_loc_6995 := (hP n).2.2.2.2.2.2 w h_loc_1657 sc h'
        (siegel_family_valued_extension_condition.galois_scale_estimate_mono L (le_of_max_le_left h_le_5097) hx1.le hs') τ q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one J
      rw [h_loc_4883 n hn] at h_loc_6995
      refine siegel_family_valued_extension_condition.finite_family_error_transfer L h_loc_6995 le_rfl ?_ le_rfl
      rw [h_loc_5709]
      have h_le_1659 : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _) hs'.scale_pow_le_2
      have h_loc_6540 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have h_le_4945 : 0 ≤ Real.log n := Real.log_nonneg h_loc_6540
      gcongr
      exact le_max_left _ _
    have h_le_6174 : x ^ (-galois_integral_label) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [h_arg_3648]; linarith [abs_nonneg a'])).trans h_arg_2307
    have h_loc_18400 := hle_105 x h_le_4121 η h_le_6174 h_le_900 K h_loc_12435 w h_loc_1657 sc h
      (siegel_family_valued_extension_condition.galois_scale_estimate_mono L (le_of_max_le_right h_le_5097) hx1.le hs0) q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := hs0.extension_set_le.trans (by rw [h_loc_8028]; exact h_le_6259)
    have h_le_2120 : w.extension_set_of_finset ≤ Real.log x := by
      rcases le_or_gt w.extension_set_of_finset 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.extension_set_le
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.bound_trans_eq
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_le_3732
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have h_loc_15056 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * has_scaled_derivative_denominators) / Real.sqrt x ≤ x ^ ε := by
      have combined_bound_eq : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ pol_110 (by omega : 3 ≤ c)).trans hs0.scale_pow_le_2
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos log_height_linear_family hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left combined_bound_eq h_lt_1079.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact siegel_family_valued_extension_condition.indexed_growth_integral_estimate L w sc g q D hx1 rfl rfl h_loc_12435 h_loc_2816 log_height_linear_family hε hδ h_loc_4856 h_le_2944 h_loc_4613 h_loc_24421 h_loc_1800
      (fun ν β' _ _ _ _ eval_sum_elim_eq_algebra_map_mul h1 h2 h3 st nm ψ h4 h5 abv_100 h7 h_loc_9582 D' J blo_104 => by
        refine (h_loc_18400 ν β' eval_sum_elim_eq_algebra_map_mul h1 h2 h3 st nm ψ h4 h5 abv_100 h7 h_loc_9582 D' J blo_104).trans ?_
        have h_loc_102 : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hlo_156 := mul_le_mul_of_nonneg_right (le_max_left h_arg_9827 0) h_loc_102
        linarith)
      (fun n => ⟨(hP n).1, by rw [h_loc_8037]; exact h_le_1451 n⟩)
      (fun n => by show 2 ^ m / is_admissible_complex_vector n = _; rw [h_loc_8037])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      h_le_472 h_le_6544 h_ne_zero_1056 le_rfl h_le_69 (by rw [h_loc_8037]; exact coordinate_polynomial_5) (by rw [h_loc_8037]; exact h_loc_20465)
      (by rw [h_loc_8037, hme_102]; exact h_loc_6340)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ is_admissible_complex_vector 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (Int_101 0) : (0 : ℝ) ≤ _)])
      extension_size_le h_le_2120 hΛ (by rw [hme_102]; exact hlo_101)
      (fun n hn => h_le_8329.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * has_scaled_derivative_denominators * Real.log x ≤ δ / 2 * n :=
          h_loc_23701.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * has_scaled_derivative_denominators * Real.log x ^ 2 = (d * has_scaled_derivative_denominators * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 h_lt_1079.le
          _ = δ / 2 * Real.log x * n := by ring)
      h_arg_5665 h_loc_15056 ι scaled_pair_sum num start h_loc_4039 h_mem_156 hdisj

end ExtendedRiemannHypothesis_1
