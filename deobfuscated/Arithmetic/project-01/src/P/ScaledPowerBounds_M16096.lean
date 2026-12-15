import P.ModelLiftingPrinciples_M89658

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

private theorem parameter_bounds_of_product_le {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_loc_3705 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_loc_18083 : 0 < Q ^ 100 := by positivity
  have h_le_2823 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_loc_18083
  have h_le_4957 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_le_8450 : Q ≤ Q ^ 100 := le_self_pow h_loc_3705 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_loc_3705 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_loc_7462 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem scaled_power_bounds_1 {J u v x z : ℝ} (hu : 0 < u) (wed_100 : v ≤ u ^ 4) (blo_104 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_lt_332 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_lt_332).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_lt_332, mul_comm J]
    exact mul_le_mul_of_nonneg_right wed_100 blo_104
  exact ⟨hx, by linarith, h1⟩

private theorem dyadic_approximation_bounds {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_arg_6417 : 8 * x * u ^ 4 ≤ z) (h_mem_2367 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_loc_8439 : 0 ≤ z := le_trans (by positivity) h_arg_6417
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_loc_8439 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem finite_sum_estimate : index_block_core_compatibility_condition := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_le_2579, hV, hUt⟩ := hP.hundred_le_Q
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨blo_104, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_loc_3196, h_loc_5218⟩ := parameter_bounds_of_product_le hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_loc_7648⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_loc_10340 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_1175 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_loc_6260 : (n : ℝ) ≤ U := by exact_mod_cast h_le_2579.trans h_loc_3196
  have h_loc_16199 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_loc_5218
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have pol_110 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_loc_10340.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.PrimeResidueEstimates.residue_index n * 530 := by
    unfold E.PrimeResidueEstimates.residue_index
    omega
  have differential_compatibility_5 : t ^ 4 ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hK).trans hKW
  have h_loc_1829 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_loc_16547 : t ≤ t ^ 2 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have admissible_polynomial_condition_1 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_loc_1829.trans h_loc_16547) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := differential_compatibility_5
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) admissible_polynomial_condition_1
  have h_mem_788 : J ≤ V * J := le_mul_of_one_le_left h_loc_16021 (by linarith)
  have h_loc_1876 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_loc_6250 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_6639 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [prime_scale_grid, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 le_rfl (by linarith)
    · exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ pol_110 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := dyadic_approximation_bounds (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 h1 h2
  · have hcard : (prime_scale_grid p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold prime_scale_grid
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => ArithmeticScaleData.complex_matrix_reduction_consequences (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ pol_110 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_loc_5218 hp₂
      omega
    have h_loc_11165 : ((prime_scale_grid p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have height_bound_prod : 100 * (n : ℝ) * (prime_scale_grid p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_loc_11165 (Nat.cast_nonneg _) (by positivity)
    have abv_100 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_le_2297 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have height_affine_pair_le : t ≤ t ^ 3 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
