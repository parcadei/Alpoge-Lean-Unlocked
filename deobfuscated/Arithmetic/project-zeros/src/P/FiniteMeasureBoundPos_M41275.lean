module
public import P.SumLogBlockBoundsLe_M38359
public import P.DepthLeExp_M22506

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1 MeasureTheory Set
open scoped ENNReal

theorem interval_profile_le {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * measure_bound B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * measure_bound B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold measure_bound
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem interval_profile_pos {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * measure_bound B - 4 * B * μ / m - 4 * measure_bound B * (j + 5)) :
    1 + 8 * measure_bound B - 4 * B * μ / m - 4 * measure_bound B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have submodule_independence : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : measure_bound B * (2 * B + 2) = 1 := by
    unfold measure_bound; field_simp
  have he0 : 0 < measure_bound B := by unfold measure_bound; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * measure_bound B * j + 12 * measure_bound B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left submodule_independence he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem measure_bound_pos_1 (B : ℕ) : 0 < measure_bound B := by
  unfold measure_bound; positivity

theorem finite_measure_bound_eq (B : ℕ) : add_five_div_add_one B = 1 + 8 * measure_bound B := by
  unfold add_five_div_add_one measure_bound
  field_simp
  ring

theorem coe_finite_measure_bound (B₁ : ℕ) : (finite_measure_bound_3 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold finite_measure_bound_3; push_cast; ring

private theorem finite_measure_bound_pos (B₁ : ℕ) : (0 : ℝ) < finite_measure_bound_3 B₁ := by
  rw [coe_finite_measure_bound]; positivity

theorem lintegral_profile_le {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), projective_weight_sum_3 m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), projective_weight_sum_3 m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold projective_weight_sum_3
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, integral_inv_eq_log_succ_ratio hm hμ hB, mul_comm]

theorem log_mul_le_lintegral_profile {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), projective_weight_sum_3 m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, integral_inv_eq_log_succ_ratio hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), projective_weight_sum_3 m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold projective_weight_sum_3
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem window_index_bounds (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (window_weight B₁ B μ - 4 * measure_bound B * (i + 1 / 2) - measure_bound B) 0) ^ 2 ≤
        8 * measure_bound B * exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i ∧
      8 * measure_bound B * exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i ≤
        (max (window_weight B₁ B μ - 4 * measure_bound B * i) 0) ^ 2 := by
  have submodule_independence : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / finite_measure_bound_3 B₁ := by
    have := finite_measure_bound_pos B₁
    positivity
  have hle : window_weight B₁ B μ ≤ add_five_div_add_one B := by
    unfold window_weight
    exact max_le (by linarith) (by unfold add_five_div_add_one; positivity)
  have hτ : add_five_div_add_one B ≤ 7 / 3 := by
    unfold add_five_div_add_one
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine positive_part_sq_le_of_large_index hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := measure_bound_pos_1 B; positivity)]
  calc window_weight B₁ B μ ≤ add_five_div_add_one B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * measure_bound B) := by
      unfold add_five_div_add_one measure_bound
      field_simp
      ring

theorem log_one_add_inv_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem window_weight_bound (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
      exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i := by
  have := measure_bound_pos_1 B
  exact mul_nonneg (mul_nonneg (log_one_add_inv_nonneg B) (by positivity))
    (uniform_auxiliary_parameter_nonneg _ _ _ i)

theorem filtration_mass_le_indexed {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    antitone_data_of_finite_filtration (finite_measure_bound_3 B₁) (j * μ) μ ≤ ENNReal.ofReal (indexed_mass_bound B₁ μ i) := by
  have hm := finite_measure_bound_pos B₁
  rw [projective_interval_sum (coe_finite_measure_bound B₁) hμ hj, indexed_mass_bound,
    ENNReal.ofReal_sum_of_nonneg fun B _ => window_weight_bound B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have submodule_independence : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (lintegral_profile_le hm hμ (by omega) j
    fun u hu => interval_profile_le hm hμ B j hu).trans ?_
  have he := measure_bound_pos_1 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / finite_measure_bound_3 B₁ - 4 * j * measure_bound B ≤
      window_weight B₁ B μ - 4 * measure_bound B * (i + 1 / 2) - measure_bound B := by
    have h1 : add_five_div_add_one B - 4 * B * μ / finite_measure_bound_3 B₁ ≤ window_weight B₁ B μ := le_max_left _ _
    rw [finite_measure_bound_eq] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * measure_bound B)]
  refine mul_le_mul_of_nonneg_left ?_ (log_one_add_inv_nonneg B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (window_index_bounds B₁ submodule_independence hμ i).1

theorem indexed_mass_le_filtration {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (indexed_mass_bound B₁ μ i) ≤ antitone_data_of_finite_filtration (finite_measure_bound_3 B₁) (j * μ) μ := by
  have hm := finite_measure_bound_pos B₁
  rw [projective_interval_sum (coe_finite_measure_bound B₁) hμ hj, indexed_mass_bound,
    ENNReal.ofReal_sum_of_nonneg fun B _ => window_weight_bound B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have submodule_independence : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := measure_bound_pos_1 B
  refine le_trans ?_ (log_mul_le_lintegral_profile hm hμ (by omega) j
    (a := max (window_weight B₁ B μ - 4 * measure_bound B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * measure_bound B)]
    exact mul_le_mul_of_nonneg_left (window_index_bounds B₁ submodule_independence hμ i).2 (log_one_add_inv_nonneg B)
  · intro u hu
    rcases le_or_gt (window_weight B₁ B μ - 4 * measure_bound B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h_lt_93 : 0 < window_weight B₁ B μ := by nlinarith
      have hx : 0 < add_five_div_add_one B - 4 * B * μ / finite_measure_bound_3 B₁ := by
        by_contra hc
        push_neg at hc
        have : window_weight B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : window_weight B₁ B μ = 1 + 8 * measure_bound B - 4 * B * μ / finite_measure_bound_3 B₁ := by
        rw [← finite_measure_bound_eq]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := interval_profile_pos hm hμ submodule_independence j hu (by linarith)
      linarith

theorem filtration_le_indexed_mass {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    antitone_data_of_finite_filtration (finite_measure_bound_3 B₁) (i * μ) μ ≤ ENNReal.ofReal (indexed_mass_bound B₁ μ i) :=
  filtration_mass_le_indexed hμ hi (by omega)

theorem mass_le_shifted_filtration {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (indexed_mass_bound B₁ μ i) ≤ antitone_data_of_finite_filtration (finite_measure_bound_3 B₁) (((i : ℝ) - 5) * μ) μ := by
  have := indexed_mass_le_filtration (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end com_125.ValuativeRankOneBounds
