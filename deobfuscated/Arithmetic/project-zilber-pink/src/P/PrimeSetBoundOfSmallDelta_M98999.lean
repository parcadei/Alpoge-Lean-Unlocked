module

public import P.GaloisPrimeWeight_M29208
public import P.CutoffSubLeExpSub_M17011

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField

theorem prime_set_bound_of_small_delta {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (h_loc_20222 : measure_profile_condition sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2) (h : shift_set_condition sh 𝒬 δ) :
    shift_density_condition sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := h_loc_20222
  have h_loc_10928 : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have h_lt_43 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x h_loc_16694 h_le_4204 hx2 q hq hlo_100 h_loc_18040 c S hS
  obtain ⟨Z, int_109, x', h_loc_19464, h_arg_3009, height_linear_forms_le⟩ := h_loc_16694 q hq hlo_100 h_loc_18040 c
  set ε := x ^ (-δ) with h_arg_3884
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have tangent_size_one_of_height_axioms : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have h_loc_18560 : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le tangent_size_one_of_height_axioms
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := h_loc_19464
  have h_le_596 : 1 ≤ x' := hx1.trans h_loc_18560
  have h_le_2045 : 0 < x' := by linarith
  have h_loc_24386 : 0 < X := by linarith
  have map_zeta_ratio : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with h_arg_4597
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with h_arg_14530
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have h_le_5993 : ∑ p ∈ S₂, sh c p * Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (prime_scale_1 (x / p) / x - prime_scale_1 (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (prime_scale_1 (x / p) / x - prime_scale_1 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := prime_scale_ratio_sub_nonneg hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_loc_10928 c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log X) v) * finite_set_weight_1 S₂ v :=
          prime_scale_diff_eq_integral (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          integral_log_tail hx1 hX1 map_zeta_ratio (finite_prime_sum_nonneg S₂)
            (fun v => (finite_prime_sum_le_count_scale hS₂ v).trans (prime_count_scale_exp_le v)) fun v wed_100 => by
              unfold finite_set_weight_1
              refine Finset.sum_eq_zero fun p hp => ?_
              have h_loc_22801 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) h_loc_22801
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (X / p) / X) =
      sh c p * Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') +
      sh c p * Real.log p *
        (prime_scale_1 (x' / p) / x' - prime_scale_1 (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h_mem_2396 : ∑ p ∈ S₁, sh c p * Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (prime_scale_ratio_sub_nonneg hx1 h_loc_18560 (by exact_mod_cast hp.pos))
  have h_mem_1966 : ∑ p ∈ S₁, sh c p * Real.log p *
      (prime_scale_1 (x' / p) / x' - prime_scale_1 (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (prime_scale_1 (x' / p) / x' - prime_scale_1 (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (prime_scale_1 (x' / p) / x' - prime_scale_1 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := prime_scale_ratio_sub_nonneg h_le_596 h_arg_3009
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_loc_10928 c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (real_measure_kernel (Real.log x') v - real_measure_kernel (Real.log X) v) * finite_set_weight_1 S₁ v :=
          prime_scale_diff_eq_integral (fun p hp => (hS₁ p hp).pos) h_le_596 h_arg_3009
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          weighted_kernel_difference_bound h_le_596 h_arg_3009 (finite_prime_sum_nonneg S₁)
            fun v => (finite_prime_sum_le_count_scale hS₁ v).trans (prime_count_scale_exp_le v)
  have h_le_4204 : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_lt_179 : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul h_le_4204 int_109 (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have h_le_335 : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ h_le_2045]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have h_loc_16034 : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end com_125
