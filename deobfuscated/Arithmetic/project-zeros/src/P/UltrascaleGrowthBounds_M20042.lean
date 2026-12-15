module
public import P.BoundedAnalyticChartOfPrime_M45973
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

def extension_size_bound (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1)

structure UltrascaleGrowthBounds (extension_set_of_finset c : ℕ) (Θ : ℝ) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  hundred_le_theta : 10 ^ 9 ≤ Θ
  hundred_le_thirtieth_power : 10 ^ 5000 ≤ sc.T
  theta_pow_le_scale : ∀ n ≤ c, Θ ^ n ≤ sc.T
  mul_log_scale_le : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ Θ ^ (-(c : ℝ))
  error_le_theta_rpow : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  two_le_size : 2 ≤ M
  step_bound : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  succ_mul_le_energy_one : (m : ℝ) ^ 2 ≤ Θ
  period_index_le_exp : N ≤ 2 * Θ
  exp_succ_sub_exp_nonneg : 0 ≤ len
  exponential_scale_bound : len ≤ N
  one_le_initial : 1 ≤ e 0
  eqv_mono : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  error_le : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  scale_pow_le_current_index_1 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 ≤ (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ)
  jet_submodule_le : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20)
  scale_power_mul_succ_le : Θ ^ ((c : ℝ) / 2) ≤ ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ)
  abs_mul_symplectic_le : ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) ≤ sc.T
  varpi_nonneg : 0 ≤ scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))
  log_measure_le_rpow : scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) = window_scale h Θ / bounded_analytic_chart_of_prime extension_set_of_finset Θ
  two_le_order : h / Θ ^ (4 * extension_set_of_finset + 10) ≤ (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)
  le_of_maximal_lie_bound : (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * extension_set_of_finset + 10)

theorem finite_family_induction_bound (extension_set_of_finset c : ℕ) (hc : 10 ^ 6 * (extension_set_of_finset + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have h_le_3767 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_le_5806
  have h_le_6772 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := env.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_18456 : Θ ^ c ≤ sc.T := env.power_le_tensor_height
  have hme_102 : sc.T ^ c ≤ h := env.cubic_splitting_bound
  have log_height_linear_family : 0 ≤ h := le_trans (pow_nonneg adj_101.le _) hme_102
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact h_loc_18456
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have extension_size_le : ((4 * extension_set_of_finset + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (extension_set_of_finset + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ extension_set_of_finset := Nat.cast_nonneg extension_set_of_finset
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_loc_9908 : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have h_loc_6340 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 h_loc_3903
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.aeval_sum_eq_zero_iff_coeff]; exact_mod_cast he0
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_loc_24478 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.error_le 0 (Nat.zero_le _))
  have h_le_5057 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) par_101) (H.error_le s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.field_tower_derivation_property_of_uniformity k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.error_le s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) h_le_3767.le]
  have h_le_4055 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_21114 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.lower_scale_ge
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.one_le_log_scale_1)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul h_le_3767.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 = Θ ^ (4 * extension_set_of_finset + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ h_le_5806
  have h_loc_22281 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 ≤ (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := by unfold bounded_analytic_chart_of_prime; exact Nat.le_ceil _
  have hkle : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20) := by
    unfold bounded_analytic_chart_of_prime; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have matrix_comparison_of_local_data : (0 : ℝ) < bounded_analytic_chart_of_prime extension_set_of_finset Θ := lt_of_lt_of_le one_pos (hx1.trans h_loc_22281)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add h_le_3767]; congr 1; ring
  have h_loc_2316 : 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ 4 * Θ ^ (4 * extension_set_of_finset + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * extension_set_of_finset + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * extension_set_of_finset + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * extension_set_of_finset + 21 = (4 * extension_set_of_finset      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          h_le_5806 extension_size_le
  have blo_104 : Θ ^ ((c : ℝ) / 2) ≤ ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) := by
    unfold ultrascale_bound_1
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h_loc_2316 (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.bound_eq_trans
    · exact (Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)).trans hPc
  have h_loc_16021 : 0 < ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) := lt_of_lt_of_le (by positivity) blo_104
  have hϖ : scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) = J at blo_104 h_loc_16021 ⊢
    unfold scale_function
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt h_loc_16021.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have exh_100 : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div h_loc_16021.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt blo_104
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_le_3767.le] at h1
      have finite_prime_condition_of_max_valuation_diff : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [finite_prime_condition_of_max_valuation_diff]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add h_le_3767, ← Real.rpow_add h_le_3767]; congr 1; ring
    have h_le_6587 : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := extension_size_le; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := h_le_6772
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le h_le_5806 h1
    have h_loc_3471 : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right h_le_6587 hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ h_loc_16021]
    exact h_loc_3471
  have h_le_6593 : 0 ≤ window_scale h Θ := by unfold window_scale; positivity
  have ht : (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) = window_scale h Θ / bounded_analytic_chart_of_prime extension_set_of_finset Θ := by
    show (((window_scale h Θ / bounded_analytic_chart_of_prime extension_set_of_finset Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg h_le_6593 (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * extension_set_of_finset + 10) := by positivity
  have hsplit : Θ ^ (4 * extension_set_of_finset + 20) = Θ ^ (4 * extension_set_of_finset + 10) * Θ ^ 10 := by ring
  have h_loc_6494 : h / Θ ^ (4 * extension_set_of_finset + 10) ≤ (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP matrix_comparison_of_local_data]
    unfold window_scale
    calc h * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ h * (2 * Θ ^ (4 * extension_set_of_finset + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle log_height_linear_family
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * extension_set_of_finset + 10) := by rw [hsplit]; ring
  have h_le_5982 : (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * extension_set_of_finset + 10) := by
    rw [ht, div_le_div_iff₀ matrix_comparison_of_local_data hP]
    unfold window_scale
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * extension_set_of_finset + 10) = 2 * h * Θ ^ (4 * extension_set_of_finset + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left h_loc_22281 (by positivity)
  exact
    { hundred_le_theta := hΘ
      hundred_le_thirtieth_power := continuous_matrix_eq_2
      theta_pow_le_scale := fun n hn => (pow_le_pow_right₀ h_le_5806 hn).trans h_loc_18456
      mul_log_scale_le := h_loc_21114
      T_pow := fun n hn => (pow_le_pow_right₀ pol_110 hn).trans hme_102
      inv_sq_pos := env.inv_sq_pos
      scale_eq_4 := env.scale_eq_4
      error_le_theta_rpow := ho₁
      two_le_size := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 h_le_4055) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      step_bound := by
        rw [hcard]
        have h1 := H.step_bound
        push_cast at h1
        linarith
      succ_mul_le_energy_one := h_loc_24478
      period_index_le_exp := hS.trans hX
      exp_succ_sub_exp_nonneg := Nat.cast_nonneg _
      exponential_scale_bound := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      one_le_initial := he0
      eqv_mono := fun s hs => ⟨hmono s hs, H.linear_count_le_log_cube s hs⟩
      error_le := h_le_5057
      scale_pow_le_current_index_1 := h_loc_22281
      jet_submodule_le := hkle
      scale_power_mul_succ_le := blo_104
      abs_mul_symplectic_le := by unfold ultrascale_bound_1; exact min_le_right _ _
      varpi_nonneg := by unfold scale_function; exact Real.sqrt_nonneg _
      log_measure_le_rpow := hϖ
      t_eq := ht
      two_le_order := h_loc_6494
      le_of_maximal_lie_bound := h_le_5982 }

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
