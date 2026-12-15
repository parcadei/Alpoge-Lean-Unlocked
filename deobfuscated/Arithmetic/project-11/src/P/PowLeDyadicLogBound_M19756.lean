import P.FinsumOverFiberEqBaseAddIte_M38777
import P.ExistsFiniteCongruenceRepresentatives_M42109

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem pow_le_dyadic_log_bound (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem dyadic_log_bound_le_pow {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem discrete_residue_condition (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    prime_residue_condition_49 K q (R.dis_101 q m) R.valuation_comparison_of_linear_forms := by
  intro y e hy he h_loc_7696
  set Λ := R.dis_101 q m
  obtain ⟨g, hoff, hdist⟩ := hg.prime_power_condition_of_log_window h hs
  obtain ⟨-, -, -, -, number_field_bound_16, -, -, finite_bound_of_prime_residue, -⟩ := PrimeConfigurations.prime_condition_of_meromorphic_1 auxiliary_arithmetic_condition_holds
      residue_bound_1 meromorphic_valuation_condition_2.valuation_norm_condition_holds
  have hsym : PrimeConfigurations.prime_cutoff_condition_1 K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using finite_bound_of_prime_residue K.level R.I R.valuation_comparison_of_linear_forms g⁻¹ y e _ _ 1 h_loc_7696
      (level_prime_configuration h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := LevelParameters.integral_local_test_projection g hy.1
  have hY : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.hundred_le_Q
  have hk₁ := pow_le_dyadic_log_bound K.Q
  have hk₂ := dyadic_log_bound_le_pow hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have h_ne_zero_112 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have h_loc_18766 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have h_loc_20023 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have h_loc_24654 : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have h_le_8075 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.unimodular_lift_bound_2 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.unimodular_lift_bound_2 := h.low.1
  have hD := h.base_constant_pos
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.one_le_scale_pow_1 10) hρ
  have hc : 2 * K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.height_margin_inequality
      _ ≤ K.J := div_le_self h.scale_j_pos.le (h.one_le_scale_pow_1 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have h_loc_21879 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) ^ 2) ≤ K.level.height_error_term :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.height_error_term := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.residue_scale <
      K.level.finite_place_sum_bound.card := by
    apply h.lt_level_place_card
    have e₁ := h.hundred_mul_pow_le_pow (i := 1) (j := 10) (by norm_num)
    have e₂ := h.hundred_mul_pow_le_pow (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.residue_scale ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.prime_density_constant.1, h.prime_density_constant.2.1]
    rw [pow_one] at e₁
    nlinarith [h.one_le_scale_pow_1 10, h.one_le_mu, h.re_quadratic_form_pos]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J := by
    have := h.prime_constant_pos; have := h.scale_j_pos; positivity
  have ha' : 0 ≤ K.number_field_rank_parameter 60 * K.J := mul_nonneg (h.log_scale_pos 60).le h.scale_j_pos.le
  have main := number_field_bound_16 K.level R.I _ _ _ _ (hg.finsum_over_fiber_eq_base_add_ite h hs) ha ha'
    (div_nonneg h.scale_j_pos.le (h.q_pow_pos 60).le) h.prime_density_constant.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 h_le_8075 h_loc_21879 hsym he hcard
  rw [h_loc_24654, hnorm] at main
  have hvol : (A.pl q).compact_chart_density_gluing Λ = 0 := ((A.pl q).filtration_projection_properties ((m : ℝ≥0) • R.y₀) 0).2.1
  have h_loc_17885 : (A.pl q).compact_chart_density_gluing (g • Λ) = 0 := (A.density_smul q g _).1.trans hvol
  have hinv : PrimeCounting_1.prime_fiber_weight d q (g • Λ) (g • y) = PrimeCounting_1.prime_fiber_weight d q Λ y :=
    (PrimeCounting_1.finite_prime_bound_6 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((PrimeCounting_1.prime_norm_condition_holds_1 A d q _ _ h_loc_17885 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have homogeneous_component_mem_move : Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • Λ) Λ) ≤
      2 * K.number_field_rank_parameter 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation :=
    calc _ ≤ Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant) * isi_100 y.exists_maximal_ideal_of_valuation := by ring
      _ ≤ K.prime_sum_constant_3 * (2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant) * isi_100 y.exists_maximal_ideal_of_valuation := by
          have := h.prime_constant_pos
          gcongr
          linarith [hg.hi, h.degree_cost_le_iterate.1]
      _ = 2 * K.number_field_rank_parameter 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
          have h₁ := K.log_bound_shift_identity 0
          rw [zero_add, K.log_bound_zero] at h₁
          rw [← h.pow_mul_log_bound_shift (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * isi_100 y.exists_maximal_ideal_of_valuation) * h₁
  have blo_104 := h.scale_j_pos
  have hE : ∀ {i j : ℕ}, i ≤ j → K.number_field_rank_parameter j * K.J ≤ K.number_field_rank_parameter i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.log_scale_antitone hij) blo_104.le
  have hle_121 : ∀ {i j : ℕ}, i < j → 100 * (K.number_field_rank_parameter j * K.J) ≤ K.number_field_rank_parameter i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.hundred_mul_scale_le hij) blo_104.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / 2 ^ k ≤ K.number_field_rank_parameter 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.q_pow_pos 19) h_ne_zero_112
      _ = K.number_field_rank_parameter 11 * K.J := by
          have := h.re_quadratic_form_pos.ne'
          rw [K.log_bound_eq_prime_sum_div_pow]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / 2 ^ k + 2 * (K.number_field_rank_parameter 60 * K.J) +
      2 * K.number_field_rank_parameter 11 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation ≤ K.number_field_rank_parameter 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), hle_121 (i := 10) (j := 11) (by norm_num),
      mul_pos (h.log_scale_pos 11) blo_104]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J +
      2 * (K.number_field_rank_parameter 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J := by
    have hP : 0 < K.prime_sum_constant * K.J := mul_pos h.prime_constant_pos blo_104
    have b₁ : K.number_field_rank_parameter 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.log_bound_zero] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.one_le_scale_pow_1 8))).trans_eq (by ring)
    have b₂ := h.hundred_mul_pow_le_pow (i := 9) (j := 10) (by norm_num)
    have b₃ := h.hundred_mul_pow_le_pow (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.prime_sum_constant * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.prime_sum_constant * K.J) := by
          gcongr
          linarith [h.q_pow_pos 9]
      _ = (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J +
      2 * (K.number_field_rank_parameter 60 * K.J)) * K.level.residue_constant_2 ≤ K.number_field_rank_parameter 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J +
          2 * (K.number_field_rank_parameter 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.number_field_rank_parameter 49 * K.J := by
          have := h.re_quadratic_form_pos.ne'
          rw [K.log_bound_eq_prime_sum_div_pow]
          field_simp
  have c₃ : K.number_field_rank_parameter 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.number_field_rank_parameter 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.number_field_rank_parameter 60 * K.J := by
      rw [K.log_bound_eq_prime_sum_div_pow, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left blo_104.le h.one_le_prime_sum_constant
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      hle_121 (i := 40) (j := 41) (by norm_num), mul_pos (h.log_scale_pos 41) blo_104]
  linarith [mul_le_mul_of_nonneg_right hB he]

end PrimePowerLogWindow

end ExplicitBounds_1.RationalUltrascale
