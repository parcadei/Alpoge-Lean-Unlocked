import P.CutoffDistLeOfRowBounds_M60317
import P.LargeParameterBoundAdd_M40161
import P.PrimeLipschitzCriteria_M44023

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem square_root_error_bound_1 {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

theorem residue_valuation_comparison_1 (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.prime_measure_weight_condition q ω) :
    point_weight_condition K q (R.dis_101 q m) R.valuation_comparison_of_linear_forms ω (R.prime_weight_point q m ω) := by
  intro x hx
  have pro_100 := (LevelParameters.smooth_homogeneous_pair h (Z' := R.valuation_comparison_of_linear_forms) 1 R.adapted_coordinate_data (fun α => (tagged_coordinate_size_and_weight h _).2)
    (coordinate_card_bounds h hs).2.2).2.1
  have h_loc_17721 : ∀ β : FilteredNilpotentGenerators dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) with e | e <;> simp [e, hs.tau_le_one]⟩
  have h_le_1270 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_pow_le_pow_1 (show 23 < 59 by norm_num)
    have := h.one_le_scale_pow 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.hundred_le_Q]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have rational_representation_exists : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_pow_le_pow_1 (show 10 < 59 by norm_num)
    omega
  have h_loc_10688 := ((R.lie_representation_data ω).large_parameter_comparison h pro_100 (hx.local_data_add_nsmul h (K.Q ^ 13)) (by norm_num) le_rfl h_le_1270).1
  have hxx := (hx.large_parameter_comparison h pro_100 hx le_rfl le_rfl rational_representation_exists).2.2.1
  have h_loc_11894 := weighted_matrix_average_le h hs ω hω
  have hwt := (prime_cutoff_weight_bounds h hs 1 0 _ h_loc_17721).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.one_le_prime_sum_constant
  have hL := h.prime_sum_constant_pos
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.prime_sum_constant ≤ (K.Q : ℝ) ^ i * K.prime_sum_constant := by
    have := h.hundred_mul_pow_le_pow hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have eval_append_rename_right (i : ℕ) : K.number_field_rank_parameter i ≤ K.prime_sum_constant :=
    (h.log_scale_antitone (Nat.zero_le i)).trans_eq K.log_bound_zero
  have h_loc_2211 : ((K.Q ^ 13 : ℕ) : ℝ) * K.number_field_rank_parameter 50 = K.number_field_rank_parameter 37 := by
    rw [Nat.cast_pow]; exact h.pow_mul_log_bound_shift rfl
  have h_loc_8636 : K.prime_sum_constant_3 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) = K.number_field_rank_parameter 11 * K.J := by
    simp only [LevelParameters.prime_sum_constant_3, LevelParameters.log_bound_eq_prime_sum_div_pow]; field_simp
  have frame_sub_ne_zero : 100 * K.number_field_rank_parameter 11 ≤ K.number_field_rank_parameter 10 := h.hundred_mul_scale_le (by norm_num)
  have h_loc_145 := h.log_scale_pos 11
  have ha : isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.prime_sum_constant := by
    linarith [(abs_le.1 hxx).2, eval_append_rename_right 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) ≤ (K.Q : ℝ) ^ 2 * K.prime_sum_constant := by
    rw [← Mri_100.filtration_value_smul]
    refine (Mri_100.dist_normalize_le_of_zero (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 h_loc_10688).2, eval_append_rename_right 60, eval_append_rename_right 37, hQl two_pos]
  have ht : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ (K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 2 * K.prime_sum_constant := by
    have h₁ : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) +
        isi_100 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) := dist_triangle _ _ _
    rw [MetricCone.gauss_valuation_smul, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have exh_100 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_loc_15828 : (m : ℝ) * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 :=
    hg.hi.trans (sub_le_self _ h.degree_cost_le_iterate.1)
  have h_loc_1625 : (K.Q : ℝ) ^ 13 * K.prime_sum_constant_3 = K.J := h.power_mul_prime_sum_constant_eq_target
  have h_le_1568 : K.number_field_rank_parameter 11 * K.J ≤ K.number_field_rank_parameter 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) blo_104.le
  constructor
  ·
    have hd : dist (R.prime_weight_point q m ω) (R.dis_101 q m) ≤ m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation := by
      unfold PrimeMeasureConfiguration.prime_weight_point PrimeMeasureConfiguration.dis_101
      rw [MetricCone.smul_metric_cone_box]
      refine ((A.pl q).filtration_projection_properties _ _).1.trans_eq ?_
      rw [← Foundations.valuation_projection_add_1, dist_comm, MetricCone.dist_add_right_1, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.prime_weight_point q m ω) (R.dis_101 q m)
        ≤ m * Real.log (q : ℕ) * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd exh_100.le
      _ ≤ K.prime_sum_constant_3 * ((K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 2 * K.prime_sum_constant) :=
          mul_le_mul h_loc_15828 ht (matrix_norm_nonneg _) hL.le
      _ = K.J * isi_100 x.exists_maximal_ideal_of_valuation + K.number_field_rank_parameter 11 * K.J := by rw [mul_add, h_loc_8636, ← h_loc_1625]; ring
      _ ≤ K.J * (isi_100 x.exists_maximal_ideal_of_valuation + K.number_field_rank_parameter 10) := by linarith
  ·
    intro v
    have wed_100 := matrix_norm_nonneg v.exists_maximal_ideal_of_valuation
    unfold PrimeMeasureConfiguration.prime_weight_point PrimeMeasureConfiguration.dis_101
    rw [MetricCone.smul_metric_cone_box]
    have g1 := PrimeCounting_1.prime_lipschitz_criteria.difference_eq_sum_self_pairings A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at g1
    have g2 := PrimeCounting_1.prime_lipschitz_criteria.prime_place_weight A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.left_representation.1.1
      (R.lie_representation_data ω).1.1 R.left_representation.1.2.1 (R.lie_representation_data ω).1.2.1 (h.one_le_scale_pow 24)
    push_cast at g2
    have hcol : A.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * PrimeCounting_1.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have h_le_3767 := matrix_norm_nonneg (R.Θ ω).exists_maximal_ideal_of_valuation
    have hsq := square_root_error_bound_1 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) := by
      have h_le_6153 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.q_pow_pos 30)).2 (h.one_le_scale_pow_1 30)
      have h12 : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) := by
        rw [div_le_iff₀ (h.q_pow_pos 12)]
        have := mul_le_mul_of_nonneg_left ha (h.q_pow_pos 13).le
        have := mul_le_mul_of_nonneg_right (h.scale_pow_mono (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.prime_sum_constant by linarith)
        linarith
      linarith [hQl two_pos]
    have h_loc_4251 :
        Real.log (q : ℕ) * (isi_100 v.exists_maximal_ideal_of_valuation * √(2 * PrimeCounting_1.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.number_field_rank_parameter 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg exh_100.le wed_100)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h_loc_15828 hb (by positivity) hL.le) wed_100
      rw [← h_loc_8636]
      linarith
    have hip := MetricCone.pairing_sub_le_dist_mul_norm v.exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) (R.Θ ω).exists_maximal_ideal_of_valuation
    rw [MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast, dist_comm] at hip
    have h_loc_6222 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul h_loc_15828 (mul_le_mul_of_nonneg_left hδ wed_100) (mul_nonneg wed_100 dist_nonneg)
      hL.le).trans_eq (show _ = isi_100 v.exists_maximal_ideal_of_valuation * (K.number_field_rank_parameter 11 * K.J) by rw [← h_loc_8636]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.cancel_scale_powers _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.q_pow_pos 13).le
      have h₂ := mul_le_mul_of_nonneg_left h_loc_15828 (h.q_pow_pos 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.prime_sum_constant) ≤ K.number_field_rank_parameter 11 * K.J := by
      calc _ = K.number_field_rank_parameter 46 * K.J := by rw [LevelParameters.log_bound_eq_prime_sum_div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.log_scale_antitone (by norm_num)) blo_104.le
    have h_loc_19887 : -(isi_100 v.exists_maximal_ideal_of_valuation * (K.number_field_rank_parameter 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.Q * K.prime_sum_constant)) :=
            mul_le_mul hN ((MetricCone.abs_bilinear_form_le_1 _ _).trans (mul_le_mul_of_nonneg_left ha wed_100))
              (abs_nonneg _) (by positivity)
        _ = isi_100 v.exists_maximal_ideal_of_valuation * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.prime_sum_constant)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε wed_100
    have h_loc_12663 := mul_le_mul_of_nonneg_left frame_sub_ne_zero (mul_nonneg wed_100 blo_104.le)
    have backward_orbit_level_compatibility := mul_le_mul_of_nonneg_left g1 exh_100.le
    have h_loc_14798 := mul_nonneg wed_100 (mul_pos h_loc_145 blo_104).le
    push_cast at h_loc_6222 hdist
    linarith

end PrimePowerLogWindow

end ExplicitBounds_1.RationalUltrascale
