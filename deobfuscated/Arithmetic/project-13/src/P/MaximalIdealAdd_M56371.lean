import P.SmoothTransitionChainRule_M87777
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.ExistsComputableGrowthExponent_M88990

open scoped NNReal
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem maximal_ideal_add {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem product_le_of_square_identity {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem smooth_transition_le_gradient_with_error : weierstrass_series_ideal := by
  intro A d q w Θ R N m witt_linear_map h_mem_681 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).compact_chart_density_gluing ((A.pl q).exists_fixed_tripotent_of_idempotent (m • w)) = 0 := ((A.pl q).filtration_projection_properties (m • w) (m • w)).2.1
  have monodromy_sup : scale_radius_condition_1 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := scale_radius_one_iff.2 (by simpa using hw.smul N)
  have mΘ : scale_radius_condition_1 Θ 1 ((N * R : ℕ) : ℝ) :=
    (scale_radius_one_iff.2 hΘ).scale_radius_mono (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.local_gradient_error_le one_pos (witt_linear_map.smul _) h_mem_681 monodromy_sup mΘ q _ hvol
  have h1 := ((A.pl q).pairing_le_and_dist_sq_le ((N : ℝ≥0) • w) (m • w)).1
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, bilinear_form_smul_invariant, pairing_self_eq_norm_sq] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_coordinate_le_mul_dist ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).exists_fixed_tripotent_of_idempotent (m • w)))).2
  rw [(A.pl q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul] at h2
  have h3 := (A.pl q).bound_smul m 0 Θ ((A.pl q).exists_fixed_tripotent_of_idempotent (m • w))
  rw [Mri_100.scalar_action_zero] at h3
  have hsq := norm_add_sq_1 ((N : ℝ≥0) • w.exists_maximal_ideal_of_valuation) Θ.exists_maximal_ideal_of_valuation
  rw [← Mri_100.filtration_value_smul, maximal_ideal_add, Mri_100.filtration_value_smul, gauss_valuation_smul, bilinear_form_smul_left] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_loc_7219 := product_le_of_square_identity (W := isi_100 w.exists_maximal_ideal_of_valuation) (B := isi_100 ((N : ℝ≥0) • w ⊞₂ Θ).exists_maximal_ideal_of_valuation)
      (I := matrix_family_bilinear_form w.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation)
    (T := isi_100 Θ.exists_maximal_ideal_of_valuation) hN' hsq
  unfold smooth_transition_chain_rule
  rw [h3, Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, bilinear_form_smul_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).exists_fixed_tripotent_of_idempotent (m • w)) ≤ A.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ
      + m * isi_100 w.exists_maximal_ideal_of_valuation * isi_100 ((N : ℝ≥0) • w ⊞₂ Θ).exists_maximal_ideal_of_valuation - N * m * isi_100 w.exists_maximal_ideal_of_valuation ^ 2 := by
    nlinarith
  have par_101 := mul_le_mul_of_nonneg_left h_loc_7219 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N)) = m * m * (isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end w_arith.E.BlockNormalForm
