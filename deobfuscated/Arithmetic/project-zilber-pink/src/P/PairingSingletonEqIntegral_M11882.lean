module

public import P.AevalPreservesCongruence_M34102
public import P.DistNormalizeLeOfZero_M88122
public import P.NormKroneckerEqMul_M07387
public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.RealScaleEstimates
open MetricCone

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem prime_weight_bound_of_close (x : Mri_100 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.prime_weight_bound_of_uniform_estimate a ≤ (x.prime_weight_bound_of_uniform_estimate b).represents_ultralimit_scalar_action δ := by
  intro c
  simp only [Mri_100.shift_step, Mri_100.truncated_filtration_step]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem dist_prime_weights_le_abs_sub (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) (a b : ℝ≥0) :
    dist (x.prime_weight_bound_of_uniform_estimate a) (x.prime_weight_bound_of_uniform_estimate b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := Mri_100.dist_le_of_mutual_shift (abs_nonneg _) (prime_weight_bound_of_close x (le_abs_self _) e)
    (prime_weight_bound_of_close x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem eventually_bounded_scaled_estimate (a : ℝ≥0) : (0 : Mri_100 L).prime_weight_bound_of_uniform_estimate a = 0 :=
  (Mri_100.bounded_filtration_zero.mono a.coe_nonneg).truncate_normalized_eq

theorem dist_normalized_eq_abs_shift (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : dist x x.exists_maximal_ideal_of_valuation = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [dist_comm, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.dist_scalar_action hm, abs_neg]

theorem abs_action_le_of_bounded_filtration (hm : paired_integrals_eq_diagonal L = 1) {x : Mri_100 L} {r : ℝ} (h : x.BoundedFiltration r) (hr : 0 ≤ r) :
    |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ r := by
  have h₁ := Mri_100.abs_sub_le_dist_of_normalized hm x 0
  rw [Mri_100.projection_eq_zero_of_galois, sub_zero] at h₁
  exact h₁.trans (h.exists_uniform_weight_power_bound hr hm.le)

private theorem distribution_error_lower_bound (x : Mri_100 L) (θ a : ℝ) :
    ((x.modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {ρ : ℕ}

theorem truncation_bounded (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (n : ℕ) : weighted_atlas_transform.is_bounded_integral_filtration (y.prime_weight_bound_of_uniform_estimate n) n := by
  refine weighted_atlas_transform.is_bounded_integral_filtration.scale_radius_of_rounded_steps (fun a => ?_) (by simpa using Mri_100.bounded_filtration_truncate y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [Mri_100.truncated_filtration_step, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem truncate_normalized_eq (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : y.prime_weight_bound_of_uniform_estimate ρ = y :=
  Mri_100.BoundedFiltration.truncate_normalized_eq (by rw [NNReal.coe_natCast]; exact h.exists_computable_growth_exponent)

theorem integral_filtration_after_translation {r : ℝ} (h : y.BoundedFiltration r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    weighted_atlas_transform.is_bounded_integral_filtration ((y.modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [distribution_error_lower_bound, distribution_error_lower_bound, Int.ceil_intCast], ?_, ?_⟩
  · rw [distribution_error_lower_bound, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [distribution_error_lower_bound, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem bounded_filtration_permute {A : NormalizedMeasureAction K} {y : A.M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (g : configuration_permutation_subgroup prime_measure_index) :
    weighted_atlas_transform.is_bounded_integral_filtration (A.aeval_preserves_congruence g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step, h.1 a]
  · rw [NormalizedMeasureAction.action_step, h.2.1]; simp
  · rw [NormalizedMeasureAction.action_step, h.2.2]; simp
end AdmissibleSequenceBounds

section number_field_zeta_condition
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F}

theorem pairing_singleton_eq_integral (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass

theorem height_scalar_action (y : A.M.F) (c : ℝ) : d.D (y.represents_ultralimit_scalar_action c) = d.D y := by
  unfold SubspaceDegree.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem exists_nonzero_smul_of_common_image (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (t : ℝ≥0) : ∃ y', A.type_a_weight_parity_condition y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, weighted_atlas_transform.is_bounded_integral_filtration y ρ → weighted_atlas_transform.is_bounded_integral_filtration y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional (exists_map_of_commuting_action.smul t) one_pos
  refine ⟨_, ((exists_map_of_commuting_action.smul t).modular_transition θ one_pos).represents_ultralimit_scalar_action (-θ), ?_, ?_,
    fun ρ h => integral_filtration_after_translation (h.exists_computable_growth_exponent.smul t) hθ⟩
  · rw [height_scalar_action, ← d.density_shift_smul t 0 y, Mri_100.scalar_action_zero]; exact hD
  refine (Mri_100.dist_le_of_mutual_shift (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [pairing_singleton_eq_integral A])
  · rw [distribution_error_lower_bound, Mri_100.shift_step]; exact Mri_100.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [Mri_100.shift_step, distribution_error_lower_bound]
    exact Mri_100.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem exists_supported_approximation {ρ : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (a : ℝ≥0) :
    ∃ y', A.type_a_weight_parity_condition y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 2 ∧
      weighted_atlas_transform.is_bounded_integral_filtration y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := pairing_singleton_eq_integral A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := truncation_bounded hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (abs_action_le_of_bounded_filtration hm hc.exists_computable_growth_exponent n.cast_nonneg)
  set k := ⌊(y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average⌋
  have hk₁ := Int.floor_le (y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average
  have hk₂ := Int.lt_floor_add_one (y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (-k), (exists_map_of_commuting_action.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action _, ?_, ?_, ?_⟩
  · rw [height_scalar_action]; exact d.level_bound_antitone exists_map_of_commuting_action n
  · have h₁ : dist ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (-k)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation ≤ 1 := by
      rw [← Mri_100.scalar_action_preserves_valuation hm _ (-k), dist_normalized_eq_abs_shift hm, Mri_100.first_moment_translate, hm, abs_le]
      constructor <;> linarith
    have h₂ := (Mri_100.dist_normalize_le_of_zero hm _ _).trans (dist_prime_weights_le_abs_sub hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (-k)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation,
      Nat.lt_floor_add_one (a : ℝ)]
  refine weighted_atlas_transform.is_bounded_integral_filtration.scale_radius_of_rounded_steps (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [Mri_100.shift_step, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.exists_computable_growth_exponent.low _ (by linarith)
  · exact hc.exists_computable_growth_exponent.high _ (by linarith)

theorem complexity_sum_le_1 {C : ℝ} (hC : 0 ≤ C) (box : d.measure_bound_condition C) {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy)
    (scale_radius_one_iff.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold SubspaceDegree.profile_distance at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.RealScaleEstimates
