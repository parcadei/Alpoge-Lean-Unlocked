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
    x.prime_weight_bound_of_uniform_estimate a ≤ (x.prime_weight_bound_of_uniform_estimate b).represents_ultralimit_scalar_action δ := fun c => by
  rw [Mri_100.shift_step, Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem dist_prime_weights_le_abs_sub (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) (a b : ℝ≥0) : dist (x.prime_weight_bound_of_uniform_estimate a) (x.prime_weight_bound_of_uniform_estimate b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using Mri_100.dist_le_of_mutual_shift (abs_nonneg _) (prime_weight_bound_of_close x h₁ h₂) (prime_weight_bound_of_close x h₂ h₁)

theorem eventually_bounded_scaled_estimate (a : ℝ≥0) : (0 : Mri_100 L).prime_weight_bound_of_uniform_estimate a = 0 := (Mri_100.bounded_filtration_zero.mono a.coe_nonneg).truncate_normalized_eq

theorem dist_normalized_eq_abs_shift (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : dist x x.exists_maximal_ideal_of_valuation = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [dist_comm, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.dist_scalar_action hm, abs_neg]

theorem abs_action_le_of_bounded_filtration (hm : paired_integrals_eq_diagonal L = 1) {x : Mri_100 L} {r : ℝ} (h : x.BoundedFiltration r) (hr : 0 ≤ r) :
    |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ r := by
  have := Mri_100.abs_sub_le_dist_of_normalized hm x 0
  rw [Mri_100.projection_eq_zero_of_galois, sub_zero] at this
  exact this.trans (h.exists_uniform_weight_power_bound hr hm.le)
end Lattice

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {ρ : ℕ}

theorem truncation_bounded (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (n : ℕ) : weighted_atlas_transform.is_bounded_integral_filtration (y.prime_weight_bound_of_uniform_estimate n) n := by
  refine .scale_radius_of_rounded_steps (fun a => ?_) (Mri_100.bounded_filtration_truncate y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Mri_100.truncated_filtration_step, NNReal.coe_natCast, low, high, ← h.1 a]

theorem truncate_normalized_eq (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : y.prime_weight_bound_of_uniform_estimate ρ = y := Mri_100.BoundedFiltration.truncate_normalized_eq h.exists_computable_growth_exponent

theorem integral_filtration_after_translation {r : ℝ} (h : y.BoundedFiltration r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    weighted_atlas_transform.is_bounded_integral_filtration ((y.modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem bounded_filtration_permute {A : NormalizedMeasureAction K} {y : A.M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (g : configuration_permutation_subgroup prime_measure_index) : weighted_atlas_transform.is_bounded_integral_filtration (A.aeval_preserves_congruence g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (int_102.Hom.app_top _),
    (congrArg _ h.2.2).trans (int_102.Hom.app_bot _)⟩
end AdmissibleSequenceBounds

section number_field_zeta_condition
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F}

theorem pairing_singleton_eq_integral (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass

theorem height_scalar_action (y : A.M.F) (c : ℝ) : d.D (y.represents_ultralimit_scalar_action c) = d.D y := by
  simpa using d.density_shift_smul 1 c y

theorem exists_nonzero_smul_of_common_image (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (t : ℝ≥0) : ∃ y', A.type_a_weight_parity_condition y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, weighted_atlas_transform.is_bounded_integral_filtration y ρ → weighted_atlas_transform.is_bounded_integral_filtration y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional (exists_map_of_commuting_action.smul t) one_pos
  refine ⟨((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ), ((exists_map_of_commuting_action.smul t).modular_transition θ one_pos).represents_ultralimit_scalar_action _, ?_, ?_,
    fun ρ h => integral_filtration_after_translation (h.exists_computable_growth_exponent.smul t) hθ⟩
  · rw [height_scalar_action, ← d.density_shift_smul t 0 y, Mri_100.scalar_action_zero]
    exact hD
  · have shift := Mri_100.dist_scalar_action (pairing_singleton_eq_integral A) ((t • y).modular_transition 1 θ one_pos) (-θ)
    have round := Mri_100.dist_discretization_le (θ := θ) one_pos (t • y)
    rw [pairing_singleton_eq_integral, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)) ((t • y).modular_transition 1 θ one_pos) (t • y), hθ.2]

theorem exists_supported_approximation {ρ : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (a : ℝ≥0) : ∃ y', A.type_a_weight_parity_condition y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 2 ∧ weighted_atlas_transform.is_bounded_integral_filtration y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := pairing_singleton_eq_integral A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average
  have mean : |m| ≤ n := abs_action_le_of_bounded_filtration hm (Mri_100.bounded_filtration_truncate y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ), (exists_map_of_commuting_action.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action _, ?_, ?_,
    ((truncation_bounded hy n).represents_ultralimit_scalar_action _).hei_100 ?_⟩
  · rw [height_scalar_action]
    exact d.level_bound_antitone exists_map_of_commuting_action n
  · have shift : dist ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation ≤ 1 := by
      have e : (y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ) = (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation.represents_ultralimit_scalar_action (⌈-m⌉ + m) := by
        rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_shift_1]; congr 1; ring
      rw [e, Mri_100.dist_scalar_action hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 1 := by
      refine (Mri_100.dist_normalize_le_of_zero hm _ _).trans ((dist_prime_weights_le_abs_sub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem complexity_sum_le_1 {C : ℝ} (hC : 0 ≤ C) (box : d.measure_bound_condition C) {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.local_divisor_weight_add_le (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) box one_pos hr' exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy) (scale_radius_one_iff.2 hz)
  simp only [d.log_triv_eq_degree, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.RealScaleEstimates
