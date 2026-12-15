module

public import P.ExistsThresholdForLogBound_M45441
public import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
open MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F}

theorem exists_scaled_filtration_approximation_1 (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) {r : ℝ} (hy : y.BoundedFiltration r) (t : ℝ≥0) :
    ∃ y', A.type_a_weight_parity_condition y' ∧ weighted_atlas_transform.is_bounded_integral_filtration y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional (exists_map_of_commuting_action.smul t) one_pos
  refine ⟨((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ), ((exists_map_of_commuting_action.smul t).modular_transition θ one_pos).represents_ultralimit_scalar_action _,
    RealScaleEstimates.integral_filtration_after_translation (hy.smul t) hθ, ?_, ?_⟩
  · rw [RealScaleEstimates.height_scalar_action, ← d.density_shift_smul t 0 y, Mri_100.scalar_action_zero]
    exact hD
  · have shift := Mri_100.dist_scalar_action (RealScaleEstimates.pairing_singleton_eq_integral A) ((t • y).modular_transition 1 θ one_pos) (-θ)
    have round := Mri_100.dist_discretization_le (θ := θ) one_pos (t • y)
    rw [RealScaleEstimates.pairing_singleton_eq_integral, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)) ((t • y).modular_transition 1 θ one_pos) (t • y), hθ.2]

theorem degree_sum_prime_correction {C : ℝ} (hA : d.UniformBoxBounds C) {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.homogeneous_gradient_estimate P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift := scale_radius_one_iff.2 hz
  have box := hA.box y z 1 r one_pos hr' exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift
  have part := (d.summable_log_prime_weights one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have height_margin_inequality := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [SubspaceDegree.profile_distance, div_one] at box
  simp only [mul_comm (A.homogeneous_gradient_estimate _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure ScalarRetractionFamily (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.type_a_weight_parity_condition Y
  mean : Y.mul_volume_ball_le_lintegral_of_circle_average = ∑ l ∈ s, (y l).mul_volume_ball_le_lintegral_of_circle_average
  error_bound_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.map_105 P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.map_105 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem exists_bounded_scalar_retraction {C : ℝ} (hA : d.UniformBoxBounds C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.type_a_weight_parity_condition (y l))
    (scaled_pair_sum : ∀ l, weighted_atlas_transform.is_bounded_integral_filtration (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, weighted_atlas_transform.is_bounded_integral_filtration Y (s.card * r) ∧ ScalarRetractionFamily d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _), .exists_bounded_local_ideal_expansion, by simp [Mri_100.projection_eq_zero_of_galois], fun _ => le_rfl,
      fun T => by simp [d.degree_zero_1], fun P W _ f a f₀ _ => ?_⟩
    have : A.map_105 P 0 = 0 := by simpa using DenseRationalPlaceSystem.map_to_residue_field_smul_2 P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, prime_power_place_element, h⟩ := ih (by omega)
    have h_loc_8336 : weighted_atlas_transform.is_bounded_integral_filtration (y l) ρ := (scaled_pair_sum l).hei_100 (by omega)
    have h_loc_11500 : weighted_atlas_transform.is_bounded_integral_filtration Y ρ := prime_power_place_element.hei_100 (by omega)
    have col := fun P => DenseRationalPlaceSystem.scale_expression_nonneg P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.homogeneous_gradient_estimate P (y l) Y + err P, ((scaled_pair_sum l).bounded_integral_filtration_add_1 prime_power_place_element).hei_100 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.error_bound_nonneg P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [Mri_100.filtration_sum_projection, h.mean, Finset.sum_cons]
    · have step := degree_sum_prime_correction d hA hρ (fin l) h.fin h_loc_8336 h_loc_11500 T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.gradient_square_bound one_pos (fin l) h.fin (scale_radius_one_iff.2 h_loc_8336) (scale_radius_one_iff.2 h_loc_11500) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.homogeneous_gradient_estimate P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.homogeneous_gradient_estimate P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.error_bound_nonneg P)))
      have padic_complex_valuation_partial_deriv := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := dist_translate_scaled_sum (A.map_105 P (y l)) (A.map_105 P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have exi_200 := dist_triangle (A.map_105 P (y l ⊞₂ Y)) (A.map_105 P (y l) ⊞₂ A.map_105 P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
