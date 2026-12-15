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
    ∃ y', A.type_a_weight_parity_condition y' ∧ weighted_atlas_transform.is_bounded_integral_filtration y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional (exists_map_of_commuting_action.smul t) one_pos
  set w := (t • y).modular_transition 1 θ one_pos
  refine ⟨w.represents_ultralimit_scalar_action (-θ), ((exists_map_of_commuting_action.smul t).modular_transition θ one_pos).represents_ultralimit_scalar_action _,
    RealScaleEstimates.integral_filtration_after_translation (hy.smul t) hθ, ?_, ?_⟩
  · rw [RealScaleEstimates.height_scalar_action, ← d.density_shift_smul t 0 y, Mri_100.scalar_action_zero]
    exact hD
  · have hm := RealScaleEstimates.pairing_singleton_eq_integral A
    have e₁ : dist (w.represents_ultralimit_scalar_action (-θ)) w ≤ 1 := by
      rw [Mri_100.dist_scalar_action hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using Mri_100.dist_discretization_le (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.represents_ultralimit_scalar_action (-θ)) w (t • y)]

theorem degree_sum_prime_correction {C : ℝ} (hA : d.UniformBoxBounds C) {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.homogeneous_gradient_estimate P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift := scale_radius_one_iff.2 hz
  have box := hA.box y z 1 r one_pos hr' exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift
  have part := (d.summable_log_prime_weights one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg P y z)
  have exh_100 : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left exh_100 (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [SubspaceDegree.profile_distance] at box
  simp only [mul_comm (A.homogeneous_gradient_estimate _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure ScalarRetractionFamily (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.type_a_weight_parity_condition Y
  mean : Y.mul_volume_ball_le_lintegral_of_circle_average = ∑ l ∈ s, (y l).mul_volume_ball_le_lintegral_of_circle_average
  error_bound_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.map_105 P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.map_105 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem exists_bounded_scalar_retraction {C : ℝ} (hA : d.UniformBoxBounds C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.type_a_weight_parity_condition (y l)) (scaled_pair_sum : ∀ l, weighted_atlas_transform.is_bounded_integral_filtration (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, weighted_atlas_transform.is_bounded_integral_filtration Y (s.card * r) ∧ ScalarRetractionFamily d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion,
      ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by simp [Mri_100.projection_eq_zero_of_galois], fun _ => le_rfl, fun T => by simp [d.degree_zero_1], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.map_105 P 0 = 0 := Mri_100.order_transfer_zero _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, prime_exponent, hY⟩ := ih hs'
    have ly : weighted_atlas_transform.is_bounded_integral_filtration (y l) ρ := (scaled_pair_sum l).mono (le_trans (by nlinarith) hs)
    have h_loc_9671 : weighted_atlas_transform.is_bounded_integral_filtration Y ρ := prime_exponent.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.homogeneous_gradient_estimate P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (DenseRationalPlaceSystem.scale_expression_nonneg P _ _) (hY.error_bound_nonneg P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (scaled_pair_sum l).box prime_exponent
    · rw [Mri_100.filtration_sum_projection, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := degree_sum_prime_correction d hA hρ (fin l) hY.fin ly h_loc_9671 T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := DenseRationalPlaceSystem.scale_expression_nonneg P (y l) Y
      have e0 := hY.error_bound_nonneg P
      have s1 := Real.abs_le_sqrt ((d.gradient_square_bound one_pos (fin l) hY.fin (scale_radius_one_iff.2 ly)
        (scale_radius_one_iff.2 h_loc_9671) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.homogeneous_gradient_estimate P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.homogeneous_gradient_estimate P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        dist_translate_scaled_sum (A.map_105 P (y l)) (A.map_105 P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.map_105 P (y l ⊞₂ Y)) (A.map_105 P (y l) ⊞₂ A.map_105 P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
