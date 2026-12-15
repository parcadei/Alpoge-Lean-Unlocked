module

public import P.HermitianPairingEqTwiceNormSq_M81139

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem scalar_action_local_test_bound (hM : M.paired_integrals_eq_diagonal = 1) {z : M.F} {local_pair_relation : ℕ} (hz : is_bounded_integral_filtration z local_pair_relation) :
    isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ≤ ((2 * local_pair_relation : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * local_pair_relation : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.represents_ultralimit_scalar_action local_pair_relation).step (-((2 * local_pair_relation : ℕ) : ℝ)) = ⊤ := by
    rw [Mri_100.shift_step]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg local_pair_relation : (0 : ℝ) ≤ local_pair_relation)]
  have h2 : ∀ a > ((2 * local_pair_relation : ℕ) : ℝ), (z.represents_ultralimit_scalar_action local_pair_relation).step a = ⊥ := by
    intro a ha
    rw [Mri_100.shift_step, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((local_pair_relation : ℤ) : ℝ) + 1 < a - local_pair_relation + 1 := by push_cast at ha ⊢; linarith
    have nonvanishing_on_closed_ball_of_frequently : (local_pair_relation : ℤ) + 1 ≤ ⌈a - (local_pair_relation : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast nonvanishing_on_closed_ball_of_frequently
  have hsq := Mri_100.filtration_square_le h1 h2
  rw [Fin_101.weight_integral_eq_double_sum, hM, mul_one] at hsq
  have hn : 0 ≤ isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) := dist_nonneg
  nlinarith

theorem model_sequence_weight_nonneg {local_pair_relation b : ℕ} (B : ℕ → SaturatedSiegelFamilyData M) : 0 ≤ model_sequence_weight local_pair_relation b B := by
  unfold model_sequence_weight
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).exi_111 := by
    rw [← (B i).fiber_rank_eq (p := ((1 : K), (0 : K))) (by simp)]
    exact Fin_101.subspace_measure_nonneg_1 _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial
